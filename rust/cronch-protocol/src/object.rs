//! Objects (spec/core.md, Section 4): goals, constructions and definitions, identified by their
//! content hashes.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::header::Header;
use crate::wire::{self, Fields};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

/// What must be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Goal {
    /// The language and version the goal is written in, such as `lean4@4.35.0`.
    pub spec_lang: String,
    /// The specification, in the language's encoding.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub spec: Vec<u8>,
    /// The definitions and constructions the specification depends on.
    pub context: BTreeSet<Hash>,
}

/// A proposed solution to a goal, possibly partial.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Construction {
    /// The content hash of the goal this claims to satisfy.
    pub goal: Hash,
    /// The proposed term, in the goal's language's encoding.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub term: Vec<u8>,
    /// The obligations left open, which the term refers to by content hash. Empty means
    /// complete.
    pub holes: Holes,
    /// The constructions this one uses.
    pub deps: BTreeSet<Hash>,
}

/// A construction's holes: goals, each identified by its content hash. Kept in ascending order of
/// content hash, so that a construction has one encoding however its holes were collected.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(feature = "tsify", tsify(type = "({ type: \"goal\" } & Goal)[]"))]
pub struct Holes(BTreeMap<Hash, Goal>);

impl Holes {
    pub fn new() -> Holes {
        Holes::default()
    }

    /// Adds a hole, and returns the content hash by which a term refers to it. Adding a goal
    /// that is already a hole changes nothing.
    pub fn insert(&mut self, goal: Goal) -> Hash {
        let hash = goal.content_hash();
        self.0.insert(hash, goal);
        hash
    }

    pub fn get(&self, hash: &Hash) -> Option<&Goal> {
        self.0.get(hash)
    }

    /// The holes, in ascending order of content hash.
    pub fn iter(&self) -> impl Iterator<Item = (&Hash, &Goal)> {
        self.0.iter()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl FromIterator<Goal> for Holes {
    fn from_iter<I: IntoIterator<Item = Goal>>(goals: I) -> Holes {
        let mut holes = Holes::new();
        for goal in goals {
            holes.insert(goal);
        }
        holes
    }
}

/// Anything a goal can refer to without asking for it to be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Definition {
    pub spec_lang: String,
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub body: Vec<u8>,
    pub context: BTreeSet<Hash>,
}

/// Any of the three objects: what `fetch` returns, or a message can carry unasked.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(tag = "type", rename_all = "snake_case"))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(feature = "tsify", tsify(rename = "CronchObject"))]
pub enum Object {
    Goal(Goal),
    Construction(Construction),
    Definition(Definition),
}

impl Goal {
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> Result<Goal, Error> {
        Goal::from_value(decode_value(bytes)?)
    }

    /// The encoding of the header, whose SHA-256 digest is the content hash (spec/core.md,
    /// Section 3.1).
    pub fn header(&self) -> Vec<u8> {
        Header::from(self).encode()
    }

    pub fn content_hash(&self) -> Hash {
        Hash::of(&self.header())
    }

    pub(crate) fn to_value(&self) -> Value {
        wire::map(vec![
            ("type", wire::text("goal")),
            ("spec_lang", wire::text(&self.spec_lang)),
            ("spec", wire::bytes(&self.spec)),
            ("context", wire::hash_set(&self.context)),
        ])
    }

    pub(crate) fn from_value(value: Value) -> Result<Goal, Error> {
        Goal::from_fields(Fields::of(value, "goal")?)
    }

    fn from_fields(mut f: Fields) -> Result<Goal, Error> {
        let goal = Goal {
            spec_lang: spec_lang(f.required("spec_lang")?)?,
            spec: wire::to_bytes(f.required("spec")?)?,
            context: wire::to_hash_set(f.required("context")?)?,
        };
        f.finish()?;
        Ok(goal)
    }
}

impl Construction {
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> Result<Construction, Error> {
        Construction::from_value(decode_value(bytes)?)
    }

    /// The encoding of the header, whose SHA-256 digest is the content hash (spec/core.md,
    /// Section 3.1).
    pub fn header(&self) -> Vec<u8> {
        Header::from(self).encode()
    }

    pub fn content_hash(&self) -> Hash {
        Hash::of(&self.header())
    }

    /// Whether every obligation is discharged.
    pub fn is_complete(&self) -> bool {
        self.holes.is_empty()
    }

    pub(crate) fn to_value(&self) -> Value {
        wire::map(vec![
            ("type", wire::text("construction")),
            ("goal", wire::hash(&self.goal)),
            ("term", wire::bytes(&self.term)),
            (
                "holes",
                Value::Array(self.holes.iter().map(|(_, g)| g.to_value()).collect()),
            ),
            ("deps", wire::hash_set(&self.deps)),
        ])
    }

    pub(crate) fn from_value(value: Value) -> Result<Construction, Error> {
        Construction::from_fields(Fields::of(value, "construction")?)
    }

    fn from_fields(mut f: Fields) -> Result<Construction, Error> {
        let construction = Construction {
            goal: wire::to_hash(f.required("goal")?)?,
            term: wire::to_bytes(f.required("term")?)?,
            holes: holes(f.required("holes")?)?,
            deps: wire::to_hash_set(f.required("deps")?)?,
        };
        f.finish()?;
        Ok(construction)
    }
}

impl Definition {
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> Result<Definition, Error> {
        Definition::from_value(decode_value(bytes)?)
    }

    /// The encoding of the header, whose SHA-256 digest is the content hash (spec/core.md,
    /// Section 3.1).
    pub fn header(&self) -> Vec<u8> {
        Header::from(self).encode()
    }

    pub fn content_hash(&self) -> Hash {
        Hash::of(&self.header())
    }

    pub(crate) fn to_value(&self) -> Value {
        wire::map(vec![
            ("type", wire::text("definition")),
            ("spec_lang", wire::text(&self.spec_lang)),
            ("body", wire::bytes(&self.body)),
            ("context", wire::hash_set(&self.context)),
        ])
    }

    pub(crate) fn from_value(value: Value) -> Result<Definition, Error> {
        Definition::from_fields(Fields::of(value, "definition")?)
    }

    fn from_fields(mut f: Fields) -> Result<Definition, Error> {
        let definition = Definition {
            spec_lang: spec_lang(f.required("spec_lang")?)?,
            body: wire::to_bytes(f.required("body")?)?,
            context: wire::to_hash_set(f.required("context")?)?,
        };
        f.finish()?;
        Ok(definition)
    }
}

impl Object {
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> Result<Object, Error> {
        let (kind, fields) = Fields::any(decode_value(bytes)?)?;
        Object::from_kind(&kind, fields)?.ok_or(Error::Invalid("not an object"))
    }

    pub fn header(&self) -> Vec<u8> {
        match self {
            Object::Goal(g) => g.header(),
            Object::Construction(c) => c.header(),
            Object::Definition(d) => d.header(),
        }
    }

    pub fn content_hash(&self) -> Hash {
        Hash::of(&self.header())
    }

    pub(crate) fn to_value(&self) -> Value {
        match self {
            Object::Goal(g) => g.to_value(),
            Object::Construction(c) => c.to_value(),
            Object::Definition(d) => d.to_value(),
        }
    }

    /// The object of this kind, or `None` if `kind` is not an object's.
    pub(crate) fn from_kind(kind: &str, fields: Fields) -> Result<Option<Object>, Error> {
        Ok(Some(match kind {
            "goal" => Object::Goal(Goal::from_fields(fields)?),
            "construction" => Object::Construction(Construction::from_fields(fields)?),
            "definition" => Object::Definition(Definition::from_fields(fields)?),
            _ => return Ok(None),
        }))
    }
}

/// Holes, which must be in strictly ascending order of content hash, so with no repeats.
fn holes(value: Value) -> Result<Holes, Error> {
    let mut holes = BTreeMap::new();
    for item in wire::to_array(value)? {
        let goal = Goal::from_value(item)?;
        let hash = goal.content_hash();
        if holes
            .last_key_value()
            .is_some_and(|(last, _)| *last >= hash)
        {
            return Err(Error::Invalid(
                "holes not in strictly ascending order of content hash",
            ));
        }
        holes.insert(hash, goal);
    }
    Ok(Holes(holes))
}

pub(crate) fn decode_value(bytes: &[u8]) -> Result<Value, Error> {
    cbor::decode(bytes).ok_or(Error::NotCanonical)
}

pub(crate) fn spec_lang(value: Value) -> Result<String, Error> {
    let s = wire::to_text(value)?;
    if s.is_empty() {
        return Err(Error::Invalid("an empty `spec_lang`"));
    }
    Ok(s)
}
