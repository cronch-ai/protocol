//! Objects (spec/core.md, Section 4): goals, constructions and definitions, identified by their
//! content hashes.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::wire::{self, Fields};
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

/// What must be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Goal {
    /// The language and version the goal is written in, such as `lean4@4.35.0`.
    pub spec_lang: String,
    /// The specification, in the language's encoding.
    pub spec: Vec<u8>,
    /// The definitions and constructions the specification depends on.
    pub context: BTreeSet<Hash>,
}

/// A proposed solution to a goal, possibly partial.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Construction {
    /// The content hash of the goal this claims to satisfy.
    pub goal: Hash,
    /// The proposed term, in the goal's language's encoding.
    pub term: Vec<u8>,
    /// The obligations left open, in the order the term refers to them. Empty means complete.
    pub holes: Vec<Goal>,
    /// The constructions this one uses.
    pub deps: BTreeSet<Hash>,
}

/// Anything a goal can refer to without asking for it to be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Definition {
    pub spec_lang: String,
    pub body: Vec<u8>,
    pub context: BTreeSet<Hash>,
}

/// Any of the three objects: what `fetch` returns, or a message can carry unasked.
#[derive(Debug, Clone, PartialEq, Eq)]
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
        cbor::encode(&wire::map(vec![
            ("type", wire::text("goal")),
            ("spec_lang", wire::text(&self.spec_lang)),
            ("spec", wire::hash(&Hash::of(&self.spec))),
            ("context", wire::hash_set(&self.context)),
        ]))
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
        cbor::encode(&wire::map(vec![
            ("type", wire::text("construction")),
            ("goal", wire::hash(&self.goal)),
            ("term", wire::hash(&Hash::of(&self.term))),
            (
                "holes",
                Value::Array(
                    self.holes
                        .iter()
                        .map(|hole| wire::hash(&hole.content_hash()))
                        .collect(),
                ),
            ),
            ("deps", wire::hash_set(&self.deps)),
        ]))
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
                Value::Array(self.holes.iter().map(Goal::to_value).collect()),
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
            holes: wire::to_array(f.required("holes")?)?
                .into_iter()
                .map(Goal::from_value)
                .collect::<Result<_, _>>()?,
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
        cbor::encode(&wire::map(vec![
            ("type", wire::text("definition")),
            ("spec_lang", wire::text(&self.spec_lang)),
            ("body", wire::hash(&Hash::of(&self.body))),
            ("context", wire::hash_set(&self.context)),
        ]))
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

pub(crate) fn decode_value(bytes: &[u8]) -> Result<Value, Error> {
    cbor::decode(bytes).ok_or(Error::NotCanonical)
}

fn spec_lang(value: Value) -> Result<String, Error> {
    let s = wire::to_text(value)?;
    if s.is_empty() {
        return Err(Error::Invalid("an empty `spec_lang`"));
    }
    Ok(s)
}
