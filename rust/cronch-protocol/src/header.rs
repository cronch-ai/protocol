//! Headers (spec/core.md, Section 3.1): an object with each byte-string part replaced by its
//! digest and each hole by its content hash. The SHA-256 digest of a header's encoding is the
//! object's content hash.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::object::{decode_value, spec_lang, Construction, Definition, Goal, Object};
use crate::wire::{self, Fields};
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

/// The header of a goal, a construction or a definition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Header {
    Goal {
        spec_lang: String,
        /// The digest of the goal's `spec`.
        spec: Hash,
        context: BTreeSet<Hash>,
    },
    Construction {
        goal: Hash,
        /// The digest of the construction's `term`.
        term: Hash,
        /// The content hashes of the construction's holes.
        holes: BTreeSet<Hash>,
        deps: BTreeSet<Hash>,
    },
    Definition {
        spec_lang: String,
        /// The digest of the definition's `body`.
        body: Hash,
        context: BTreeSet<Hash>,
    },
}

impl Header {
    /// The `type` of the header, which is that of its object.
    pub fn kind(&self) -> &'static str {
        match self {
            Header::Goal { .. } => "goal",
            Header::Construction { .. } => "construction",
            Header::Definition { .. } => "definition",
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    /// Reads a header, refusing anything spec/core.md does not allow of one.
    pub fn decode(bytes: &[u8]) -> Result<Header, Error> {
        Header::from_value(decode_value(bytes)?)
    }

    /// The content hash of the header's object.
    pub fn content_hash(&self) -> Hash {
        Hash::of(&self.encode())
    }

    pub(crate) fn to_value(&self) -> Value {
        match self {
            Header::Goal {
                spec_lang,
                spec,
                context,
            } => wire::map(vec![
                ("type", wire::text("goal")),
                ("spec_lang", wire::text(spec_lang)),
                ("spec", wire::hash(spec)),
                ("context", wire::hash_set(context)),
            ]),
            Header::Construction {
                goal,
                term,
                holes,
                deps,
            } => wire::map(vec![
                ("type", wire::text("construction")),
                ("goal", wire::hash(goal)),
                ("term", wire::hash(term)),
                ("holes", wire::hash_set(holes)),
                ("deps", wire::hash_set(deps)),
            ]),
            Header::Definition {
                spec_lang,
                body,
                context,
            } => wire::map(vec![
                ("type", wire::text("definition")),
                ("spec_lang", wire::text(spec_lang)),
                ("body", wire::hash(body)),
                ("context", wire::hash_set(context)),
            ]),
        }
    }

    pub(crate) fn from_value(value: Value) -> Result<Header, Error> {
        let (kind, mut f) = Fields::any(value)?;
        let header = match kind.as_str() {
            "goal" => Header::Goal {
                spec_lang: spec_lang(f.required("spec_lang")?)?,
                spec: wire::to_hash(f.required("spec")?)?,
                context: wire::to_hash_set(f.required("context")?)?,
            },
            "construction" => Header::Construction {
                goal: wire::to_hash(f.required("goal")?)?,
                term: wire::to_hash(f.required("term")?)?,
                holes: wire::to_hash_set(f.required("holes")?)?,
                deps: wire::to_hash_set(f.required("deps")?)?,
            },
            "definition" => Header::Definition {
                spec_lang: spec_lang(f.required("spec_lang")?)?,
                body: wire::to_hash(f.required("body")?)?,
                context: wire::to_hash_set(f.required("context")?)?,
            },
            _ => return Err(Error::Invalid("not a header")),
        };
        f.finish()?;
        Ok(header)
    }
}

impl From<&Goal> for Header {
    fn from(g: &Goal) -> Header {
        Header::Goal {
            spec_lang: g.spec_lang.clone(),
            spec: Hash::of(&g.spec),
            context: g.context.clone(),
        }
    }
}

impl From<&Construction> for Header {
    fn from(c: &Construction) -> Header {
        Header::Construction {
            goal: c.goal,
            term: Hash::of(&c.term),
            holes: c.holes.iter().map(|(hash, _)| *hash).collect(),
            deps: c.deps.clone(),
        }
    }
}

impl From<&Definition> for Header {
    fn from(d: &Definition) -> Header {
        Header::Definition {
            spec_lang: d.spec_lang.clone(),
            body: Hash::of(&d.body),
            context: d.context.clone(),
        }
    }
}

impl From<&Object> for Header {
    fn from(o: &Object) -> Header {
        match o {
            Object::Goal(g) => g.into(),
            Object::Construction(c) => c.into(),
            Object::Definition(d) => d.into(),
        }
    }
}
