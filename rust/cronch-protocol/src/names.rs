//! What `bend2`, `dafny`, `lean4`, `rocq` and `verus` share: the names by which a text refers to the
//! objects it links to, from their content hashes; the references found in a text's bytes; the
//! `links` table of a form, which lists those references as links; and the text form itself.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::wire::{self, Fields};
use alloc::collections::BTreeSet;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

/// The first bytes of every content hash's text form: `b`, then base32 of `01 71 12 20`.
const NAME: &[u8] = b"bafyrei";

/// The length of a content hash's text form.
const NAME_LEN: usize = 59;

/// The name of the object with this content hash: its text form, `bafyrei...`.
pub fn name(hash: &Hash) -> String {
    hash.to_string()
}

/// The content hashes that a text names, split by the kind of reference `links` holds for each:
/// the goals it cites, and the others, which are definitions or constructions cited by value.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Names {
    pub goals: BTreeSet<Hash>,
    pub others: BTreeSet<Hash>,
}

/// The names in `text`: each occurrence of `bafyrei`, which must begin the text form of a content
/// hash, and must not continue an identifier.
pub fn names(text: &[u8]) -> Result<BTreeSet<Hash>, Error> {
    let mut found = BTreeSet::new();
    let mut at = 0;
    while let Some(offset) = find(&text[at..], NAME) {
        let start = at + offset;
        if start > 0 && is_identifier_byte(text[start - 1]) {
            return Err(Error::Invalid("a name that continues an identifier"));
        }
        let hash = text
            .get(start..start + NAME_LEN)
            .and_then(|name| core::str::from_utf8(name).ok())
            .and_then(|name| name.parse::<Hash>().ok())
            .ok_or(Error::Invalid("a name that isn't a content hash"))?;
        found.insert(hash);
        at = start + NAME_LEN;
    }
    Ok(found)
}

fn is_identifier_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

/// One entry of a form's `links`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reference {
    /// `["def", d]`: a definition.
    Def(Hash),
    /// `["goal", g]`: a cited goal.
    Goal(Hash),
    /// `["value", c, g]`: the construction `c`, by its value, as a construction of `g`.
    Value(Hash, Hash),
}

impl Reference {
    pub fn to_value(&self) -> Value {
        match self {
            Reference::Def(d) => Value::Array(vec![wire::text("def"), d.to_link()]),
            Reference::Goal(g) => Value::Array(vec![wire::text("goal"), g.to_link()]),
            Reference::Value(c, g) => {
                Value::Array(vec![wire::text("value"), c.to_link(), g.to_link()])
            }
        }
    }

    /// The object whose digest names the reference in a text.
    pub fn named(&self) -> &Hash {
        match self {
            Reference::Def(h) | Reference::Goal(h) | Reference::Value(h, _) => h,
        }
    }

    fn from_value(value: &Value) -> Result<Reference, Error> {
        let link = |v: &Value| match v {
            Value::Link(b) => Hash::from_link(b).ok_or(Error::Invalid("a link that isn't a hash")),
            _ => Err(Error::Invalid("a reference whose target isn't a link")),
        };
        let Value::Array(items) = value else {
            return Err(Error::Invalid("a reference that isn't an array"));
        };
        match items.as_slice() {
            [Value::Text(k), d] if k.as_slice() == b"def" => Ok(Reference::Def(link(d)?)),
            [Value::Text(k), g] if k.as_slice() == b"goal" => Ok(Reference::Goal(link(g)?)),
            [Value::Text(k), c, g] if k.as_slice() == b"value" => {
                Ok(Reference::Value(link(c)?, link(g)?))
            }
            _ => Err(Error::Invalid("a reference of no known kind")),
        }
    }
}

/// A `links` table, in strictly ascending order of the references' encodings.
pub fn links_value(links: &[Reference]) -> Value {
    let mut items: Vec<(Vec<u8>, Value)> = links
        .iter()
        .map(|r| (cbor::encode(&r.to_value()), r.to_value()))
        .collect();
    items.sort_by(|a, b| a.0.cmp(&b.0));
    items.dedup_by(|a, b| a.0 == b.0);
    Value::Array(items.into_iter().map(|(_, v)| v).collect())
}

/// Reads a `links` table, which must be in strictly ascending order of the encodings.
pub fn read_links(value: Value) -> Result<Vec<Reference>, Error> {
    let items = wire::to_array(value)?;
    let mut out = Vec::with_capacity(items.len());
    let mut last: Option<Vec<u8>> = None;
    for item in &items {
        let encoding = cbor::encode(item);
        if last.as_ref().is_some_and(|l| *l >= encoding) {
            return Err(Error::Invalid("links not in strictly ascending order"));
        }
        out.push(Reference::from_value(item)?);
        last = Some(encoding);
    }
    Ok(out)
}

/// The text's names split by kind, if `links` holds exactly one reference for each name in
/// `found`: `["goal", g]`, or a reference that `other` allows.
pub fn check_links(
    found: &BTreeSet<Hash>,
    links: &[Reference],
    other: fn(&Reference) -> bool,
) -> Result<Names, Error> {
    let mut names = Names::default();
    let mut all = BTreeSet::new();
    for r in links {
        match r {
            Reference::Goal(g) => names.goals.insert(*g),
            r if other(r) => names.others.insert(*r.named()),
            _ => {
                return Err(Error::Invalid(
                    "a reference of a kind this language has no use for",
                ))
            }
        };
        if !all.insert(*r.named()) {
            return Err(Error::Invalid("two references with the same name"));
        }
    }
    if all != *found {
        return Err(Error::Invalid("links that aren't the names of the text"));
    }
    Ok(names)
}

/// The links that the names of `text` call for: for each, the reference that `reference_of`
/// gives it, which must name it.
pub fn links_of(
    text: &str,
    reference_of: impl Fn(&Hash) -> Option<Reference>,
) -> Result<Vec<Reference>, Error> {
    let mut links = Vec::new();
    for h in names(text.as_bytes())? {
        match reference_of(&h) {
            Some(r) if *r.named() == h => links.push(r),
            _ => return Err(Error::Invalid("a name whose reference is unknown")),
        }
    }
    read_links(links_value(&links))
}

/// A text form: `{"type": kind, "text": text, "links": links}`.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(
    not(any(
        feature = "bend2",
        feature = "dafny",
        feature = "rocq",
        feature = "verus"
    )),
    allow(dead_code)
)]
pub struct Source {
    pub text: String,
    pub links: Vec<Reference>,
}

#[cfg_attr(
    not(any(
        feature = "bend2",
        feature = "dafny",
        feature = "rocq",
        feature = "verus"
    )),
    allow(dead_code)
)]
impl Source {
    pub fn read(form: &Value, kind: &str) -> Result<Source, Error> {
        let mut f = Fields::of(form.clone(), kind)?;
        let text = wire::to_text(f.required("text")?)?;
        let links = read_links(f.required("links")?)?;
        f.finish()?;
        Ok(Source { text, links })
    }

    pub fn to_value(&self, kind: &str) -> Value {
        wire::map(vec![
            ("type", wire::text(kind)),
            ("text", wire::text(&self.text)),
            ("links", links_value(&self.links)),
        ])
    }

    /// The source of `text`, with the links its names call for: `reference_of` gives each name's
    /// `["goal", g]` or `["def", d]`.
    pub fn of_text(
        text: &str,
        reference_of: impl Fn(&Hash) -> Option<Reference>,
    ) -> Result<Source, Error> {
        Ok(Source {
            text: String::from(text),
            links: links_of(text, reference_of)?,
        })
    }

    /// The cited goals and the definitions, if `links` holds exactly the text's names.
    pub fn checked(&self) -> Result<Names, Error> {
        check_links(&names(self.text.as_bytes())?, &self.links, |r| {
            matches!(r, Reference::Def(_))
        })
    }
}

/// What a composition forms, and the cited goals it leaves open: the content hash of each that
/// the filling assigns no construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Composed<T> {
    pub formed: T,
    pub open: BTreeSet<Hash>,
}

impl<T> Composed<T> {
    /// What composition with a closed filling forms: `formed`, if no cited goal is open.
    pub fn complete(self) -> Result<T, Error> {
        if self.open.is_empty() {
            Ok(self.formed)
        } else {
            Err(Error::Invalid("a cited goal the filling doesn't fill"))
        }
    }
}
