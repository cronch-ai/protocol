//! What `dafny`, `lean4`, `rocq` and `verus` share: the names by which a text refers to the
//! objects it links to, from their content hashes; the references found in a text's bytes; the
//! `links` table of a form, which lists those references as links; and the text form itself.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::wire::{self, Fields};
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

const DIGEST: &[u8] = b"sha256_";

/// The digest of a content hash, as 64 lowercase hexadecimal digits.
pub fn digest_hex(hash: &Hash) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    hash.digest()
        .iter()
        .flat_map(|byte| {
            [
                DIGITS[usize::from(byte >> 4)],
                DIGITS[usize::from(byte & 0xf)],
            ]
        })
        .map(char::from)
        .collect()
}

fn prefixed(prefix: &str, hash: &Hash) -> String {
    let mut name = String::from(prefix);
    name.push_str(&digest_hex(hash));
    name
}

/// `sha256_<digest>`: the name of a definition, or of a construction cited by value.
pub fn def_name(hash: &Hash) -> String {
    prefixed("sha256_", hash)
}

/// `goal_sha256_<digest>`: the name by which `dafny`, `lean4` and `verus` cite a goal, and by
/// which `rocq` names the type a goal states.
pub fn goal_name(goal: &Hash) -> String {
    prefixed("goal_sha256_", goal)
}

/// `hole_sha256_<digest>`: the name by which `rocq` cites a goal.
#[cfg_attr(not(feature = "rocq"), allow(dead_code))]
pub fn hole_name(goal: &Hash) -> String {
    prefixed("hole_sha256_", goal)
}

/// The digests that a text names: the goals it cites, whose names follow `marker`, and the
/// others, which are definitions or constructions cited by value.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Names {
    pub goals: BTreeSet<Hash>,
    pub others: BTreeSet<Hash>,
}

/// The names in `text`: each occurrence of `sha256_`, which must be followed by 64 lowercase
/// hexadecimal digits, is a cited goal's if `marker` comes just before it.
pub fn names(text: &[u8], marker: &[u8]) -> Result<Names, Error> {
    let mut found = Names::default();
    let mut at = 0;
    while let Some(offset) = find(&text[at..], DIGEST) {
        let start = at + offset;
        let digits = start + DIGEST.len();
        let digest = text
            .get(digits..digits + 64)
            .and_then(parse_digest)
            .ok_or(Error::Invalid("a name that isn't followed by a digest"))?;
        let hash = Hash::from_digest(digest);
        if text[..start].ends_with(marker) {
            found.goals.insert(hash);
        } else {
            found.others.insert(hash);
        }
        at = digits;
    }
    Ok(found)
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn parse_digest(hex: &[u8]) -> Option<[u8; 32]> {
    let nibble = |c: &u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let mut digest = [0u8; 32];
    if hex.len() != 2 * digest.len() {
        return None;
    }
    for (byte, [high, low]) in digest.iter_mut().zip(hex.as_chunks::<2>().0) {
        *byte = nibble(high)? << 4 | nibble(low)?;
    }
    Some(digest)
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

/// Whether `links` holds exactly one reference for each name in `found`: `["goal", g]` for each
/// cited goal, and `other` for each other name.
pub fn check_links(
    found: &Names,
    links: &[Reference],
    other: fn(&Reference) -> bool,
) -> Result<(), Error> {
    let mut goals = BTreeSet::new();
    let mut others = BTreeSet::new();
    for r in links {
        let fresh = match r {
            Reference::Goal(g) => goals.insert(*g),
            r if other(r) => others.insert(*r.named()),
            _ => {
                return Err(Error::Invalid(
                    "a reference of a kind this language has no use for",
                ))
            }
        };
        if !fresh {
            return Err(Error::Invalid("two references with the same name"));
        }
    }
    if goals != found.goals || others != found.others {
        return Err(Error::Invalid("links that aren't the names of the text"));
    }
    Ok(())
}

/// A text form: `{"type": kind, "text": text, "links": links}`.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(
    not(any(feature = "dafny", feature = "rocq", feature = "verus")),
    allow(dead_code)
)]
pub struct Source {
    pub text: String,
    pub links: Vec<Reference>,
}

#[cfg_attr(
    not(any(feature = "dafny", feature = "rocq", feature = "verus")),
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

    /// The source of `text`, with the links its names call for: `["goal", g]` for each name after
    /// `goal_`, and `["def", d]` for each other.
    pub fn of_text(text: &str) -> Result<Source, Error> {
        let found = names(text.as_bytes(), b"goal_")?;
        let mut links: Vec<Reference> = found.goals.iter().map(|g| Reference::Goal(*g)).collect();
        links.extend(found.others.iter().map(|d| Reference::Def(*d)));
        let links = read_links(links_value(&links))?;
        Ok(Source {
            text: String::from(text),
            links,
        })
    }

    /// The cited goals and the definitions, if `links` holds exactly the text's names.
    pub fn checked(&self) -> Result<Names, Error> {
        let found = names(self.text.as_bytes(), b"goal_")?;
        check_links(&found, &self.links, |r| matches!(r, Reference::Def(_)))?;
        Ok(found)
    }
}

/// What a composition forms, and the cited goals it leaves open: the content hash of each that
/// the filling assigns no construction (spec/core.md, Section 7).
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
