//! Moving typed messages to and from CBOR values: building maps in canonical key order, and
//! reading a map's fields so that a missing, mistyped or unknown key is an error.

use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;

/// The order of map keys and of `critical`: by encoding, which for text is shorter first, then
/// bytewise (spec/core.md, Section 2.2).
pub(crate) fn key_order(a: &[u8], b: &[u8]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

pub(crate) fn map(entries: Vec<(&str, Value)>) -> Value {
    owned_map(
        entries
            .into_iter()
            .map(|(key, value)| (key.as_bytes().to_vec(), value))
            .collect(),
    )
}

pub(crate) fn owned_map(mut entries: Vec<(Vec<u8>, Value)>) -> Value {
    entries.sort_by(|(a, _), (b, _)| key_order(a, b));
    Value::Map(entries)
}

pub(crate) fn text(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}

pub(crate) fn bytes(b: &[u8]) -> Value {
    Value::Bytes(b.to_vec())
}

pub(crate) fn hash(h: &Hash) -> Value {
    Value::Bytes(h.to_multihash().to_vec())
}

pub(crate) fn hash_set(set: &BTreeSet<Hash>) -> Value {
    Value::Array(set.iter().map(hash).collect())
}

/// A map's fields, taken one at a time. `finish` refuses any left over.
pub(crate) struct Fields {
    entries: Vec<(Vec<u8>, Value)>,
}

impl Fields {
    /// The fields of a map whose `"type"` is `kind`.
    pub(crate) fn of(value: Value, kind: &str) -> Result<Fields, Error> {
        let (actual, fields) = Fields::any(value)?;
        if actual != kind {
            return Err(Error::Invalid("not the kind of map expected here"));
        }
        Ok(fields)
    }

    /// The `"type"` and other fields of any map, for the caller to dispatch on.
    pub(crate) fn any(value: Value) -> Result<(String, Fields), Error> {
        match value {
            Value::Map(entries) => {
                let mut fields = Fields { entries };
                let kind = to_text(fields.required("type")?)?;
                Ok((kind, fields))
            }
            _ => Err(Error::Invalid("expected a map")),
        }
    }

    /// The fields of a map with no `"type"`, such as an extension's data.
    pub(crate) fn untyped(entries: Vec<(Vec<u8>, Value)>) -> Fields {
        Fields { entries }
    }

    pub(crate) fn optional(&mut self, key: &str) -> Option<Value> {
        let i = self.entries.iter().position(|(k, _)| k == key.as_bytes())?;
        Some(self.entries.remove(i).1)
    }

    pub(crate) fn required(&mut self, key: &'static str) -> Result<Value, Error> {
        self.optional(key).ok_or(Error::Missing(key))
    }

    pub(crate) fn finish(self) -> Result<(), Error> {
        if self.entries.is_empty() {
            Ok(())
        } else {
            Err(Error::Invalid("a key this kind of map doesn't have"))
        }
    }
}

pub(crate) fn to_bytes(value: Value) -> Result<Vec<u8>, Error> {
    match value {
        Value::Bytes(b) => Ok(b),
        _ => Err(Error::Invalid("expected a byte string")),
    }
}

pub(crate) fn to_text(value: Value) -> Result<String, Error> {
    match value {
        Value::Text(t) => String::from_utf8(t).map_err(|_| Error::Invalid("text isn't UTF-8")),
        _ => Err(Error::Invalid("expected a text string")),
    }
}

pub(crate) fn to_array(value: Value) -> Result<Vec<Value>, Error> {
    match value {
        Value::Array(items) => Ok(items),
        _ => Err(Error::Invalid("expected an array")),
    }
}

pub(crate) fn to_hash(value: Value) -> Result<Hash, Error> {
    let bytes = to_bytes(value)?;
    Hash::from_multihash(&bytes).ok_or(Error::Invalid("not a SHA2-256 multihash"))
}

/// A list of hashes that must be a set: strictly ascending, so with no repeats.
pub(crate) fn to_hash_set(value: Value) -> Result<BTreeSet<Hash>, Error> {
    let mut set = BTreeSet::new();
    for item in to_array(value)? {
        let h = to_hash(item)?;
        if set.last().is_some_and(|last| *last >= h) {
            return Err(Error::Invalid("hashes not in strictly ascending order"));
        }
        set.insert(h);
    }
    Ok(set)
}

/// An extension's namespace: its name and major version, such as `deadline/v1`.
pub(crate) fn is_namespace(s: &str) -> bool {
    match s.rsplit_once("/v") {
        Some((name, version)) => is_name(name, b'-') && is_version(version),
        None => false,
    }
}

/// An extension's failure reason, such as `deadline/v1:expired`.
pub(crate) fn is_extension_reason(s: &str) -> bool {
    match s.split_once(':') {
        Some((namespace, name)) => is_namespace(namespace) && is_name(name, b'_'),
        None => false,
    }
}

/// Lowercase letters and digits, in runs joined by single separators.
fn is_name(s: &str, separator: u8) -> bool {
    !s.is_empty()
        && s.as_bytes().split(|&c| c == separator).all(|run| {
            !run.is_empty()
                && run
                    .iter()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
        })
}

fn is_version(s: &str) -> bool {
    let b = s.as_bytes();
    matches!(b.first(), Some(b'1'..=b'9')) && b.iter().all(u8::is_ascii_digit)
}
