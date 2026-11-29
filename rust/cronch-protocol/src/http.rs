use crate::cbor::{self, Value};
use crate::error::Error;
use crate::object::decode_value;
use crate::wire::{self, Fields};
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

/// The path of a node's descriptor at its origin, a well-known URI
/// (<https://www.rfc-editor.org/info/rfc8615/>).
pub const WELL_KNOWN: &str = "/.well-known/cronch";

pub const MEDIA_TYPE: &str = "application/cbor";

/// A node's descriptor: where it receives messages, and what it implements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Descriptor {
    endpoint: String,
    versions: BTreeSet<u64>,
    extensions: BTreeSet<String>,
    spec_langs: BTreeSet<String>,
    keys: BTreeSet<[u8; 32]>,
}

impl Descriptor {
    pub fn new(
        endpoint: String,
        versions: BTreeSet<u64>,
        extensions: BTreeSet<String>,
        spec_langs: BTreeSet<String>,
        keys: BTreeSet<[u8; 32]>,
    ) -> Option<Descriptor> {
        if !is_endpoint(&endpoint)
            || versions.is_empty()
            || !extensions.iter().all(|e| wire::is_namespace(e.as_bytes()))
            || spec_langs.iter().any(|s| s.is_empty())
        {
            return None;
        }
        Some(Descriptor {
            endpoint,
            versions,
            extensions,
            spec_langs,
            keys,
        })
    }

    pub fn endpoint(&self) -> &str {
        &self.endpoint
    }

    pub fn versions(&self) -> &BTreeSet<u64> {
        &self.versions
    }

    pub fn extensions(&self) -> &BTreeSet<String> {
        &self.extensions
    }

    pub fn spec_langs(&self) -> &BTreeSet<String> {
        &self.spec_langs
    }

    pub fn keys(&self) -> &BTreeSet<[u8; 32]> {
        &self.keys
    }

    pub fn encode(&self) -> Vec<u8> {
        let texts = |set: &BTreeSet<String>| {
            let mut items: Vec<&String> = set.iter().collect();
            items.sort_by(|a, b| wire::key_order(a.as_bytes(), b.as_bytes()));
            Value::Array(items.into_iter().map(|s| wire::text(s)).collect())
        };
        cbor::encode(&wire::map(vec![
            ("type", wire::text("node")),
            ("endpoint", wire::text(&self.endpoint)),
            (
                "versions",
                Value::Array(self.versions.iter().map(|v| Value::Uint(*v)).collect()),
            ),
            ("extensions", texts(&self.extensions)),
            ("spec_langs", texts(&self.spec_langs)),
            (
                "keys",
                Value::Array(self.keys.iter().map(|k| wire::bytes(k)).collect()),
            ),
        ]))
    }

    pub fn decode(bytes: &[u8]) -> Result<Descriptor, Error> {
        let mut f = Fields::of(decode_value(bytes)?, "node")?;
        let endpoint = wire::to_text(f.required("endpoint")?)?;
        let versions = ascending(f.required("versions")?, |v| match v {
            Value::Uint(n) => Ok((n, cbor::encode(&Value::Uint(n)))),
            _ => Err(Error::Invalid("a version that isn't an integer")),
        })?;
        let extensions = ascending(f.required("extensions")?, text_item)?;
        let spec_langs = ascending(f.required("spec_langs")?, text_item)?;
        let keys = ascending(f.required("keys")?, |v| {
            let key: [u8; 32] = wire::to_bytes(v)?
                .try_into()
                .map_err(|_| Error::Invalid("a key that isn't 32 bytes"))?;
            Ok((key, cbor::encode(&wire::bytes(&key))))
        })?;
        f.finish()?;
        Descriptor::new(endpoint, versions, extensions, spec_langs, keys)
            .ok_or(Error::Invalid("not a valid descriptor"))
    }
}

/// An absolute URI whose scheme is `https`, with an authority that isn't empty.
fn is_endpoint(s: &str) -> bool {
    s.strip_prefix("https://")
        .and_then(|rest| rest.split(['/', '?', '#']).next())
        .is_some_and(|authority| !authority.is_empty())
}

fn text_item(value: Value) -> Result<(String, Vec<u8>), Error> {
    let s = wire::to_text(value)?;
    let encoding = cbor::encode(&wire::text(&s));
    Ok((s, encoding))
}

/// The items of an array, each with its encoding, which must strictly ascend.
fn ascending<T: Ord>(
    value: Value,
    item: impl Fn(Value) -> Result<(T, Vec<u8>), Error>,
) -> Result<BTreeSet<T>, Error> {
    let mut out = BTreeSet::new();
    let mut last: Option<Vec<u8>> = None;
    for v in wire::to_array(value)? {
        let (t, encoding) = item(v)?;
        if last.as_ref().is_some_and(|l| *l >= encoding) {
            return Err(Error::Invalid("a list not in strictly ascending order"));
        }
        last = Some(encoding);
        out.insert(t);
    }
    Ok(out)
}
