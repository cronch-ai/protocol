use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::object::decode_value;
use crate::signed::Key;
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
    languages: BTreeSet<Hash>,
    keys: BTreeSet<Key>,
    max_message_bytes: u64,
    logs: BTreeSet<Hash>,
}

/// The extension whose logs a descriptor lists.
const EXCHANGE: &str = "exchange/v1";

impl Descriptor {
    /// `None` unless the endpoint is `https`, or `http` on a loopback authority, there is a
    /// version, every extension is a namespace, and a node with logs implements `exchange/v1`.
    pub fn new(
        endpoint: String,
        versions: BTreeSet<u64>,
        extensions: BTreeSet<String>,
        languages: BTreeSet<Hash>,
        keys: BTreeSet<Key>,
        max_message_bytes: u64,
        logs: BTreeSet<Hash>,
    ) -> Option<Descriptor> {
        if !is_endpoint(&endpoint)
            || versions.is_empty()
            || !extensions.iter().all(|e| wire::is_namespace(e.as_bytes()))
            || (!logs.is_empty() && !extensions.contains(EXCHANGE))
        {
            return None;
        }
        Some(Descriptor {
            endpoint,
            versions,
            extensions,
            languages,
            keys,
            max_message_bytes,
            logs,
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

    /// The content hashes of the languages for which the node answers calls.
    pub fn languages(&self) -> &BTreeSet<Hash> {
        &self.languages
    }

    pub fn keys(&self) -> &BTreeSet<Key> {
        &self.keys
    }

    /// The size, in bytes, of the largest message the node processes: larger ones are answered
    /// `413 Content Too Large`.
    pub fn max_message_bytes(&self) -> u64 {
        self.max_message_bytes
    }

    /// The names of the logs that the node hosts, which `exchange/v1:read` reads.
    pub fn logs(&self) -> &BTreeSet<Hash> {
        &self.logs
    }

    pub fn encode(&self) -> Vec<u8> {
        let texts = |set: &BTreeSet<String>| {
            let mut items: Vec<&String> = set.iter().collect();
            items.sort_by(|a, b| wire::key_order(a.as_bytes(), b.as_bytes()));
            Value::Array(items.into_iter().map(|s| wire::text(s)).collect())
        };
        let mut languages: Vec<Vec<u8>> = self
            .languages
            .iter()
            .map(|h| cbor::encode(&wire::link(h)))
            .collect();
        languages.sort();
        let languages = languages
            .iter()
            .filter_map(|l| decode_value(l).ok())
            .collect();
        let mut keys: Vec<Vec<u8>> = self.keys.iter().map(Key::encode).collect();
        keys.sort();
        let keys = keys.iter().filter_map(|k| decode_value(k).ok()).collect();
        let mut fields = vec![
            ("type", wire::text("node")),
            ("endpoint", wire::text(&self.endpoint)),
            (
                "versions",
                Value::Array(self.versions.iter().map(|v| Value::Uint(*v)).collect()),
            ),
            ("extensions", texts(&self.extensions)),
            ("languages", Value::Array(languages)),
            ("keys", Value::Array(keys)),
            ("max_message_bytes", Value::Uint(self.max_message_bytes)),
        ];
        if !self.logs.is_empty() {
            fields.push(("logs", wire::hash_set(&self.logs)));
        }
        cbor::encode(&wire::map(fields))
    }

    pub fn decode(bytes: &[u8]) -> Result<Descriptor, Error> {
        let mut f = Fields::of(decode_value(bytes)?, "node")?;
        let endpoint = wire::to_text(f.required("endpoint")?)?;
        let versions = ascending(f.required("versions")?, |v| match v {
            Value::Uint(n) => Ok((n, cbor::encode(&Value::Uint(n)))),
            _ => Err(Error::Invalid("a version that isn't an integer")),
        })?;
        let extensions = ascending(f.required("extensions")?, text_item)?;
        let languages = ascending(f.required("languages")?, |v| {
            let encoding = cbor::encode(&v);
            Ok((wire::to_link(&v)?, encoding))
        })?;
        let keys = ascending(f.required("keys")?, |v| {
            let encoding = cbor::encode(&v);
            Ok((Key::decode(&encoding)?, encoding))
        })?;
        let max_message_bytes = match f.required("max_message_bytes")? {
            Value::Uint(n) => n,
            _ => return Err(Error::Invalid("a size that isn't an integer")),
        };
        let logs = match f.optional("logs") {
            Some(v) => {
                let logs = wire::to_hash_set(v)?;
                if logs.is_empty() {
                    return Err(Error::Invalid("logs that list no log"));
                }
                logs
            }
            None => BTreeSet::new(),
        };
        f.finish()?;
        Descriptor::new(
            endpoint,
            versions,
            extensions,
            languages,
            keys,
            max_message_bytes,
            logs,
        )
        .ok_or(Error::Invalid("not a valid descriptor"))
    }
}

/// An absolute URI whose scheme is `https`, with an authority that isn't empty, or whose scheme
/// is `http`, with a loopback authority.
fn is_endpoint(s: &str) -> bool {
    match (s.strip_prefix("https://"), s.strip_prefix("http://")) {
        (Some(rest), _) => !authority(rest).is_empty(),
        (_, Some(rest)) => is_loopback(authority(rest)),
        _ => false,
    }
}

/// The authority of a URI, given what follows its `scheme://`.
fn authority(rest: &str) -> &str {
    rest.split(['/', '?', '#']).next().unwrap_or_default()
}

/// `127.0.0.1`, `[::1]` or `localhost`, with or without a port of one or more digits.
fn is_loopback(authority: &str) -> bool {
    ["127.0.0.1", "[::1]", "localhost"].iter().any(|host| {
        authority.strip_prefix(host).is_some_and(|port| {
            port.is_empty()
                || port
                    .strip_prefix(':')
                    .is_some_and(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
        })
    })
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
