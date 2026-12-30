use crate::cbor::Value;
use crate::hash::Hash;
use crate::message::{Extension, Outcome, Reason, Response, Solve};
use crate::object::Goal;
use crate::object::Object;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use serde::de::{Deserializer, Error as _, MapAccess, SeqAccess};
use serde::ser::Serializer;
use serde::{Deserialize, Serialize};

impl Serialize for Hash {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Hash {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Hash, D::Error> {
        String::deserialize(d)?.parse().map_err(D::Error::custom)
    }
}

/// A goal outside an `Object`, still marked with its type.
#[derive(Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
enum Tagged<G> {
    Goal(G),
}

/// Any reason that isn't one of the core's is read as an extension's. Encoding checks it.
impl Serialize for Reason {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for Reason {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Reason, D::Error> {
        let reason = String::deserialize(d)?;
        Ok(match reason.as_str() {
            "unsolved" => Reason::Unsolved,
            "unsupported" => Reason::Unsupported,
            "refused" => Reason::Refused,
            "missing" => Reason::Missing,
            _ => Reason::Extension(reason),
        })
    }
}

#[cfg(feature = "tsify")]
#[wasm_bindgen::prelude::wasm_bindgen(typescript_custom_section)]
const EXTENSION: &'static str = r#"
/**
 * A value in an extension's call or result, which the core does not read. Integers are read as
 * `BigInt`s, and may be written as either.
 */
export type ExtensionValue =
  | bigint
  | number
  | string
  | Uint8Array
  | ExtensionValue[]
  | { [key: string]: ExtensionValue };

export type Extension = { type: `${string}:${string}` } & { [key: string]: ExtensionValue };
"#;

impl Serialize for Extension {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let kind = Value::Text(self.kind().into());
        let mut entries = vec![("type", Opaque(&kind))];
        for (k, v) in self.fields() {
            entries.push((text::<S::Error>(k)?, Opaque(v)));
        }
        s.collect_map(entries)
    }
}

impl<'de> Deserialize<'de> for Extension {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Extension, D::Error> {
        let OpaqueBuf(Value::Map(entries)) = OpaqueBuf::deserialize(d)? else {
            return Err(D::Error::custom(
                "an extension's call or result isn't a map",
            ));
        };
        let mut kind = None;
        let mut fields = Vec::new();
        for (k, v) in entries {
            let k = String::from_utf8(k).map_err(D::Error::custom)?;
            match (k.as_str(), v) {
                ("type", Value::Text(t)) => {
                    kind = Some(String::from_utf8(t).map_err(D::Error::custom)?)
                }
                ("type", _) => return Err(D::Error::custom("`type` isn't a string")),
                (_, v) => fields.push((k, v)),
            }
        }
        let kind = kind.ok_or_else(|| D::Error::missing_field("type"))?;
        Extension::new(&kind, fields)
            .ok_or_else(|| D::Error::custom("not an extension's call or result"))
    }
}

fn text<E: serde::ser::Error>(bytes: &[u8]) -> Result<&str, E> {
    core::str::from_utf8(bytes).map_err(E::custom)
}

/// A value an extension defines, which the core does not read. An integer is written as a
/// `u128`, so that JavaScript reads every one as a `BigInt`.
struct Opaque<'a>(&'a Value);

impl Serialize for Opaque<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            Value::Uint(n) => s.serialize_u128(u128::from(*n)),
            Value::Bytes(b) => s.serialize_bytes(b),
            Value::Text(t) => s.serialize_str(text(t)?),
            // A link is written as DAG-JSON writes one: a map whose one key is `/`.
            Value::Link(b) => {
                let h = crate::Hash::from_link(b)
                    .ok_or_else(|| serde::ser::Error::custom("not a link"))?;
                s.collect_map([("/", alloc::string::ToString::to_string(&h))])
            }
            Value::Array(items) => s.collect_seq(items.iter().map(Opaque)),
            Value::Map(entries) => {
                let mut map = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    map.push((text::<S::Error>(k)?, Opaque(v)));
                }
                s.collect_map(map)
            }
        }
    }
}

/// Reads an unsigned integer, bytes, a string, an array or a map of strings to such values, and
/// nothing else. A map's keys end up in canonical order.
struct OpaqueBuf(Value);

impl<'de> Deserialize<'de> for OpaqueBuf {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<OpaqueBuf, D::Error> {
        struct Visitor;

        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = OpaqueBuf;

            fn expecting(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
                f.write_str("an unsigned integer, bytes, a string, an array or a map")
            }

            fn visit_u64<E>(self, n: u64) -> Result<OpaqueBuf, E> {
                Ok(OpaqueBuf(Value::Uint(n)))
            }

            fn visit_i64<E: serde::de::Error>(self, n: i64) -> Result<OpaqueBuf, E> {
                u64::try_from(n)
                    .map(|n| OpaqueBuf(Value::Uint(n)))
                    .map_err(|_| E::custom("a negative integer"))
            }

            fn visit_u128<E: serde::de::Error>(self, n: u128) -> Result<OpaqueBuf, E> {
                u64::try_from(n)
                    .map(|n| OpaqueBuf(Value::Uint(n)))
                    .map_err(|_| E::custom("an integer above 2^64 - 1"))
            }

            fn visit_str<E>(self, s: &str) -> Result<OpaqueBuf, E> {
                Ok(OpaqueBuf(Value::Text(s.as_bytes().to_vec())))
            }

            fn visit_string<E>(self, s: String) -> Result<OpaqueBuf, E> {
                Ok(OpaqueBuf(Value::Text(s.into_bytes())))
            }

            fn visit_bytes<E>(self, bytes: &[u8]) -> Result<OpaqueBuf, E> {
                Ok(OpaqueBuf(Value::Bytes(bytes.to_vec())))
            }

            fn visit_byte_buf<E>(self, bytes: Vec<u8>) -> Result<OpaqueBuf, E> {
                Ok(OpaqueBuf(Value::Bytes(bytes)))
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<OpaqueBuf, A::Error> {
                let mut items = Vec::new();
                while let Some(OpaqueBuf(item)) = seq.next_element()? {
                    items.push(item);
                }
                Ok(OpaqueBuf(Value::Array(items)))
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<OpaqueBuf, A::Error> {
                let mut entries = Vec::new();
                while let Some((k, OpaqueBuf(v))) = map.next_entry::<String, OpaqueBuf>()? {
                    entries.push((k.into_bytes(), v));
                }
                entries.sort_by(|(a, _), (b, _)| crate::wire::key_order(a, b));
                if entries.windows(2).any(|w| w[0].0 == w[1].0) {
                    return Err(A::Error::custom("a key twice in one map"));
                }
                if let [(k, Value::Text(t))] = entries.as_slice() {
                    if k.as_slice() == b"/" {
                        let h: crate::Hash = core::str::from_utf8(t)
                            .map_err(A::Error::custom)?
                            .parse()
                            .map_err(A::Error::custom)?;
                        return Ok(OpaqueBuf(h.to_link()));
                    }
                }
                Ok(OpaqueBuf(Value::Map(entries)))
            }
        }

        d.deserialize_any(Visitor)
    }
}

struct Bytes<'a>(&'a [u8]);

impl Serialize for Bytes<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_bytes(self.0)
    }
}

/// Reads bytes, and nothing else that a deserializer could turn into bytes, such as a string.
struct ByteBuf(Vec<u8>);

impl<'de> Deserialize<'de> for ByteBuf {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<ByteBuf, D::Error> {
        struct Visitor;

        impl serde::de::Visitor<'_> for Visitor {
            type Value = ByteBuf;

            fn expecting(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
                f.write_str("bytes")
            }

            fn visit_bytes<E>(self, bytes: &[u8]) -> Result<ByteBuf, E> {
                Ok(ByteBuf(bytes.to_vec()))
            }

            fn visit_byte_buf<E>(self, bytes: Vec<u8>) -> Result<ByteBuf, E> {
                Ok(ByteBuf(bytes))
            }
        }

        d.deserialize_byte_buf(Visitor)
    }
}

pub mod bytes {
    use super::*;

    pub fn serialize<S: Serializer>(bytes: &[u8], s: S) -> Result<S::Ok, S::Error> {
        Bytes(bytes).serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
        Ok(ByteBuf::deserialize(d)?.0)
    }
}

pub mod optional_bytes {
    use super::*;

    pub fn serialize<S: Serializer>(bytes: &Option<Vec<u8>>, s: S) -> Result<S::Ok, S::Error> {
        bytes.as_deref().map(Bytes).serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Vec<u8>>, D::Error> {
        Ok(Option::<ByteBuf>::deserialize(d)?.map(|b| b.0))
    }
}

pub mod byte_map {
    use super::*;

    pub fn serialize<S: Serializer>(
        map: &BTreeMap<String, Vec<u8>>,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        s.collect_map(map.iter().map(|(k, v)| (k, Bytes(v))))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        d: D,
    ) -> Result<BTreeMap<String, Vec<u8>>, D::Error> {
        let map = BTreeMap::<String, ByteBuf>::deserialize(d)?;
        Ok(map.into_iter().map(|(k, v)| (k, v.0)).collect())
    }
}

pub mod solve_fields {
    use super::*;

    #[derive(Serialize)]
    struct Out<'a> {
        goal: Tagged<&'a Goal>,
        #[serde(skip_serializing_if = "<[Object]>::is_empty")]
        objects: &'a [Object],
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct In {
        goal: Tagged<Goal>,
        #[serde(default)]
        objects: Vec<Object>,
    }

    pub fn serialize<S: Serializer>(solve: &Solve, s: S) -> Result<S::Ok, S::Error> {
        Out {
            goal: Tagged::Goal(solve.goal()),
            objects: solve.objects(),
        }
        .serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Solve, D::Error> {
        let In { goal, objects } = In::deserialize(d)?;
        let Tagged::Goal(goal) = goal;
        Solve::carrying(goal, objects).map_err(D::Error::custom)
    }
}

#[derive(Serialize)]
struct ResponseOut<'a> {
    request: &'a Hash,
    result: &'a Outcome,
    #[serde(skip_serializing_if = "<[Object]>::is_empty")]
    objects: &'a [Object],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ResponseIn {
    request: Hash,
    result: Outcome,
    #[serde(default)]
    objects: Vec<Object>,
}

impl Serialize for Response {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        ResponseOut {
            request: &self.request,
            result: &self.result,
            objects: self.objects(),
        }
        .serialize(s)
    }
}

impl<'de> Deserialize<'de> for Response {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Response, D::Error> {
        let ResponseIn {
            request,
            result,
            objects,
        } = ResponseIn::deserialize(d)?;
        Response::carrying(request, result, objects).map_err(D::Error::custom)
    }
}

pub mod hash_field {
    use super::*;

    #[derive(Serialize)]
    struct Out<'a> {
        hash: &'a Hash,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct In {
        hash: Hash,
    }

    pub fn serialize<S: Serializer>(hash: &Hash, s: S) -> Result<S::Ok, S::Error> {
        Out { hash }.serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Hash, D::Error> {
        Ok(In::deserialize(d)?.hash)
    }
}

/// A form: any value of the profile, written as [`Opaque`] writes one.
pub mod form {
    use super::*;

    pub fn serialize<S: Serializer>(value: &Value, s: S) -> Result<S::Ok, S::Error> {
        Opaque(value).serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Value, D::Error> {
        Ok(OpaqueBuf::deserialize(d)?.0)
    }
}
