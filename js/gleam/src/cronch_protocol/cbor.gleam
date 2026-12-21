//// Values of the protocol's encoding profile (`spec/core.md`, Section 2), read and written by the
//// package: a node writes no CBOR itself, even for a structure the package has no type for, such
//// as an extension's.

import cronch_protocol/hash.{type Hash}
import gleam/list

/// A value of the encoding profile.
pub type Value {
  /// An unsigned integer. On JavaScript an integer is exact only up to 2^53 - 1, so `decode`
  /// refuses a larger one rather than read another number.
  Uint(Int)
  Bytes(BitArray)
  Text(String)
  Array(List(Value))
  /// A map with text keys, its entries in any order: `encode` sorts them by their keys'
  /// encodings, and `decode` gives them in that order. Two entries with one key aren't a map.
  Map(List(#(String, Value)))
  /// A link (tag 42 around a CID) to the object with that content hash.
  Link(Hash)
}

/// The one canonical encoding of `value`: each map's keys in the order of their encodings, every
/// argument in its shortest form. `Error` for anything outside the profile, such as a negative
/// integer, a map with one key twice, or nesting deeper than 16 levels.
@external(javascript, "../cronch_protocol_ffi.mts", "encode_cbor")
pub fn encode(value: Value) -> Result(BitArray, String)

/// The value `bytes` encode, if they're exactly one value of the profile in its canonical
/// encoding.
pub fn decode(bytes: BitArray) -> Result(Value, Nil) {
  decode_cbor(bytes, fn(text) {
    let assert Ok(hash) = hash.parse(text) as "a decoded link names a hash"
    Link(hash)
  })
}

@external(javascript, "../cronch_protocol_ffi.mts", "decode_cbor")
fn decode_cbor(bytes: BitArray, link: fn(String) -> Value) -> Result(Value, Nil)

/// The value at key `key` of a map, if `value` is one and has it.
pub fn field(value: Value, key: String) -> Result(Value, Nil) {
  case value {
    Map(entries) -> list.key_find(entries, key)
    _ -> Error(Nil)
  }
}
