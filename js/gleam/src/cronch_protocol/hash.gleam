//// Content hashes (`spec/core.md`, "Content Hashes"): the SHA-256 of an object's encoding, written
//// as a CIDv1 of the `dag-cbor` codec in lowercase base32, `bafyrei...`. The encoding `a0` (the
//// empty map) has the hash `bafyreigbtj4x7ip5legnfznufuopl4sg4knzc2cof6duas4b3q2fy6swua`.

import gleam/result

/// A content hash. It has one text form, so two hashes are equal exactly when their texts are.
pub opaque type Hash {
  Hash(text: String)
}

/// The content hash of the object whose encoding is `bytes`.
pub fn of(bytes: BitArray) -> Hash {
  Hash(hash_of(bytes))
}

/// The hash written `text`, or `Error(Nil)` if `text` isn't a hash's one text form (any other
/// codec, uppercase, or nonzero padding bits).
pub fn parse(text: String) -> Result(Hash, Nil) {
  digest_of(text) |> result.replace(Hash(text))
}

/// The hash whose SHA-256 digest is `digest`, if it's 32 bytes.
pub fn from_digest(digest: BitArray) -> Result(Hash, Nil) {
  format_hash(digest) |> result.map(Hash)
}

pub fn to_string(hash: Hash) -> String {
  hash.text
}

/// The hash's SHA-256 digest: 32 bytes.
pub fn digest(hash: Hash) -> BitArray {
  let assert Ok(digest) = digest_of(hash.text) as "a parsed hash has a digest"
  digest
}

@external(javascript, "../cronch_protocol_ffi.mts", "hash_of")
fn hash_of(bytes: BitArray) -> String

@external(javascript, "../cronch_protocol_ffi.mts", "parse_hash")
fn digest_of(text: String) -> Result(BitArray, Nil)

@external(javascript, "../cronch_protocol_ffi.mts", "format_hash")
fn format_hash(digest: BitArray) -> Result(String, Nil)
