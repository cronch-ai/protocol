//// `signed/v1` verification (`spec/signed-v1.md`) of any signed bytes, so that a node checks a
//// signature on a structure of its own, such as an extension's, without signature code of its
//// own.

import gleam/option.{type Option}

/// Signatures of some signed bytes, one under each algorithm of a key: an Ed25519 signature of 64
/// bytes, an ML-DSA-65 signature of 3,309 bytes, or both.
pub type Signatures {
  Signatures(ed25519: Option(BitArray), ml_dsa_65: Option(BitArray))
}

/// Whether `signatures` are a valid `signed/v1` signature of `message` under `key`, a key's text
/// form (the lowercase hex of its encoding): one by each of the key's public keys, each verifying
/// (`spec/signed-v1.md`, Section 5). `message` is the signed bytes, domain-separation prefix
/// included. `Error` if `key` isn't a key's text form or a signature has the wrong length.
@external(javascript, "../cronch_protocol_ffi.mts", "verify_bytes")
pub fn verify(
  key: String,
  message: BitArray,
  signatures: Signatures,
) -> Result(Bool, String)
