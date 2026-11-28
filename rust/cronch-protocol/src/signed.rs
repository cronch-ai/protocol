//! The `signed/v1` extension: an Ed25519 signature over the envelope by its sender's key.
//! Signing and verification need the `ed25519` feature.

use crate::cbor;
use crate::cbor::Value;
use crate::error::Error;
use crate::message::{Envelope, Failure, Reason};
use crate::object::decode_value;
use crate::wire::{self, Fields};
use alloc::string::ToString;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::str::FromStr;

pub const NAMESPACE: &str = "signed/v1";

/// The failure reason for a call that is not signed by a key the responder accepts.
pub const REQUIRED: &str = "signed/v1:required";

/// The domain-separation prefix of the signed bytes.
pub const PREFIX: &[u8; 17] = b"cronch/signed/v1\0";

pub const PUBLIC_KEY_LEN: usize = 32;
pub const SIGNATURE_LEN: usize = 64;

/// An Ed25519 public key, encoded as <https://www.rfc-editor.org/rfc/rfc8032#section-5.1.5> specifies. Not necessarily valid.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicKey(pub [u8; PUBLIC_KEY_LEN]);

/// The text form: `ed25519:` and 64 lowercase hex digits.
impl fmt::Display for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ed25519:")?;
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParsePublicKeyError;

impl fmt::Display for ParsePublicKeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("not a public key's text form: `ed25519:` and 64 lowercase hex digits")
    }
}

/// Reads the text form. Only lowercase hex is accepted, so a key has one text form.
impl FromStr for PublicKey {
    type Err = ParsePublicKeyError;

    fn from_str(s: &str) -> Result<PublicKey, ParsePublicKeyError> {
        let hex = s
            .strip_prefix("ed25519:")
            .ok_or(ParsePublicKeyError)?
            .as_bytes();
        if hex.len() != 2 * PUBLIC_KEY_LEN {
            return Err(ParsePublicKeyError);
        }
        let (pairs, _) = hex.as_chunks::<2>();
        let mut key = [0u8; PUBLIC_KEY_LEN];
        for (byte, [hi, lo]) in key.iter_mut().zip(pairs) {
            *byte = (nibble(*hi)? << 4) | nibble(*lo)?;
        }
        Ok(PublicKey(key))
    }
}

fn nibble(c: u8) -> Result<u8, ParsePublicKeyError> {
    match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        _ => Err(ParsePublicKeyError),
    }
}

/// The extension data: the signer's key, the intended receiver's if any, and the signature of
/// the signed bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Signed {
    pub key: PublicKey,
    pub audience: Option<PublicKey>,
    /// R, then S, as <https://www.rfc-editor.org/rfc/rfc8032#section-5.1.6> encodes them.
    pub signature: [u8; SIGNATURE_LEN],
}

impl Signed {
    pub fn encode(&self) -> Vec<u8> {
        let mut entries = unsigned_entries(&self.key, self.audience.as_ref());
        entries.push(("signature", wire::bytes(&self.signature)));
        cbor::encode(&wire::map(entries))
    }

    pub fn decode(bytes: &[u8]) -> Result<Signed, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("signed/v1 data isn't a map")),
        };
        let key = public_key_of(f.required("key")?)?;
        let audience = f.optional("audience").map(public_key_of).transpose()?;
        let signature = wire::to_bytes(f.required("signature")?)?
            .try_into()
            .map_err(|_| Error::Invalid("a signature not 64 bytes long"))?;
        f.finish()?;
        Ok(Signed {
            key,
            audience,
            signature,
        })
    }

    /// The data `envelope` carries, if any, without verifying it.
    pub fn of(envelope: &Envelope) -> Result<Option<Signed>, Error> {
        envelope
            .ext
            .get(NAMESPACE)
            .map(|data| Signed::decode(data))
            .transpose()
    }
}

fn public_key_of(value: Value) -> Result<PublicKey, Error> {
    wire::to_bytes(value)?
        .try_into()
        .map(PublicKey)
        .map_err(|_| Error::Invalid("a public key not 32 bytes long"))
}

fn unsigned_entries(key: &PublicKey, audience: Option<&PublicKey>) -> Vec<(&'static str, Value)> {
    let mut entries = vec![("key", wire::bytes(&key.0))];
    if let Some(audience) = audience {
        entries.push(("audience", wire::bytes(&audience.0)));
    }
    entries
}

/// Why a receiver discards a message because of its `signed/v1` data.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    /// The data is not `signed/v1` data.
    Invalid(Error),
    /// The signature does not verify.
    BadSignature,
    /// The message names an audience that is not a key of the receiver.
    WrongAudience,
}

impl fmt::Display for Discard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Discard::Invalid(e) => fmt::Display::fmt(e, f),
            Discard::BadSignature => f.write_str("a signature that doesn't verify"),
            Discard::WrongAudience => f.write_str("a message for another receiver"),
        }
    }
}

impl core::error::Error for Discard {}

/// The bytes that a signature of `envelope` by `key`, for `audience`, covers. Any `signed/v1`
/// data that `envelope` carries is replaced.
pub fn signed_bytes(envelope: &Envelope, key: &PublicKey, audience: Option<&PublicKey>) -> Vec<u8> {
    let mut unsigned = envelope.clone();
    let data = cbor::encode(&wire::map(unsigned_entries(key, audience)));
    unsigned.ext.insert(NAMESPACE.to_string(), data);
    let mut out = PREFIX.to_vec();
    out.extend_from_slice(&unsigned.encode());
    out
}

/// The failure a responder sends for a call not signed by a key it accepts.
pub fn required() -> Failure {
    Failure {
        reason: Reason::Extension(REQUIRED.to_string()),
        detail: None,
    }
}

/// Whether `envelope` requires its receiver to verify its signature.
pub fn is_critical(envelope: &Envelope) -> bool {
    envelope.critical.contains(NAMESPACE)
}

#[cfg(feature = "ed25519")]
pub use crypto::{public_key, sign, verify};
#[cfg(feature = "ed25519")]
pub(crate) use crypto::{sign_bytes, verify_bytes};

#[cfg(feature = "ed25519")]
mod crypto {
    use super::{signed_bytes, Discard, PublicKey, Signed, NAMESPACE};
    use crate::message::Envelope;
    use alloc::string::ToString;
    use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

    /// The public key of an Ed25519 private key, as <https://www.rfc-editor.org/rfc/rfc8032#section-5.1.5> derives it.
    pub fn public_key(secret_key: &[u8; 32]) -> PublicKey {
        PublicKey(
            SigningKey::from_bytes(secret_key)
                .verifying_key()
                .to_bytes(),
        )
    }

    /// Signs `envelope` with `secret_key`, for `audience` if given, replacing any signature, and
    /// returns the public key. The signature is critical if `critical`. The signed bytes include
    /// `critical`, so this sets it before signing.
    pub fn sign(
        envelope: &mut Envelope,
        secret_key: &[u8; 32],
        audience: Option<PublicKey>,
        critical: bool,
    ) -> PublicKey {
        if critical {
            envelope.critical.insert(NAMESPACE.to_string());
        } else {
            envelope.critical.remove(NAMESPACE);
        }
        let key = public_key(secret_key);
        let message = signed_bytes(envelope, &key, audience.as_ref());
        let signature = sign_bytes(secret_key, &message);
        let data = Signed {
            key,
            audience,
            signature,
        }
        .encode();
        envelope.ext.insert(NAMESPACE.to_string(), data);
        key
    }

    /// The key that signed `envelope`, or `None` if it is unsigned. `receiver` holds the
    /// receiver's own keys, against which any audience is checked.
    pub fn verify(
        envelope: &Envelope,
        receiver: &[PublicKey],
    ) -> Result<Option<PublicKey>, Discard> {
        let Some(signed) = Signed::of(envelope).map_err(Discard::Invalid)? else {
            return Ok(None);
        };
        let message = signed_bytes(envelope, &signed.key, signed.audience.as_ref());
        if !verify_bytes(&signed.key, &message, &signed.signature) {
            return Err(Discard::BadSignature);
        }
        if signed
            .audience
            .is_some_and(|audience| !receiver.contains(&audience))
        {
            return Err(Discard::WrongAudience);
        }
        Ok(Some(signed.key))
    }

    /// The Ed25519 signature of `message` by `secret_key`.
    pub(crate) fn sign_bytes(secret_key: &[u8; 32], message: &[u8]) -> [u8; 64] {
        SigningKey::from_bytes(secret_key).sign(message).to_bytes()
    }

    /// Whether `signature` is a valid signature of `message` under `key`, by the strict
    /// conditions of spec/signed-v1.md, Section 5 (2 to 6).
    pub(crate) fn verify_bytes(key: &PublicKey, message: &[u8], signature: &[u8; 64]) -> bool {
        let (r, _) = signature.split_at(32);
        // `verify_strict` checks everything else, but accepts a y-coordinate >= p.
        if !is_canonical(&key.0) || !is_canonical(r) {
            return false;
        }
        VerifyingKey::from_bytes(&key.0).is_ok_and(|k| {
            k.verify_strict(message, &Signature::from_bytes(signature))
                .is_ok()
        })
    }

    /// Whether an encoded point's y-coordinate is less than p = 2^255 - 19.
    fn is_canonical(point: &[u8]) -> bool {
        match point {
            [first, middle @ .., last] if middle.len() == 30 => {
                !(*last & 0x7f == 0x7f && middle.iter().all(|&b| b == 0xff) && *first >= 0xed)
            }
            _ => false,
        }
    }
}
