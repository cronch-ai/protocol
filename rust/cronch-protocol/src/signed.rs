//! The `signed/v1` extension: signatures over the envelope by its sender's key, a public key of
//! Ed25519, of ML-DSA-65, or of both, and over a check receipt by the key of whoever ran the
//! checker.
//! Signing and verification need the `crypto` feature.

use crate::cbor;
use crate::cbor::Value;
use crate::error::Error;
use crate::message::{Envelope, Failure, Reason};
use crate::object::{decode_value, CheckReceipt, CheckRun, Tool};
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

/// The domain-separation prefix of a check receipt's signed bytes.
pub const CHECK_RECEIPT_PREFIX: &[u8; 24] = b"cronch/check-receipt/v1\0";
/// The domain-separation prefix of a check run's signed bytes: a check receipt in the form that
/// earlier versions of the protocol wrote.
pub const CHECK_RUN_PREFIX: &[u8; 20] = b"cronch/check-run/v1\0";
/// What the bytes a tool's signatures cover begin with.
pub const TOOL_PREFIX: &[u8; 15] = b"cronch/tool/v1\0";

/// The algorithms' names in the IANA "JSON Web Signature and Encryption Algorithms" registry:
/// <https://www.rfc-editor.org/rfc/rfc9864#section-2.2> and
/// <https://www.rfc-editor.org/rfc/rfc9964#section-8.1.4.2>.
pub const ED25519: &str = "Ed25519";
pub const ML_DSA_65: &str = "ML-DSA-65";

pub const ED25519_PUBLIC_KEY_LEN: usize = 32;
pub const ED25519_SIGNATURE_LEN: usize = 64;
/// The sizes of FIPS 204, Table 2: <https://doi.org/10.6028/NIST.FIPS.204>.
pub const ML_DSA_65_PUBLIC_KEY_LEN: usize = 1952;
pub const ML_DSA_65_SIGNATURE_LEN: usize = 3309;

/// One value per algorithm, at least one of them present: the shape of a key, of its signatures,
/// and of its private keys.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PerAlgorithm<E, M> {
    ed25519: Option<E>,
    ml_dsa_65: Option<M>,
}

impl<E, M> PerAlgorithm<E, M> {
    /// `None` if both are absent.
    pub fn new(ed25519: Option<E>, ml_dsa_65: Option<M>) -> Option<Self> {
        (ed25519.is_some() || ml_dsa_65.is_some()).then_some(PerAlgorithm { ed25519, ml_dsa_65 })
    }
    pub fn ed25519(&self) -> Option<&E> {
        self.ed25519.as_ref()
    }
    pub fn ml_dsa_65(&self) -> Option<&M> {
        self.ml_dsa_65.as_ref()
    }
    /// Whether `other` has a value for exactly the algorithms that this has.
    pub fn same_algorithms<F, N>(&self, other: &PerAlgorithm<F, N>) -> bool {
        self.ed25519.is_some() == other.ed25519.is_some()
            && self.ml_dsa_65.is_some() == other.ml_dsa_65.is_some()
    }
}

impl<const E: usize, const M: usize> PerAlgorithm<[u8; E], [u8; M]> {
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.as_value())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        Self::from_value(decode_value(bytes)?)
    }

    pub(crate) fn as_value(&self) -> Value {
        let mut entries = Vec::new();
        if let Some(e) = &self.ed25519 {
            entries.push((ED25519, wire::bytes(e)));
        }
        if let Some(m) = &self.ml_dsa_65 {
            entries.push((ML_DSA_65, wire::bytes(m)));
        }
        wire::map(entries)
    }

    pub(crate) fn from_value(value: Value) -> Result<Self, Error> {
        let mut f = match value {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("a key or signatures that isn't a map")),
        };
        let ed25519 = f.optional(ED25519).map(sized).transpose()?;
        let ml_dsa_65 = f.optional(ML_DSA_65).map(sized).transpose()?;
        f.finish()?;
        PerAlgorithm::new(ed25519, ml_dsa_65).ok_or(Error::Invalid("an empty key or signatures"))
    }
}

fn sized<const N: usize>(value: Value) -> Result<[u8; N], Error> {
    wire::to_bytes(value)?
        .try_into()
        .map_err(|_| Error::Invalid("a public key or signature of the wrong size"))
}

/// A signer's key: a public key of Ed25519 or ML-DSA-65 or both, encoded as
/// <https://www.rfc-editor.org/rfc/rfc8032#section-5.1.5> and FIPS 204's pkEncode specify. Not
/// necessarily valid.
pub type Key = PerAlgorithm<[u8; ED25519_PUBLIC_KEY_LEN], [u8; ML_DSA_65_PUBLIC_KEY_LEN]>;

/// One signature by each public key of a key: Ed25519's R then S, as
/// <https://www.rfc-editor.org/rfc/rfc8032#section-5.1.6> encodes them, and FIPS 204's sigEncode.
pub type Signatures = PerAlgorithm<[u8; ED25519_SIGNATURE_LEN], [u8; ML_DSA_65_SIGNATURE_LEN]>;

/// The private keys of a key, as 32-byte seeds: Ed25519's of
/// <https://www.rfc-editor.org/rfc/rfc8032#section-5.1.5>, and ML-DSA-65's ξ, which
/// <https://www.rfc-editor.org/rfc/rfc9964#section-4> also stores.
pub type SecretKey = PerAlgorithm<[u8; 32], [u8; 32]>;

impl Signatures {
    /// Signatures of the right sizes for `key`, all zero, to be replaced once the bytes they
    /// cover are known.
    #[cfg_attr(
        not(all(feature = "crypto", any(feature = "exchange", feature = "execution"))),
        allow(dead_code)
    )]
    pub(crate) fn placeholder(key: &Key) -> Signatures {
        PerAlgorithm {
            ed25519: key.ed25519.map(|_| [0; ED25519_SIGNATURE_LEN]),
            ml_dsa_65: key.ml_dsa_65.map(|_| [0; ML_DSA_65_SIGNATURE_LEN]),
        }
    }
}

/// The text form: the key's encoding as lowercase hex digits.
impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.encode() {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Debug for Signatures {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Signatures")
            .field("ed25519", &self.ed25519.is_some())
            .field("ml_dsa_65", &self.ml_dsa_65.is_some())
            .finish()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseKeyError;

impl fmt::Display for ParseKeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("not a key's text form: its encoding as lowercase hex digits")
    }
}

/// Reads the text form. Only lowercase hex is accepted, so a key has one text form.
impl FromStr for Key {
    type Err = ParseKeyError;

    fn from_str(s: &str) -> Result<Key, ParseKeyError> {
        let hex = s.as_bytes();
        if !hex.len().is_multiple_of(2) {
            return Err(ParseKeyError);
        }
        let (pairs, _) = hex.as_chunks::<2>();
        let bytes = pairs
            .iter()
            .map(|[hi, lo]| Ok((nibble(*hi)? << 4) | nibble(*lo)?))
            .collect::<Result<Vec<u8>, ParseKeyError>>()?;
        Key::decode(&bytes).map_err(|_| ParseKeyError)
    }
}

fn nibble(c: u8) -> Result<u8, ParseKeyError> {
    match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        _ => Err(ParseKeyError),
    }
}

/// The extension data: the signer's key, the intended receiver's if any, and the signatures of
/// the signed bytes, one by each public key of the signer's key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Signed {
    key: Key,
    audience: Option<Key>,
    signature: Signatures,
}

impl Signed {
    /// `None` unless `signature` has a signature for exactly the algorithms of `key`.
    pub fn new(key: Key, audience: Option<Key>, signature: Signatures) -> Option<Signed> {
        key.same_algorithms(&signature).then_some(Signed {
            key,
            audience,
            signature,
        })
    }
    pub fn key(&self) -> &Key {
        &self.key
    }
    pub fn audience(&self) -> Option<&Key> {
        self.audience.as_ref()
    }
    pub fn signature(&self) -> &Signatures {
        &self.signature
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut entries = unsigned_entries(&self.key, self.audience.as_ref());
        entries.push(("signature", self.signature.as_value()));
        cbor::encode(&wire::map(entries))
    }

    pub fn decode(bytes: &[u8]) -> Result<Signed, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("signed/v1 data isn't a map")),
        };
        let key = Key::from_value(f.required("key")?)?;
        let audience = f.optional("audience").map(Key::from_value).transpose()?;
        let signature = Signatures::from_value(f.required("signature")?)?;
        f.finish()?;
        Signed::new(key, audience, signature).ok_or(Error::Invalid(
            "signatures for other algorithms than the key's",
        ))
    }

    /// The data `envelope` carries, if any, without verifying it.
    pub fn of(envelope: &Envelope) -> Result<Option<Signed>, Error> {
        envelope
            .data(NAMESPACE)
            .map(|data| Signed::decode(data))
            .transpose()
    }
}

fn unsigned_entries(key: &Key, audience: Option<&Key>) -> Vec<(&'static str, Value)> {
    let mut entries = vec![("key", key.as_value())];
    if let Some(audience) = audience {
        entries.push(("audience", audience.as_value()));
    }
    entries
}

/// Why a node discards a message, or does not trust a check receipt, because of its `signed/v1`
/// data.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    /// The data is not `signed/v1` data.
    Invalid(Error),
    /// A signature does not verify.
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

/// The bytes that the signatures of `envelope` by `key`, for `audience`, cover. Any `signed/v1`
/// data that `envelope` carries is replaced, and its requirements are kept as they are.
pub fn signed_bytes(envelope: &Envelope, key: &Key, audience: Option<&Key>) -> Vec<u8> {
    let mut unsigned = envelope.clone();
    let data = cbor::encode(&wire::map(unsigned_entries(key, audience)));
    unsigned.replace_data(NAMESPACE.to_string(), data);
    let mut out = PREFIX.to_vec();
    out.extend_from_slice(&unsigned.encode());
    out
}

/// The bytes that the signatures of `receipt` by `key` cover. Any `signed` data that `receipt`
/// carries is replaced.
pub fn check_receipt_signed_bytes(receipt: &CheckReceipt, key: &Key) -> Vec<u8> {
    let mut unsigned = receipt.clone();
    unsigned.signed = cbor::encode(&wire::map(unsigned_entries(key, None)));
    let mut out = CHECK_RECEIPT_PREFIX.to_vec();
    out.extend_from_slice(&unsigned.encode());
    out
}

/// The bytes that the signatures of `run` by `key` cover. Any `signed` data that `run` carries is
/// replaced.
pub fn check_run_signed_bytes(run: &CheckRun, key: &Key) -> Vec<u8> {
    let mut unsigned = run.clone();
    unsigned.signed = cbor::encode(&wire::map(unsigned_entries(key, None)));
    let mut out = CHECK_RUN_PREFIX.to_vec();
    out.extend_from_slice(&unsigned.encode());
    out
}

/// The bytes that the signatures of `tool` by `key` cover. Any `signed` data that `tool` carries
/// is replaced.
pub fn tool_signed_bytes(tool: &Tool, key: &Key) -> Vec<u8> {
    let mut unsigned = tool.clone();
    unsigned.signed = cbor::encode(&wire::map(unsigned_entries(key, None)));
    let mut out = TOOL_PREFIX.to_vec();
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
pub fn is_required(envelope: &Envelope) -> bool {
    envelope.is_required(NAMESPACE)
}

#[cfg(feature = "crypto")]
pub use crypto::{
    public_key, sign, sign_bytes, sign_check_receipt, sign_tool, verify, verify_bytes,
    verify_check_receipt, verify_check_run, verify_tool,
};

#[cfg(feature = "crypto")]
mod crypto {
    use super::{
        check_receipt_signed_bytes, check_run_signed_bytes, signed_bytes, tool_signed_bytes,
        unsigned_entries, Discard, Key, PerAlgorithm, SecretKey, Signatures, Signed, NAMESPACE,
    };
    use crate::error::Error;
    use crate::hash::Hash;
    use crate::message::Envelope;
    use crate::object::{CheckReceipt, CheckResult, CheckRun, Tool};
    use crate::{cbor, wire};
    use alloc::string::ToString;
    use alloc::vec::Vec;
    use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
    use ml_dsa::{EncodedVerifyingKey, MlDsa65, Signature as MlDsaSignature};
    use ml_dsa::{SigningKey as MlDsaSigningKey, VerifyingKey as MlDsaVerifyingKey};

    /// The empty context string that <https://www.rfc-editor.org/rfc/rfc9964#section-5> requires.
    const CONTEXT: &[u8] = b"";

    /// The key of `secret_key`'s private keys: Ed25519's as
    /// <https://www.rfc-editor.org/rfc/rfc8032#section-5.1.5> derives it, and ML-DSA-65's by
    /// ML-DSA.KeyGen_internal of FIPS 204 from the seed ξ.
    pub fn public_key(secret_key: &SecretKey) -> Key {
        PerAlgorithm {
            ed25519: secret_key
                .ed25519
                .map(|seed| SigningKey::from_bytes(&seed).verifying_key().to_bytes()),
            ml_dsa_65: secret_key.ml_dsa_65.map(|seed| {
                MlDsaSigningKey::<MlDsa65>::from_seed(&seed.into())
                    .expanded_key()
                    .verifying_key()
                    .encode()
                    .into()
            }),
        }
    }

    /// Signs `message` with each of `secret_key`'s private keys. ML-DSA-65 signs with the
    /// deterministic variant of FIPS 204, Section 3.4, so that the same message has the same
    /// signatures. `None` only if ML-DSA-65's rejection sampling exhausts the 16-bit counter of
    /// FIPS 204's ExpandMask.
    pub fn sign_bytes(secret_key: &SecretKey, message: &[u8]) -> Option<Signatures> {
        let ml_dsa_65 = match secret_key.ml_dsa_65 {
            Some(seed) => {
                let signature = MlDsaSigningKey::<MlDsa65>::from_seed(&seed.into())
                    .expanded_key()
                    .sign_deterministic(message, CONTEXT)
                    .ok()?;
                Some(signature.encode().into())
            }
            None => None,
        };
        Some(PerAlgorithm {
            ed25519: secret_key
                .ed25519
                .map(|seed| SigningKey::from_bytes(&seed).sign(message).to_bytes()),
            ml_dsa_65,
        })
    }

    /// Whether every signature verifies under its public key of `key`, and `signatures` has one
    /// for each, as <https://www.rfc-editor.org/rfc/rfc10073#section-3.3> requires.
    pub fn verify_bytes(key: &Key, message: &[u8], signatures: &Signatures) -> bool {
        let ed25519 = match (&key.ed25519, &signatures.ed25519) {
            (Some(k), Some(s)) => verify_ed25519(k, message, s),
            (None, None) => true,
            _ => false,
        };
        let ml_dsa_65 = match (&key.ml_dsa_65, &signatures.ml_dsa_65) {
            (Some(k), Some(s)) => {
                MlDsaSignature::<MlDsa65>::decode(&(*s).into()).is_some_and(|s| {
                    MlDsaVerifyingKey::<MlDsa65>::decode(&EncodedVerifyingKey::<MlDsa65>::from(*k))
                        .verify_with_context(message, CONTEXT, &s)
                })
            }
            (None, None) => true,
            _ => false,
        };
        ed25519 && ml_dsa_65
    }

    /// Signs `envelope` with `secret_key`, for `audience` if given, replacing any signature, and
    /// returns the key, or `None` if `sign_bytes` fails. The signature is required if `required`.
    /// The signed bytes include whether it is, so this sets it before signing.
    pub fn sign(
        envelope: &mut Envelope,
        secret_key: &SecretKey,
        audience: Option<Key>,
        required: bool,
    ) -> Option<Key> {
        let key = public_key(secret_key);
        let unsigned = cbor::encode(&wire::map(unsigned_entries(&key, audience.as_ref())));
        envelope.insert_extension(NAMESPACE.to_string(), unsigned, required);
        let message = signed_bytes(envelope, &key, audience.as_ref());
        let data = Signed {
            key,
            audience,
            signature: sign_bytes(secret_key, &message)?,
        }
        .encode();
        envelope.replace_data(NAMESPACE.to_string(), data);
        Some(key)
    }

    /// The key that signed `envelope`, or `None` if it is unsigned. `receiver` holds the
    /// receiver's own keys, against which any audience is checked.
    pub fn verify(envelope: &Envelope, receiver: &[Key]) -> Result<Option<Key>, Discard> {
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

    /// The check receipt that says `checker` returned `result` on `construction` against `goal`,
    /// signed with `secret_key`, or `None` if `sign_bytes` fails.
    pub fn sign_check_receipt(
        construction: Hash,
        goal: Hash,
        checker: Hash,
        result: CheckResult,
        secret_key: &SecretKey,
    ) -> Option<CheckReceipt> {
        let key = public_key(secret_key);
        let mut receipt = CheckReceipt {
            construction,
            goal,
            checker,
            result,
            signed: Vec::new(),
        };
        let signature = sign_bytes(secret_key, &check_receipt_signed_bytes(&receipt, &key))?;
        receipt.signed = Signed {
            key,
            audience: None,
            signature,
        }
        .encode();
        Some(receipt)
    }

    /// The key that signed `receipt`.
    pub fn verify_check_receipt(receipt: &CheckReceipt) -> Result<Key, Discard> {
        verify_unaddressed(
            &receipt.signed,
            "a check receipt names no audience",
            |key| check_receipt_signed_bytes(receipt, key),
        )
    }

    /// The key that signed `run`, a check receipt in the form that earlier versions of the
    /// protocol wrote.
    pub fn verify_check_run(run: &CheckRun) -> Result<Key, Discard> {
        verify_unaddressed(&run.signed, "a check run names no audience", |key| {
            check_run_signed_bytes(run, key)
        })
    }

    /// The key that signed an object whose `signed` is `data` and whose signed bytes by a key are
    /// `message(key)`.
    fn verify_unaddressed(
        data: &[u8],
        addressed: &'static str,
        message: impl Fn(&Key) -> Vec<u8>,
    ) -> Result<Key, Discard> {
        let signed = Signed::decode(data).map_err(Discard::Invalid)?;
        if signed.audience.is_some() {
            return Err(Discard::Invalid(Error::Invalid(addressed)));
        }
        if !verify_bytes(&signed.key, &message(&signed.key), &signed.signature) {
            return Err(Discard::BadSignature);
        }
        Ok(signed.key)
    }

    /// The tool that says `program`, built from `built_from`, is a `role` for `language`, signed
    /// with `secret_key`, or `None` if `sign_bytes` fails.
    pub fn sign_tool(
        role: &str,
        language: Hash,
        program: Hash,
        built_from: Hash,
        secret_key: &SecretKey,
    ) -> Option<Tool> {
        let key = public_key(secret_key);
        let mut tool = Tool {
            role: role.into(),
            language,
            program,
            built_from,
            signed: Vec::new(),
        };
        let signature = sign_bytes(secret_key, &tool_signed_bytes(&tool, &key))?;
        tool.signed = Signed {
            key,
            audience: None,
            signature,
        }
        .encode();
        Some(tool)
    }

    /// The key that signed `tool`.
    pub fn verify_tool(tool: &Tool) -> Result<Key, Discard> {
        let signed = Signed::decode(&tool.signed).map_err(Discard::Invalid)?;
        if signed.audience.is_some() {
            return Err(Discard::Invalid(Error::Invalid("a tool names no audience")));
        }
        let message = tool_signed_bytes(tool, &signed.key);
        if !verify_bytes(&signed.key, &message, &signed.signature) {
            return Err(Discard::BadSignature);
        }
        Ok(signed.key)
    }

    fn verify_ed25519(key: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> bool {
        let (r, _) = signature.split_at(32);
        // `verify_strict` checks everything else, but accepts a y-coordinate >= p.
        if !is_canonical(key) || !is_canonical(r) {
            return false;
        }
        VerifyingKey::from_bytes(key).is_ok_and(|k| {
            k.verify_strict(message, &Signature::from_bytes(signature))
                .is_ok()
        })
    }

    fn is_canonical(point: &[u8]) -> bool {
        match point {
            [first, middle @ .., last] if middle.len() == 30 => {
                !(*last & 0x7f == 0x7f && middle.iter().all(|&b| b == 0xff) && *first >= 0xed)
            }
            _ => false,
        }
    }
}
