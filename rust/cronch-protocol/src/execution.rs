//! The `execution/v1` extension: a signed call that asks an executor to perform one operation of
//! an effect signature under a capability, answered with a receipt signed by the executor's own
//! key. Signing and verifying receipts need the `ed25519` feature.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::message::{Call, Envelope, Extension, Outcome, Payload};
use crate::signed::{self, PublicKey, SIGNATURE_LEN};
use crate::wire;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "execution/v1";
pub const PERFORM: &str = "execution/v1:perform";
pub const RECEIPT: &str = "execution/v1:receipt";

/// The capability does not authorize the operation.
pub const DENIED: &str = "execution/v1:denied";
/// The executor does not implement the operation, or its effect signature.
pub const UNSUPPORTED: &str = "execution/v1:unsupported";
/// The idempotency key is that of an earlier perform with different fields.
pub const CONFLICT: &str = "execution/v1:conflict";

/// The domain-separation prefix of a receipt's signed bytes.
pub const RECEIPT_PREFIX: &[u8; 28] = b"cronch/execution/v1/receipt\0";

pub const IDEMPOTENCY_KEY_MIN: usize = 16;
pub const IDEMPOTENCY_KEY_MAX: usize = 64;

/// A call to perform one operation. Its envelope must be signed, with `signed/v1` critical.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Perform {
    effect_signature: Hash,
    operation: String,
    args: Vec<u8>,
    capability: Vec<u8>,
    idempotency_key: Vec<u8>,
}

impl Perform {
    /// A perform, or `None` if `operation` is empty or `idempotency_key` is not 16 to 64 bytes.
    pub fn new(
        effect_signature: Hash,
        operation: String,
        args: Vec<u8>,
        capability: Vec<u8>,
        idempotency_key: Vec<u8>,
    ) -> Option<Perform> {
        let key_ok = (IDEMPOTENCY_KEY_MIN..=IDEMPOTENCY_KEY_MAX).contains(&idempotency_key.len());
        (!operation.is_empty() && key_ok).then_some(Perform {
            effect_signature,
            operation,
            args,
            capability,
            idempotency_key,
        })
    }

    /// The content hash of the effect signature that declares the operation.
    pub fn effect_signature(&self) -> &Hash {
        &self.effect_signature
    }
    pub fn operation(&self) -> &str {
        &self.operation
    }
    pub fn args(&self) -> &[u8] {
        &self.args
    }
    pub fn capability(&self) -> &[u8] {
        &self.capability
    }
    pub fn idempotency_key(&self) -> &[u8] {
        &self.idempotency_key
    }

    pub fn to_call(&self) -> Call {
        Call::Extension(Extension::known(
            PERFORM,
            vec![
                ("effect_signature", wire::hash(&self.effect_signature)),
                ("operation", wire::text(&self.operation)),
                ("args", wire::bytes(&self.args)),
                ("capability", wire::bytes(&self.capability)),
                ("idempotency_key", wire::bytes(&self.idempotency_key)),
            ],
        ))
    }

    /// The perform `call` is, if it is one. An error means the receiver discards the message.
    pub fn of(call: &Call) -> Result<Option<Perform>, Error> {
        let Call::Extension(e) = call else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        if e.kind() != PERFORM {
            return Err(Error::Invalid("an execution/v1 call that isn't a perform"));
        }
        let mut f = e.reader();
        let perform = Perform::new(
            wire::to_hash(&f.required("effect_signature")?)?,
            wire::to_text(f.required("operation")?)?,
            wire::to_bytes(f.required("args")?)?,
            wire::to_bytes(f.required("capability")?)?,
            wire::to_bytes(f.required("idempotency_key")?)?,
        )
        .ok_or(Error::Invalid(
            "an empty operation, or an idempotency key not 16 to 64 bytes",
        ))?;
        f.finish()?;
        Ok(Some(perform))
    }
}

/// An executor's signed statement that it performed the operation of a perform.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Receipt {
    request: Hash,
    response: Vec<u8>,
    executor: PublicKey,
    performed_at_ms: u64,
    attestation: Option<Vec<u8>>,
    signature: [u8; SIGNATURE_LEN],
}

impl Receipt {
    /// A receipt with these fields, or `None` if `attestation` is empty. The signature is not
    /// checked; see `verify_receipt`.
    pub fn new(
        request: Hash,
        response: Vec<u8>,
        executor: PublicKey,
        performed_at_ms: u64,
        attestation: Option<Vec<u8>>,
        signature: [u8; SIGNATURE_LEN],
    ) -> Option<Receipt> {
        if attestation.as_ref().is_some_and(Vec::is_empty) {
            return None;
        }
        Some(Receipt {
            request,
            response,
            executor,
            performed_at_ms,
            attestation,
            signature,
        })
    }

    /// The request hash of the perform that caused the operation.
    pub fn request(&self) -> &Hash {
        &self.request
    }
    /// The operation's response, in its effect signature's encoding.
    pub fn response(&self) -> &[u8] {
        &self.response
    }
    pub fn executor(&self) -> &PublicKey {
        &self.executor
    }
    /// Unix milliseconds, by the executor's clock. Nothing in the protocol depends on it.
    pub fn performed_at_ms(&self) -> u64 {
        self.performed_at_ms
    }
    pub fn attestation(&self) -> Option<&[u8]> {
        self.attestation.as_deref()
    }
    pub fn signature(&self) -> &[u8; SIGNATURE_LEN] {
        &self.signature
    }

    fn unsigned_fields(&self) -> Vec<(&'static str, Value)> {
        let mut fields = vec![
            ("request", wire::hash(&self.request)),
            ("response", wire::bytes(&self.response)),
            ("executor", wire::bytes(&self.executor.0)),
            ("performed_at_ms", Value::Uint(self.performed_at_ms)),
        ];
        if let Some(a) = &self.attestation {
            fields.push(("attestation", wire::bytes(a)));
        }
        fields
    }

    /// The bytes the executor signs: the prefix, then the receipt without its signature.
    pub fn signed_bytes(&self) -> Vec<u8> {
        let mut fields = self.unsigned_fields();
        fields.push(("type", wire::text(RECEIPT)));
        let mut out = RECEIPT_PREFIX.to_vec();
        out.extend_from_slice(&cbor::encode(&wire::map(fields)));
        out
    }

    pub fn to_outcome(&self) -> Outcome {
        let mut fields = self.unsigned_fields();
        fields.push(("signature", wire::bytes(&self.signature)));
        Outcome::Extension(Extension::known(RECEIPT, fields))
    }

    /// The receipt `outcome` is, if it is one, without verifying its signature. An error means
    /// the receiver discards the message.
    pub fn of(outcome: &Outcome) -> Result<Option<Receipt>, Error> {
        let Outcome::Extension(e) = outcome else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        if e.kind() != RECEIPT {
            return Err(Error::Invalid(
                "an execution/v1 result that isn't a receipt",
            ));
        }
        let mut f = e.reader();
        let request = wire::to_hash(&f.required("request")?)?;
        let response = wire::to_bytes(f.required("response")?)?;
        let executor = wire::to_bytes(f.required("executor")?)?
            .try_into()
            .map(PublicKey)
            .map_err(|_| Error::Invalid("a public key not 32 bytes long"))?;
        let performed_at_ms = match f.required("performed_at_ms")? {
            Value::Uint(n) => n,
            _ => return Err(Error::Invalid("`performed_at_ms` isn't an integer")),
        };
        let attestation = f.optional("attestation").map(wire::to_bytes).transpose()?;
        let signature = wire::to_bytes(f.required("signature")?)?
            .try_into()
            .map_err(|_| Error::Invalid("a signature not 64 bytes long"))?;
        f.finish()?;
        Receipt::new(
            request,
            response,
            executor,
            performed_at_ms,
            attestation,
            signature,
        )
        .map(Some)
        .ok_or(Error::Invalid("an empty attestation"))
    }
}

/// Checks every part of `envelope` that this extension defines. On an error, a receiver that
/// implements it discards the message.
pub fn check(envelope: &Envelope) -> Result<(), Error> {
    match &envelope.payload {
        Payload::Call(call) => {
            if Perform::of(call)?.is_some() && !signed::is_critical(envelope) {
                return Err(Error::Invalid("a perform without signed/v1 in `critical`"));
            }
            Ok(())
        }
        Payload::Response(r) => Receipt::of(&r.result).map(|_| ()),
        Payload::Object(_) => Ok(()),
    }
}

#[cfg(feature = "ed25519")]
pub use crypto::{accept, sign_receipt, verify_receipt, Discard};

#[cfg(feature = "ed25519")]
mod crypto {
    use super::{Perform, Receipt};
    use crate::error::Error;
    use crate::hash::Hash;
    use crate::message::{self, Envelope, Mismatch, Outcome, Payload, Response};
    use crate::signed::{self, PublicKey};
    use alloc::vec::Vec;

    /// The receipt, signed with `secret_key`, for the perform with request hash `request`, or
    /// `None` if `attestation` is empty.
    pub fn sign_receipt(
        secret_key: &[u8; 32],
        request: Hash,
        response: Vec<u8>,
        performed_at_ms: u64,
        attestation: Option<Vec<u8>>,
    ) -> Option<Receipt> {
        let executor: PublicKey = signed::public_key(secret_key);
        let mut receipt = Receipt::new(
            request,
            response,
            executor,
            performed_at_ms,
            attestation,
            [0; 64],
        )?;
        receipt.signature = signed::sign_bytes(secret_key, &receipt.signed_bytes());
        Some(receipt)
    }

    /// Whether the receipt's signature verifies under its `executor`.
    pub fn verify_receipt(receipt: &Receipt) -> bool {
        signed::verify_bytes(
            &receipt.executor,
            &receipt.signed_bytes(),
            &receipt.signature,
        )
    }

    /// Why a requester discards a response to a perform.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Discard {
        /// The response is one the core requires the requester to discard.
        Mismatch(Mismatch),
        /// The response's result is not one that this extension defines.
        Invalid(Error),
        /// The receipt names a perform other than this one or an earlier one with its key.
        OtherRequest,
        /// The receipt's signature does not verify.
        BadSignature,
    }

    /// The receipt that `response` carries, if it answers the perform `request` with one, or
    /// `None` if it answers with a failure. `earlier` holds the request hashes of earlier
    /// performs sent with the same idempotency key, whose receipt an executor may return.
    pub fn accept(
        request: &Envelope,
        response: &Response,
        earlier: &[Hash],
    ) -> Result<Option<Receipt>, Discard> {
        let Payload::Call(call) = &request.payload else {
            return Err(Discard::Mismatch(Mismatch::NotACall));
        };
        if Perform::of(call).map_err(Discard::Invalid)?.is_none() {
            return Err(Discard::Mismatch(Mismatch::NotACall));
        }
        let outcome = message::accept(request, response).map_err(Discard::Mismatch)?;
        if let Outcome::Failure(_) = outcome {
            return Ok(None);
        }
        let receipt = Receipt::of(outcome)
            .map_err(Discard::Invalid)?
            .ok_or(Discard::Mismatch(Mismatch::WrongKind))?;
        if receipt.request != request.request_hash() && !earlier.contains(&receipt.request) {
            return Err(Discard::OtherRequest);
        }
        if !verify_receipt(&receipt) {
            return Err(Discard::BadSignature);
        }
        Ok(Some(receipt))
    }
}
