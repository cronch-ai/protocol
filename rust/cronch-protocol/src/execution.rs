use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::message::{Call, Envelope, Extension, Outcome, Payload};
use crate::signed::{self, Key, Signatures};
use crate::wire::{self, Fields};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "execution/v1";
pub const PERFORM: &str = "execution/v1:perform";
pub const RECEIPT: &str = "execution/v1:receipt";

pub const DENIED: &str = "execution/v1:denied";
pub const UNSUPPORTED: &str = "execution/v1:unsupported";
pub const CONFLICT: &str = "execution/v1:conflict";

pub const RECEIPT_PREFIX: &[u8; 28] = b"cronch/execution/v1/receipt\0";

pub const IDEMPOTENCY_KEY_MIN: usize = 16;
pub const IDEMPOTENCY_KEY_MAX: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Perform {
    effect_signature: Hash,
    operation: String,
    args: Vec<u8>,
    capability: Vec<u8>,
    idempotency_key: Vec<u8>,
}

impl Perform {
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

    #[cfg(feature = "crypto")]
    fn to_call(&self) -> Call {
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

/// An executor's signed statement that it performed the operation requested by a `perform` call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Receipt {
    request: Hash,
    response: Vec<u8>,
    executor: Key,
    performed_at_ms: u64,
    attestation: Option<Vec<u8>>,
    subcontracts: Vec<Receipt>,
    signature: Signatures,
}

impl Receipt {
    pub fn new(
        request: Hash,
        response: Vec<u8>,
        executor: Key,
        performed_at_ms: u64,
        attestation: Option<Vec<u8>>,
        subcontracts: Vec<Receipt>,
        signature: Signatures,
    ) -> Option<Receipt> {
        if attestation.as_ref().is_some_and(Vec::is_empty) || !executor.same_algorithms(&signature)
        {
            return None;
        }
        Some(Receipt {
            request,
            response,
            executor,
            performed_at_ms,
            attestation,
            subcontracts,
            signature,
        })
    }

    pub fn request(&self) -> &Hash {
        &self.request
    }
    pub fn response(&self) -> &[u8] {
        &self.response
    }
    pub fn executor(&self) -> &Key {
        &self.executor
    }
    pub fn performed_at_ms(&self) -> u64 {
        self.performed_at_ms
    }
    pub fn attestation(&self) -> Option<&[u8]> {
        self.attestation.as_deref()
    }
    /// The receipts of the operations subcontracted in performing this one; empty if none.
    pub fn subcontracts(&self) -> &[Receipt] {
        &self.subcontracts
    }
    pub fn signature(&self) -> &Signatures {
        &self.signature
    }

    fn unsigned_fields(&self) -> Vec<(&'static str, Value)> {
        let mut fields = vec![
            ("request", wire::hash(&self.request)),
            ("response", wire::bytes(&self.response)),
            ("executor", self.executor.as_value()),
            ("performed_at_ms", Value::Uint(self.performed_at_ms)),
        ];
        if let Some(a) = &self.attestation {
            fields.push(("attestation", wire::bytes(a)));
        }
        if !self.subcontracts.is_empty() {
            let receipts = self.subcontracts.iter().map(Receipt::to_value).collect();
            fields.push(("subcontracts", Value::Array(receipts)));
        }
        fields
    }

    fn all_fields(&self) -> Vec<(&'static str, Value)> {
        let mut fields = self.unsigned_fields();
        fields.push(("signature", self.signature.as_value()));
        fields
    }

    /// The receipt as a map with its `type`, as it appears in `subcontracts`.
    pub(crate) fn to_value(&self) -> Value {
        let mut fields = self.all_fields();
        fields.push(("type", wire::text(RECEIPT)));
        wire::map(fields)
    }

    pub fn signed_bytes(&self) -> Vec<u8> {
        let mut fields = self.unsigned_fields();
        fields.push(("type", wire::text(RECEIPT)));
        let mut out = RECEIPT_PREFIX.to_vec();
        out.extend_from_slice(&cbor::encode(&wire::map(fields)));
        out
    }

    pub fn to_outcome(&self) -> Outcome {
        Outcome::Extension(Extension::known(RECEIPT, self.all_fields()))
    }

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
        Receipt::read(e.reader()).map(Some)
    }

    pub(crate) fn from_value(value: Value) -> Result<Receipt, Error> {
        Receipt::read(Fields::of(value, RECEIPT)?)
    }

    fn read(mut f: Fields) -> Result<Receipt, Error> {
        let request = wire::to_hash(&f.required("request")?)?;
        let response = wire::to_bytes(f.required("response")?)?;
        let executor = Key::from_value(f.required("executor")?)?;
        let performed_at_ms = match f.required("performed_at_ms")? {
            Value::Uint(n) => n,
            _ => return Err(Error::Invalid("`performed_at_ms` isn't an integer")),
        };
        let attestation = f.optional("attestation").map(wire::to_bytes).transpose()?;
        let subcontracts = match f.optional("subcontracts") {
            None => Vec::new(),
            Some(v) => {
                let receipts = wire::to_array(v)?;
                if receipts.is_empty() {
                    return Err(Error::Invalid("empty subcontracts"));
                }
                receipts
                    .into_iter()
                    .map(Receipt::from_value)
                    .collect::<Result<Vec<_>, _>>()?
            }
        };
        let signature = Signatures::from_value(f.required("signature")?)?;
        f.finish()?;
        Receipt::new(
            request,
            response,
            executor,
            performed_at_ms,
            attestation,
            subcontracts,
            signature,
        )
        .ok_or(Error::Invalid(
            "an empty attestation, or signatures for other algorithms than the key's",
        ))
    }
}

pub fn check(envelope: &Envelope) -> Result<(), Error> {
    match &envelope.payload {
        Payload::Call(call) => {
            if Perform::of(call)?.is_some() && !signed::is_required(envelope) {
                return Err(Error::Invalid("a perform that does not require signed/v1"));
            }
            Ok(())
        }
        Payload::Response(r) => Receipt::of(&r.result).map(|_| ()),
        Payload::Object(_) => Ok(()),
    }
}

#[cfg(feature = "crypto")]
pub use crypto::{accept, sign_receipt, verify_receipt, Discard};

#[cfg(feature = "crypto")]
mod crypto {
    use super::{Perform, Receipt};
    use crate::error::Error;
    use crate::hash::Hash;
    use crate::message::{self, Envelope, Mismatch, Outcome, Payload, Response};
    use crate::signed::{self, Key, SecretKey, Signatures};
    use alloc::vec::Vec;

    pub fn sign_receipt(
        secret_key: &SecretKey,
        request: Hash,
        response: Vec<u8>,
        performed_at_ms: u64,
        attestation: Option<Vec<u8>>,
        subcontracts: Vec<Receipt>,
    ) -> Option<Receipt> {
        let executor = signed::public_key(secret_key);
        let mut receipt = Receipt::new(
            request,
            response,
            executor,
            performed_at_ms,
            attestation,
            subcontracts,
            Signatures::placeholder(&executor),
        )?;
        receipt.signature = signed::sign_bytes(secret_key, &receipt.signed_bytes())?;
        Some(receipt)
    }

    impl Perform {
        pub fn envelope(
            &self,
            nonce: Vec<u8>,
            requester_key: &SecretKey,
            executor: Key,
        ) -> Option<Envelope> {
            let mut envelope = Envelope::new(nonce, Payload::Call(self.to_call()));
            signed::sign(&mut envelope, requester_key, Some(executor), true)?;
            Some(envelope)
        }
    }

    /// Whether the receipt's signature, and that of each receipt in its `subcontracts`, verifies.
    pub fn verify_receipt(receipt: &Receipt) -> bool {
        signed::verify_bytes(
            &receipt.executor,
            &receipt.signed_bytes(),
            &receipt.signature,
        ) && receipt.subcontracts.iter().all(verify_receipt)
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Discard {
        Mismatch(Mismatch),
        Invalid(Error),
        OtherRequest,
        BadSignature,
    }

    pub fn accept(
        request: &Envelope,
        response: &Response,
        earlier_with_same_key: &[Hash],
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
        if receipt.request != request.request_hash()
            && !earlier_with_same_key.contains(&receipt.request)
        {
            return Err(Discard::OtherRequest);
        }
        if !verify_receipt(&receipt) {
            return Err(Discard::BadSignature);
        }
        Ok(Some(receipt))
    }
}
