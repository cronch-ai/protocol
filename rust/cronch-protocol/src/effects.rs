//! The `effects/v1` extension: the run call, the runner's signed outcome, and the transcript
//! whose head the outcome carries.

use crate::budget;
use crate::cbor::{self, Value};
use crate::error::Error;
use crate::execution::Receipt;
use crate::hash::Hash;
use crate::message::{self, Call, Envelope, Extension, Failure, Payload};
use crate::signed::{self, Key, Signatures};
use crate::trusted::sha256;
use crate::wire::{self, Fields};
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

pub const NAMESPACE: &str = "effects/v1";
pub const RUN: &str = "effects/v1:run";
pub const OUTCOME: &str = "effects/v1:outcome";

pub const STARTED: &str = "effects/v1:started";
pub const REQUESTED: &str = "effects/v1:requested";
pub const ANSWERED: &str = "effects/v1:answered";
pub const HALTED: &str = "effects/v1:halted";
pub const STOPPED: &str = "effects/v1:stopped";

pub const REJECTED: &str = "effects/v1:rejected";
pub const DENIED: &str = "effects/v1:denied";
pub const REVOKED: &str = "effects/v1:revoked";
pub const ILL_FORMED: &str = "effects/v1:ill_formed";

pub const OUTCOME_PREFIX: &[u8; 26] = b"cronch/effects/v1/outcome\0";

/// `[a-z][a-z0-9_]*`, the rule `operation-name`.
pub fn is_operation_name(s: &str) -> bool {
    let mut chars = s.bytes();
    chars.next().is_some_and(|c| c.is_ascii_lowercase())
        && chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
}

fn to_operation(value: Value) -> Result<String, Error> {
    let s = wire::to_text(value)?;
    if !is_operation_name(&s) {
        return Err(Error::Invalid("not an operation name"));
    }
    Ok(s)
}

fn to_uint(value: Value, what: &'static str) -> Result<u64, Error> {
    match value {
        Value::Uint(n) => Ok(n),
        _ => Err(Error::Invalid(what)),
    }
}

fn strictly_ascending<T>(items: &[T], order: impl Fn(&T, &T) -> Ordering) -> bool {
    items
        .windows(2)
        .all(|w| matches!(w, [a, b] if order(a, b) == Ordering::Less))
}

/// What a grant lets a run request of one effect signature, and the executor that performs it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Permission {
    signature: Hash,
    operations: Vec<String>,
    executor: Key,
    capability: Option<Vec<u8>>,
}

impl Permission {
    pub fn new(
        signature: Hash,
        operations: Vec<String>,
        executor: Key,
        capability: Option<Vec<u8>>,
    ) -> Option<Permission> {
        let ordered = strictly_ascending(&operations, |a, b| {
            wire::key_order(a.as_bytes(), b.as_bytes())
        });
        let named = operations.iter().all(|o| is_operation_name(o));
        (!operations.is_empty() && ordered && named).then_some(Permission {
            signature,
            operations,
            executor,
            capability,
        })
    }

    pub fn signature(&self) -> &Hash {
        &self.signature
    }
    pub fn operations(&self) -> &[String] {
        &self.operations
    }
    pub fn executor(&self) -> &Key {
        &self.executor
    }
    pub fn capability(&self) -> Option<&[u8]> {
        self.capability.as_deref()
    }

    fn to_value(&self) -> Value {
        let operations = self.operations.iter().map(|o| wire::text(o)).collect();
        let mut fields = vec![
            ("signature", wire::hash(&self.signature)),
            ("operations", Value::Array(operations)),
            ("executor", self.executor.as_value()),
        ];
        if let Some(c) = &self.capability {
            fields.push(("capability", wire::bytes(c)));
        }
        wire::map(fields)
    }

    fn from_value(value: Value) -> Result<Permission, Error> {
        let Value::Map(entries) = value else {
            return Err(Error::Invalid("a permission that isn't a map"));
        };
        let mut f = Fields::untyped(entries);
        let signature = wire::to_hash(&f.required("signature")?)?;
        let operations = wire::to_array(f.required("operations")?)?
            .into_iter()
            .map(to_operation)
            .collect::<Result<Vec<_>, _>>()?;
        let executor = Key::from_value(f.required("executor")?)?;
        let capability = f.optional("capability").map(wire::to_bytes).transpose()?;
        f.finish()?;
        Permission::new(signature, operations, executor, capability).ok_or(Error::Invalid(
            "a permission's operations are empty or not in strictly ascending order",
        ))
    }
}

/// What a principal permits a run to request: permissions in strictly ascending order of
/// `signature`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Grant {
    permissions: Vec<Permission>,
}

impl Grant {
    pub fn new(permissions: Vec<Permission>) -> Option<Grant> {
        strictly_ascending(&permissions, |a, b| a.signature.cmp(&b.signature))
            .then_some(Grant { permissions })
    }

    pub fn permissions(&self) -> &[Permission] {
        &self.permissions
    }

    fn to_value(&self) -> Value {
        Value::Array(self.permissions.iter().map(Permission::to_value).collect())
    }

    fn from_value(value: Value) -> Result<Grant, Error> {
        let permissions = wire::to_array(value)?
            .into_iter()
            .map(Permission::from_value)
            .collect::<Result<Vec<_>, _>>()?;
        Grant::new(permissions).ok_or(Error::Invalid(
            "a grant's permissions are not in strictly ascending order of signature",
        ))
    }
}

/// A request that the receiver, as a runner, run a program on an input under a grant.
#[derive(Debug, PartialEq, Eq)]
pub struct Run {
    program: Hash,
    input: Value,
    grant: Grant,
}

impl Clone for Run {
    fn clone(&self) -> Run {
        Run {
            program: self.program,
            input: wire::clone_value(&self.input),
            grant: self.grant.clone(),
        }
    }
}

impl Run {
    pub fn new(program: Hash, input: Value, grant: Grant) -> Run {
        Run {
            program,
            input,
            grant,
        }
    }

    pub fn program(&self) -> &Hash {
        &self.program
    }
    pub fn input(&self) -> &Value {
        &self.input
    }
    pub fn grant(&self) -> &Grant {
        &self.grant
    }

    pub fn to_call(&self) -> Call {
        Call::Extension(Extension::known(
            RUN,
            vec![
                ("program", wire::hash(&self.program)),
                ("input", wire::clone_value(&self.input)),
                ("grant", self.grant.to_value()),
            ],
        ))
    }

    pub fn of(call: &Call) -> Result<Option<Run>, Error> {
        let Call::Extension(e) = call else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        if e.kind() != RUN {
            return Err(Error::Invalid("an effects/v1 call that isn't a run"));
        }
        let mut f = e.reader();
        let program = wire::to_hash(&f.required("program")?)?;
        let input = f.required("input")?;
        let grant = Grant::from_value(f.required("grant")?)?;
        f.finish()?;
        Ok(Some(Run::new(program, input, grant)))
    }
}

/// How a run ended: the machine halted with a result, or the runner stopped it.
#[derive(Debug, PartialEq, Eq)]
pub enum End {
    Result(Value),
    Stopped(Failure),
}

impl End {
    fn to_value(&self) -> Value {
        match self {
            End::Result(v) => wire::map(vec![("result", wire::clone_value(v))]),
            End::Stopped(f) => wire::map(vec![(
                "stopped",
                message::Outcome::Failure(f.clone()).to_value(),
            )]),
        }
    }

    fn from_value(value: Value) -> Result<End, Error> {
        let Value::Map(entries) = value else {
            return Err(Error::Invalid("an end that isn't a map"));
        };
        let mut f = Fields::untyped(entries);
        let end = match (f.optional("result"), f.optional("stopped")) {
            (Some(result), None) => End::Result(result),
            (None, Some(stopped)) => End::Stopped(to_failure(stopped)?),
            _ => return Err(Error::Invalid("an end that isn't one of result or stopped")),
        };
        f.finish()?;
        Ok(end)
    }
}

fn to_failure(value: Value) -> Result<Failure, Error> {
    match message::Outcome::from_value(value)? {
        message::Outcome::Failure(f) => Ok(f),
        _ => Err(Error::Invalid("not a failure")),
    }
}

/// The head of a transcript: its number of entries, and its Merkle tree hash.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TreeHead {
    pub size: u64,
    pub root: [u8; 32],
}

impl TreeHead {
    /// The head of the tree whose leaves are `leaves`, with the Merkle tree hash of
    /// <https://www.rfc-editor.org/rfc/rfc9162#section-2.1.1>.
    pub fn of<L: AsRef<[u8]>>(leaves: &[L]) -> TreeHead {
        TreeHead {
            size: leaves.len() as u64,
            root: merkle_tree_hash(leaves),
        }
    }

    /// The head of a transcript of these entries.
    pub fn of_transcript(entries: &[Entry]) -> TreeHead {
        let encodings: Vec<Vec<u8>> = entries.iter().map(Entry::encode).collect();
        TreeHead::of(&encodings)
    }

    fn to_value(self) -> Value {
        wire::map(vec![
            ("size", Value::Uint(self.size)),
            ("root", wire::bytes(&self.root)),
        ])
    }

    fn from_value(value: Value) -> Result<TreeHead, Error> {
        let Value::Map(entries) = value else {
            return Err(Error::Invalid("a tree head that isn't a map"));
        };
        let mut f = Fields::untyped(entries);
        let size = to_uint(f.required("size")?, "a tree head's size isn't an integer")?;
        let root = wire::to_bytes(f.required("root")?)?
            .try_into()
            .map_err(|_| Error::Invalid("a tree head's root isn't 32 bytes"))?;
        f.finish()?;
        Ok(TreeHead { size, root })
    }
}

fn merkle_tree_hash<L: AsRef<[u8]>>(leaves: &[L]) -> [u8; 32] {
    match leaves {
        [] => sha256(&[]),
        [leaf] => {
            let mut bytes = vec![0x00];
            bytes.extend_from_slice(leaf.as_ref());
            sha256(&bytes)
        }
        _ => {
            let (left, right) = leaves.split_at(largest_power_of_two_below(leaves.len()));
            let mut bytes = vec![0x01];
            bytes.extend_from_slice(&merkle_tree_hash(left));
            bytes.extend_from_slice(&merkle_tree_hash(right));
            sha256(&bytes)
        }
    }
}

fn largest_power_of_two_below(n: usize) -> usize {
    let mut k = 1;
    while k < n - k {
        k *= 2;
    }
    k
}

/// An entry of a run's transcript.
#[derive(Debug, PartialEq, Eq)]
pub enum Entry {
    Started {
        run: Hash,
        program: Hash,
        input: Value,
    },
    Requested {
        signature: Hash,
        operation: String,
        args: Value,
    },
    Answered {
        response: Value,
        receipt: Option<Box<Receipt>>,
    },
    Halted {
        result: Value,
    },
    Stopped {
        reason: Failure,
    },
}

impl Entry {
    fn to_value(&self) -> Value {
        let (kind, mut fields) = match self {
            Entry::Started {
                run,
                program,
                input,
            } => (
                STARTED,
                vec![
                    ("run", wire::hash(run)),
                    ("program", wire::hash(program)),
                    ("input", wire::clone_value(input)),
                ],
            ),
            Entry::Requested {
                signature,
                operation,
                args,
            } => (
                REQUESTED,
                vec![
                    ("signature", wire::hash(signature)),
                    ("operation", wire::text(operation)),
                    ("args", wire::clone_value(args)),
                ],
            ),
            Entry::Answered { response, receipt } => {
                let mut fields = vec![("response", wire::clone_value(response))];
                if let Some(r) = receipt {
                    fields.push(("receipt", r.to_value()));
                }
                (ANSWERED, fields)
            }
            Entry::Halted { result } => (HALTED, vec![("result", wire::clone_value(result))]),
            Entry::Stopped { reason } => (
                STOPPED,
                vec![(
                    "reason",
                    message::Outcome::Failure(reason.clone()).to_value(),
                )],
            ),
        };
        fields.push(("type", wire::text(kind)));
        wire::map(fields)
    }

    /// The entry's encoding, a leaf of the transcript's Merkle tree.
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> Result<Entry, Error> {
        let value = cbor::decode(bytes).ok_or(Error::Invalid("not canonical CBOR"))?;
        let (kind, mut f) = Fields::any(value)?;
        let entry = match kind.as_str() {
            STARTED => Entry::Started {
                run: wire::to_hash(&f.required("run")?)?,
                program: wire::to_hash(&f.required("program")?)?,
                input: f.required("input")?,
            },
            REQUESTED => Entry::Requested {
                signature: wire::to_hash(&f.required("signature")?)?,
                operation: to_operation(f.required("operation")?)?,
                args: f.required("args")?,
            },
            ANSWERED => Entry::Answered {
                response: f.required("response")?,
                receipt: f
                    .optional("receipt")
                    .map(|r| Receipt::from_value(r).map(Box::new))
                    .transpose()?,
            },
            HALTED => Entry::Halted {
                result: f.required("result")?,
            },
            STOPPED => Entry::Stopped {
                reason: to_failure(f.required("reason")?)?,
            },
            _ => return Err(Error::Invalid("not a transcript entry")),
        };
        f.finish()?;
        Ok(entry)
    }
}

/// A runner's signed statement of how a run ended, the head of its transcript, and its spend.
#[derive(Debug, PartialEq, Eq)]
pub struct Outcome {
    request: Hash,
    program: Hash,
    end: End,
    transcript: TreeHead,
    spent: BTreeMap<String, u64>,
    runner: Key,
    signature: Signatures,
}

impl Outcome {
    pub fn new(
        request: Hash,
        program: Hash,
        end: End,
        transcript: TreeHead,
        spent: BTreeMap<String, u64>,
        runner: Key,
        signature: Signatures,
    ) -> Option<Outcome> {
        let units = spent.keys().all(|u| budget::is_unit(u));
        (units && runner.same_algorithms(&signature)).then_some(Outcome {
            request,
            program,
            end,
            transcript,
            spent,
            runner,
            signature,
        })
    }

    pub fn request(&self) -> &Hash {
        &self.request
    }
    pub fn program(&self) -> &Hash {
        &self.program
    }
    pub fn end(&self) -> &End {
        &self.end
    }
    pub fn transcript(&self) -> &TreeHead {
        &self.transcript
    }
    pub fn spent(&self) -> &BTreeMap<String, u64> {
        &self.spent
    }
    pub fn runner(&self) -> &Key {
        &self.runner
    }
    pub fn signature(&self) -> &Signatures {
        &self.signature
    }

    fn unsigned_fields(&self) -> Vec<(&'static str, Value)> {
        let spent = self
            .spent
            .iter()
            .map(|(unit, amount)| (unit.as_bytes().to_vec(), Value::Uint(*amount)))
            .collect();
        vec![
            ("request", wire::hash(&self.request)),
            ("program", wire::hash(&self.program)),
            ("end", self.end.to_value()),
            ("transcript", self.transcript.to_value()),
            ("spent", wire::owned_map(spent)),
            ("runner", self.runner.as_value()),
        ]
    }

    pub fn signed_bytes(&self) -> Vec<u8> {
        let mut fields = self.unsigned_fields();
        fields.push(("type", wire::text(OUTCOME)));
        let mut out = OUTCOME_PREFIX.to_vec();
        out.extend_from_slice(&cbor::encode(&wire::map(fields)));
        out
    }

    pub fn to_outcome(&self) -> message::Outcome {
        let mut fields = self.unsigned_fields();
        fields.push(("signature", self.signature.as_value()));
        message::Outcome::Extension(Extension::known(OUTCOME, fields))
    }

    pub fn of(outcome: &message::Outcome) -> Result<Option<Outcome>, Error> {
        let message::Outcome::Extension(e) = outcome else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        if e.kind() != OUTCOME {
            return Err(Error::Invalid("an effects/v1 result that isn't an outcome"));
        }
        let mut f = e.reader();
        let request = wire::to_hash(&f.required("request")?)?;
        let program = wire::to_hash(&f.required("program")?)?;
        let end = End::from_value(f.required("end")?)?;
        let transcript = TreeHead::from_value(f.required("transcript")?)?;
        let spent = to_spent(f.required("spent")?)?;
        let runner = Key::from_value(f.required("runner")?)?;
        let signature = Signatures::from_value(f.required("signature")?)?;
        f.finish()?;
        Outcome::new(request, program, end, transcript, spent, runner, signature)
            .map(Some)
            .ok_or(Error::Invalid(
                "spent in something that isn't a unit, or signatures for other algorithms than the key's",
            ))
    }
}

fn to_spent(value: Value) -> Result<BTreeMap<String, u64>, Error> {
    let Value::Map(entries) = value else {
        return Err(Error::Invalid("spent that isn't a map"));
    };
    entries
        .into_iter()
        .map(|(unit, amount)| {
            let unit = wire::to_text(Value::Text(unit))?;
            Ok((unit, to_uint(amount, "an amount that isn't an integer")?))
        })
        .collect()
}

pub fn check(envelope: &Envelope) -> Result<(), Error> {
    match &envelope.payload {
        Payload::Call(call) => {
            if Run::of(call)?.is_some() && !signed::is_required(envelope) {
                return Err(Error::Invalid("a run that does not require signed/v1"));
            }
            Ok(())
        }
        Payload::Response(r) => Outcome::of(&r.result).map(|_| ()),
        Payload::Object(_) => Ok(()),
    }
}

#[cfg(feature = "crypto")]
pub use crypto::{accept, sign_outcome, verify_outcome, Discard};

#[cfg(feature = "crypto")]
mod crypto {
    use super::{End, Outcome, Run, TreeHead};
    use crate::error::Error;
    use crate::hash::Hash;
    use crate::message::{self, Envelope, Mismatch, Payload, Response};
    use crate::signed::{self, Key, SecretKey, Signatures};
    use alloc::collections::BTreeMap;
    use alloc::string::String;
    use alloc::vec::Vec;

    pub fn sign_outcome(
        secret_key: &SecretKey,
        request: Hash,
        program: Hash,
        end: End,
        transcript: TreeHead,
        spent: BTreeMap<String, u64>,
    ) -> Option<Outcome> {
        let runner = signed::public_key(secret_key);
        let mut outcome = Outcome::new(
            request,
            program,
            end,
            transcript,
            spent,
            runner,
            Signatures::placeholder(&runner),
        )?;
        outcome.signature = signed::sign_bytes(secret_key, &outcome.signed_bytes())?;
        Some(outcome)
    }

    impl Run {
        /// The run, signed by its principal for `runner`, with `signed/v1` required.
        pub fn envelope(
            &self,
            nonce: Vec<u8>,
            principal_key: &SecretKey,
            runner: Key,
        ) -> Option<Envelope> {
            let mut envelope = Envelope::new(nonce, Payload::Call(self.to_call()));
            signed::sign(&mut envelope, principal_key, Some(runner), true)?;
            Some(envelope)
        }
    }

    pub fn verify_outcome(outcome: &Outcome) -> bool {
        signed::verify_bytes(&outcome.runner, &outcome.signed_bytes(), &outcome.signature)
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Discard {
        Mismatch(Mismatch),
        Invalid(Error),
        OtherRequest,
        OtherProgram,
        BadSignature,
    }

    /// The outcome in a response to a run, if it is one a requester keeps; `None` for a failure.
    pub fn accept(request: &Envelope, response: &Response) -> Result<Option<Outcome>, Discard> {
        let Payload::Call(call) = &request.payload else {
            return Err(Discard::Mismatch(Mismatch::NotACall));
        };
        let run = Run::of(call)
            .map_err(Discard::Invalid)?
            .ok_or(Discard::Mismatch(Mismatch::NotACall))?;
        let result = message::accept(request, response).map_err(Discard::Mismatch)?;
        if let message::Outcome::Failure(_) = result {
            return Ok(None);
        }
        let outcome = Outcome::of(result)
            .map_err(Discard::Invalid)?
            .ok_or(Discard::Mismatch(Mismatch::WrongKind))?;
        if outcome.request != request.request_hash() {
            return Err(Discard::OtherRequest);
        }
        if outcome.program != run.program {
            return Err(Discard::OtherProgram);
        }
        if !verify_outcome(&outcome) {
            return Err(Discard::BadSignature);
        }
        Ok(Some(outcome))
    }
}
