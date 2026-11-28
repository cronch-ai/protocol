//! The `jobs/v1` extension: a `solve` answered at once with a job, whose head (the responder's
//! current best construction) and state the requester polls, and which it may cancel.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::message::{self, Call, Envelope, Extension, Failure, Mismatch, Outcome, Payload};
use crate::message::{Reason, Response};
use crate::object::decode_value;
use crate::wire;
use alloc::string::ToString;
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "jobs/v1";
pub const JOB: &str = "jobs/v1:job";
pub const POLL: &str = "jobs/v1:poll";
pub const CANCEL: &str = "jobs/v1:cancel";
pub const STATUS: &str = "jobs/v1:status";

/// The failure reason for a call about a job the responder does not have.
pub const UNKNOWN_JOB: &str = "jobs/v1:unknown_job";

/// The shortest and longest job identifier.
pub const ID_MIN: usize = 16;
pub const ID_MAX: usize = 64;

/// A job identifier: 16 to 64 bytes, chosen by the responder, and the authority to poll and
/// cancel the job.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct JobId(Vec<u8>);

impl JobId {
    pub fn new(bytes: Vec<u8>) -> Option<JobId> {
        (ID_MIN..=ID_MAX)
            .contains(&bytes.len())
            .then_some(JobId(bytes))
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    fn of(value: Value) -> Result<JobId, Error> {
        JobId::new(wire::to_bytes(value)?).ok_or(Error::Invalid("a job id not 16 to 64 bytes long"))
    }
}

/// Marks the `solve` in `envelope` as one the requester will accept a job for.
pub fn offer(envelope: &mut Envelope) {
    envelope
        .ext
        .insert(NAMESPACE.to_string(), cbor::encode(&Value::Map(vec![])));
}

/// Whether `envelope` is a `solve` that will accept a job. An error means the receiver discards
/// the message.
pub fn offered(envelope: &Envelope) -> Result<bool, Error> {
    let Some(data) = envelope.ext.get(NAMESPACE) else {
        return Ok(false);
    };
    match decode_value(data)? {
        Value::Map(entries) if entries.is_empty() => {}
        _ => return Err(Error::Invalid("jobs/v1 data that isn't an empty map")),
    }
    Ok(matches!(envelope.payload, Payload::Call(Call::Solve(_))))
}

/// A call about a job.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JobCall {
    Poll(JobId),
    /// Cease work, then report as `Poll` does.
    Cancel(JobId),
}

impl JobCall {
    pub fn job(&self) -> &JobId {
        match self {
            JobCall::Poll(id) | JobCall::Cancel(id) => id,
        }
    }

    pub fn to_call(&self) -> Call {
        let kind = match self {
            JobCall::Poll(_) => POLL,
            JobCall::Cancel(_) => CANCEL,
        };
        Call::Extension(Extension::known(
            kind,
            vec![("job", wire::bytes(self.job().as_bytes()))],
        ))
    }

    /// The call about a job `call` is, if it is one. An error means the receiver discards it.
    pub fn of(call: &Call) -> Result<Option<JobCall>, Error> {
        let Call::Extension(e) = call else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        let make = match e.kind() {
            POLL => JobCall::Poll,
            CANCEL => JobCall::Cancel,
            _ => {
                return Err(Error::Invalid(
                    "a jobs/v1 call that isn't a poll or a cancel",
                ))
            }
        };
        let mut f = e.reader();
        let id = JobId::of(f.required("job")?)?;
        f.finish()?;
        Ok(Some(make(id)))
    }
}

/// A job's state and head, the result of a poll or a cancel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Status {
    /// Work continues; the head, if the responder has a construction to offer.
    Running(Option<Hash>),
    /// Work has ceased, with this head as the job's result.
    Finished(Hash),
    /// Work has ceased without a construction to offer.
    Failed(Failure),
}

/// A result of this extension.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JobResult {
    /// The answer to a `solve`: the responder works on it as this job.
    Job(JobId),
    Status(Status),
}

impl JobResult {
    pub fn to_outcome(&self) -> Outcome {
        Outcome::Extension(match self {
            JobResult::Job(id) => Extension::known(JOB, vec![("id", wire::bytes(id.as_bytes()))]),
            JobResult::Status(status) => {
                let (state, rest) = match status {
                    Status::Running(None) => ("running", None),
                    Status::Running(Some(h)) => ("running", Some(("head", wire::hash(h)))),
                    Status::Finished(h) => ("done", Some(("head", wire::hash(h)))),
                    Status::Failed(f) => (
                        "done",
                        Some(("failure", Outcome::Failure(f.clone()).to_value())),
                    ),
                };
                let mut fields = vec![("state", wire::text(state))];
                fields.extend(rest);
                Extension::known(STATUS, fields)
            }
        })
    }

    /// The result of this extension `outcome` is, if it is one. An error means the receiver
    /// discards the message.
    pub fn of(outcome: &Outcome) -> Result<Option<JobResult>, Error> {
        let Outcome::Extension(e) = outcome else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        let mut f = e.reader();
        let result = match e.kind() {
            JOB => JobResult::Job(JobId::of(f.required("id")?)?),
            STATUS => {
                let state = wire::to_text(f.required("state")?)?;
                let head = f.optional("head").as_ref().map(wire::to_hash).transpose()?;
                let failure = match f.optional("failure").map(Outcome::from_value).transpose()? {
                    None => None,
                    Some(Outcome::Failure(failure)) => Some(failure),
                    Some(_) => return Err(Error::Invalid("a `failure` that isn't a failure")),
                };
                JobResult::Status(match (state.as_str(), head, failure) {
                    ("running", head, None) => Status::Running(head),
                    ("done", Some(head), None) => Status::Finished(head),
                    ("done", None, Some(failure)) => Status::Failed(failure),
                    _ => return Err(Error::Invalid("not a job's state")),
                })
            }
            _ => {
                return Err(Error::Invalid(
                    "a jobs/v1 result that isn't a job or a status",
                ))
            }
        };
        f.finish()?;
        Ok(Some(result))
    }
}

/// The failure for a call about a job the responder does not have.
pub fn unknown_job() -> Failure {
    Failure {
        reason: Reason::Extension(UNKNOWN_JOB.to_string()),
        detail: None,
    }
}

/// Checks every part of `envelope` that this extension defines. On an error, a receiver that
/// implements it discards the message.
pub fn check(envelope: &Envelope) -> Result<(), Error> {
    offered(envelope)?;
    match &envelope.payload {
        Payload::Call(call) => JobCall::of(call).map(|_| ()),
        Payload::Response(r) => {
            if let Outcome::Failure(f) = &r.result {
                if f.reason.as_str() == UNKNOWN_JOB && f.detail.is_some() {
                    return Err(Error::Invalid(
                        "a jobs/v1:unknown_job failure with a detail",
                    ));
                }
            }
            JobResult::of(&r.result).map(|_| ())
        }
        Payload::Object(_) => Ok(()),
    }
}

/// Why a requester discards a response.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    /// The response is one the core requires the requester to discard.
    Mismatch(Mismatch),
    /// The response's result is not one that this extension defines.
    Invalid(Error),
}

/// The result of `response`, if it is one that `request` allows: for a `solve` that offered a
/// job, a job or any result the core allows; for a poll or a cancel, a status or a failure.
pub fn accept<'a>(request: &Envelope, response: &'a Response) -> Result<&'a Outcome, Discard> {
    let outcome = message::accept(request, response).map_err(Discard::Mismatch)?;
    let result = JobResult::of(outcome).map_err(Discard::Invalid)?;
    let Payload::Call(call) = &request.payload else {
        return Err(Discard::Mismatch(Mismatch::NotACall));
    };
    let is_job_call = JobCall::of(call).map_err(Discard::Invalid)?.is_some();
    let allowed = match (&result, is_job_call) {
        (None, _) => true,
        (Some(JobResult::Job(_)), false) => offered(request).map_err(Discard::Invalid)?,
        (Some(JobResult::Status(_)), true) => true,
        _ => false,
    };
    if !allowed {
        return Err(Discard::Mismatch(Mismatch::WrongKind));
    }
    Ok(outcome)
}
