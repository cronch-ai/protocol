use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::message::{self, Call, Envelope, Extension, Failure, Mismatch, Outcome, Payload};
use crate::message::{Reason, Response, Solve};
use crate::object::{decode_value, Goal};
use crate::wire;
use alloc::string::ToString;
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "jobs/v1";
pub const JOB: &str = "jobs/v1:job";
pub const POLL: &str = "jobs/v1:poll";
pub const CANCEL: &str = "jobs/v1:cancel";
pub const STATUS: &str = "jobs/v1:status";
pub const UNKNOWN_JOB: &str = "jobs/v1:unknown_job";

pub const ID_MIN: usize = 16;
pub const ID_MAX: usize = 64;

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

pub fn solve_accepting_job(nonce: Vec<u8>, goal: Goal) -> Envelope {
    let mut envelope = Envelope::new(nonce, Payload::Call(Call::Solve(Solve::new(goal))));
    envelope.insert_extension(
        NAMESPACE.to_string(),
        cbor::encode(&Value::Map(vec![])),
        false,
    );
    envelope
}

pub fn offered(envelope: &Envelope) -> Result<bool, Error> {
    let Some(data) = envelope.data(NAMESPACE) else {
        return Ok(false);
    };
    match decode_value(data)? {
        Value::Map(entries) if entries.is_empty() => {}
        _ => return Err(Error::Invalid("jobs/v1 data that isn't an empty map")),
    }
    Ok(matches!(envelope.payload, Payload::Call(Call::Solve(_))))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JobCall {
    Poll(JobId),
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Status {
    Running(Option<Hash>),
    Finished(Hash),
    Failed(Failure),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JobResult {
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

pub fn unknown_job() -> Failure {
    Failure {
        reason: Reason::Extension(UNKNOWN_JOB.to_string()),
        detail: None,
    }
}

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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    Mismatch(Mismatch),
    Invalid(Error),
}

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
