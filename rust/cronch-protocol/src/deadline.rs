//! The `deadline/v1` extension (spec/deadline-v1.md): the time within which a requester needs a
//! response to a call, as a timeout in milliseconds that each node measures with its own clock.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::message::{Envelope, Failure, Reason};
use crate::object::decode_value;
use crate::wire::{self, Fields};
use alloc::string::ToString;
use alloc::vec;
use alloc::vec::Vec;
use core::num::NonZeroU64;

/// The extension's namespace, its key in an envelope's `ext`.
pub const NAMESPACE: &str = "deadline/v1";

/// The failure reason for a deadline that elapsed before the responder had a construction.
pub const EXPIRED: &str = "deadline/v1:expired";

/// A call's deadline, measured by each node from sending or receiving the call.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Deadline {
    /// Milliseconds. Never zero.
    pub timeout_ms: NonZeroU64,
}

impl Deadline {
    /// A deadline of `timeout_ms` milliseconds, unless that is zero.
    pub fn from_millis(timeout_ms: u64) -> Option<Deadline> {
        NonZeroU64::new(timeout_ms).map(|timeout_ms| Deadline { timeout_ms })
    }

    /// The extension data: the bytes under `deadline/v1` in `ext`.
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&wire::map(vec![(
            "timeout_ms",
            Value::Uint(self.timeout_ms.get()),
        )]))
    }

    /// Reads extension data, refusing anything spec/deadline-v1.md does not allow.
    pub fn decode(bytes: &[u8]) -> Result<Deadline, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("deadline/v1 data isn't a map")),
        };
        let timeout = match f.required("timeout_ms")? {
            Value::Uint(n) => n,
            _ => return Err(Error::Invalid("`timeout_ms` isn't an integer")),
        };
        f.finish()?;
        Deadline::from_millis(timeout).ok_or(Error::Invalid("a zero `timeout_ms`"))
    }

    /// The deadline `envelope` carries, if any. On an error, the receiver discards the message.
    pub fn of(envelope: &Envelope) -> Result<Option<Deadline>, Error> {
        envelope
            .ext
            .get(NAMESPACE)
            .map(|data| Deadline::decode(data))
            .transpose()
    }

    /// Puts this deadline in `envelope`, binding if `critical` and advisory otherwise.
    pub fn attach(&self, envelope: &mut Envelope, critical: bool) {
        envelope.ext.insert(NAMESPACE.to_string(), self.encode());
        if critical {
            envelope.critical.insert(NAMESPACE.to_string());
        } else {
            envelope.critical.remove(NAMESPACE);
        }
    }

    /// Whether `envelope` marks its deadline binding.
    pub fn is_critical(envelope: &Envelope) -> bool {
        envelope.critical.contains(NAMESPACE)
    }
}

/// The failure a responder sends when its deadline elapsed before it had a construction.
pub fn expired() -> Failure {
    Failure {
        reason: Reason::Extension(EXPIRED.to_string()),
        detail: None,
    }
}
