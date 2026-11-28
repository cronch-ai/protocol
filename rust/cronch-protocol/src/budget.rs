//! The `budget/v1` extension: the most a requester is willing to have consumed in answering a
//! call, as a limit in each of one or more units.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::message::{Envelope, Failure, Outcome, Reason};
use crate::object::decode_value;
use crate::wire::{self, Fields};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "budget/v1";

/// The failure reason for work that ceased because continuing would exceed a limit.
pub const EXHAUSTED: &str = "budget/v1:exhausted";

/// The failure reason for a budget with units the responder does not count.
pub const UNKNOWN_UNITS: &str = "budget/v1:unknown_units";

/// Calls sent to answer the call, by the responder and in turn by those it calls.
pub const CALLS: &str = "calls";
/// Language-model tokens processed, as input or output.
pub const TOKENS: &str = "tokens";
/// The amount charged, in millionths of a US dollar.
pub const MICRO_USD: &str = "micro-usd";

/// Whether `s` names a unit: a bare name, or one qualified by an extension's namespace.
pub fn is_unit(s: &str) -> bool {
    wire::is_hyphenated_name(s.as_bytes()) || wire::is_extension_name(s.as_bytes())
}

/// A call's budget: at least one limit, each a count of its unit's quantum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Budget {
    limits: BTreeMap<String, u64>,
}

impl Budget {
    /// A budget of `limits`, or `None` if there are none or a unit is not a unit's name.
    pub fn new(limits: BTreeMap<String, u64>) -> Option<Budget> {
        if limits.is_empty() || !limits.keys().all(|u| is_unit(u)) {
            return None;
        }
        Some(Budget { limits })
    }

    pub fn limits(&self) -> &BTreeMap<String, u64> {
        &self.limits
    }

    pub fn limit(&self, unit: &str) -> Option<u64> {
        self.limits.get(unit).copied()
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&wire::map(vec![("limits", limits_value(&self.limits))]))
    }

    pub fn decode(bytes: &[u8]) -> Result<Budget, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("budget/v1 data isn't a map")),
        };
        let limits = to_limits(f.required("limits")?)?;
        f.finish()?;
        Budget::new(limits).ok_or(Error::Invalid("a budget without limits"))
    }

    /// The budget `envelope` carries, if any. On an error, the receiver discards the message.
    pub fn of(envelope: &Envelope) -> Result<Option<Budget>, Error> {
        envelope
            .ext
            .get(NAMESPACE)
            .map(|data| Budget::decode(data))
            .transpose()
    }

    /// Puts this budget in `envelope`, and lists `budget/v1` in `critical` if `critical`, so
    /// that a responder that does not implement it refuses the call. The budget is advisory
    /// either way.
    pub fn attach(&self, envelope: &mut Envelope, critical: bool) {
        envelope.ext.insert(NAMESPACE.to_string(), self.encode());
        if critical {
            envelope.critical.insert(NAMESPACE.to_string());
        } else {
            envelope.critical.remove(NAMESPACE);
        }
    }

    /// The units of this budget that are not in `counted`, the units a responder counts.
    pub fn unknown_units(&self, counted: &[&str]) -> BTreeSet<String> {
        self.limits
            .keys()
            .filter(|u| !counted.contains(&u.as_str()))
            .cloned()
            .collect()
    }
}

/// The detail of a `budget/v1:exhausted` failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Exhausted {
    /// The unit whose limit continuing would have exceeded.
    pub unit: String,
    /// The responder's account of what it consumed: a report, not a charge.
    pub spent: Option<BTreeMap<String, u64>>,
}

/// The detail of a failure with one of this extension's reasons.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Detail {
    Exhausted(Exhausted),
    /// The units the responder does not count.
    UnknownUnits(BTreeSet<String>),
}

impl Detail {
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&match self {
            Detail::Exhausted(e) => {
                let mut entries = vec![("unit", wire::text(&e.unit))];
                if let Some(spent) = &e.spent {
                    entries.push(("spent", limits_value(spent)));
                }
                wire::map(entries)
            }
            Detail::UnknownUnits(units) => {
                let mut units: Vec<&String> = units.iter().collect();
                units.sort_by(|a, b| wire::key_order(a.as_bytes(), b.as_bytes()));
                wire::map(vec![(
                    "units",
                    Value::Array(units.into_iter().map(|u| wire::text(u)).collect()),
                )])
            }
        })
    }

    /// The detail of a failure with `reason`, which must be one of this extension's.
    pub fn decode(reason: &str, bytes: &[u8]) -> Result<Detail, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("a budget/v1 detail that isn't a map")),
        };
        let detail = match reason {
            EXHAUSTED => Detail::Exhausted(Exhausted {
                unit: to_unit(f.required("unit")?)?,
                spent: f.optional("spent").map(to_limits).transpose()?,
            }),
            UNKNOWN_UNITS => {
                let mut units = BTreeSet::new();
                let mut last: Option<String> = None;
                for item in wire::to_array(f.required("units")?)? {
                    let unit = to_unit(item)?;
                    if last
                        .as_ref()
                        .is_some_and(|l| wire::key_order(l.as_bytes(), unit.as_bytes()).is_ge())
                    {
                        return Err(Error::Invalid("`units` not in strictly ascending order"));
                    }
                    last = Some(unit.clone());
                    units.insert(unit);
                }
                if units.is_empty() {
                    return Err(Error::Invalid("an empty `units`"));
                }
                Detail::UnknownUnits(units)
            }
            _ => return Err(Error::Invalid("not a budget/v1 failure reason")),
        };
        f.finish()?;
        Ok(detail)
    }

    /// The detail of `outcome`, if it is a failure with one of this extension's reasons. On an
    /// error, the receiver discards the response.
    pub fn of(outcome: &Outcome) -> Result<Option<Detail>, Error> {
        let Outcome::Failure(failure) = outcome else {
            return Ok(None);
        };
        let reason = failure.reason.as_str();
        if reason != EXHAUSTED && reason != UNKNOWN_UNITS {
            return Ok(None);
        }
        let detail = failure.detail.as_deref().ok_or(Error::Missing("detail"))?;
        Detail::decode(reason, detail).map(Some)
    }

    /// The failure that carries this detail.
    pub fn failure(&self) -> Failure {
        let reason = match self {
            Detail::Exhausted(_) => EXHAUSTED,
            Detail::UnknownUnits(_) => UNKNOWN_UNITS,
        };
        Failure {
            reason: Reason::Extension(reason.to_string()),
            detail: Some(self.encode()),
        }
    }
}

fn limits_value(limits: &BTreeMap<String, u64>) -> Value {
    wire::owned_map(
        limits
            .iter()
            .map(|(unit, amount)| (unit.as_bytes().to_vec(), Value::Uint(*amount)))
            .collect(),
    )
}

fn to_unit(value: Value) -> Result<String, Error> {
    let s = wire::to_text(value)?;
    if !is_unit(&s) {
        return Err(Error::Invalid("not a unit"));
    }
    Ok(s)
}

fn to_limits(value: Value) -> Result<BTreeMap<String, u64>, Error> {
    let Value::Map(entries) = value else {
        return Err(Error::Invalid("`limits` isn't a map"));
    };
    let mut limits = BTreeMap::new();
    for (unit, amount) in entries {
        let unit = to_unit(Value::Text(unit))?;
        let Value::Uint(amount) = amount else {
            return Err(Error::Invalid("an amount that isn't an integer"));
        };
        limits.insert(unit, amount);
    }
    if limits.is_empty() {
        return Err(Error::Invalid("an empty `limits`"));
    }
    Ok(limits)
}
