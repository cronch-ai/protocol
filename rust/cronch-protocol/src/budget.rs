use crate::cbor::{self, Value};
use crate::error::Error;
use crate::message::{Envelope, Failure, Outcome, Reason};
use crate::object::decode_value;
use crate::wire::{self, Fields};
use alloc::collections::BTreeMap;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "budget/v1";
pub const EXHAUSTED: &str = "budget/v1:exhausted";

pub const CALLS: &str = "budget/v1:calls";

/// Millionths of a US dollar.
pub const MICRO_USD: &str = "budget/v1:iso4217_usd_e6";

/// A currency, by the standard that assigns its code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Currency<'a> {
    /// An alphabetic code of ISO 4217 (<https://en.wikipedia.org/wiki/ISO_4217>), such as `USD`.
    Iso4217(&'a str),
    /// A Digital Token Identifier of ISO 24165 (<https://dtif.org/>).
    Dti(&'a str),
}

/// The unit of money that counts `currency` in quanta of 10^-`exponent` of one unit of it.
pub fn money(currency: Currency, exponent: u32) -> Option<String> {
    let (prefix, code, len) = match currency {
        Currency::Iso4217(code) => ("iso4217", code, 3),
        Currency::Dti(code) => ("dti", code, 9),
    };
    let alphabet = |b: u8| match currency {
        Currency::Iso4217(_) => b.is_ascii_alphabetic(),
        Currency::Dti(_) => b.is_ascii_alphanumeric(),
    };
    if code.len() != len || !code.bytes().all(alphabet) {
        return None;
    }
    Some(alloc::format!(
        "budget/v1:{prefix}_{}_e{exponent}",
        code.to_ascii_lowercase()
    ))
}

pub fn is_unit(s: &str) -> bool {
    wire::is_extension_name(s.as_bytes())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Budget {
    limits: BTreeMap<String, u64>,
}

impl Budget {
    pub fn new(limits: BTreeMap<String, u64>) -> Option<Budget> {
        if limits.is_empty() || !limits.keys().all(|u| is_unit(u)) {
            return None;
        }
        Some(Budget { limits })
    }

    pub fn limits(&self) -> &BTreeMap<String, u64> {
        &self.limits
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&wire::map(vec![("limits", amounts_value(&self.limits))]))
    }

    pub fn decode(bytes: &[u8]) -> Result<Budget, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("budget/v1 data isn't a map")),
        };
        let limits = to_amounts(f.required("limits")?)?;
        f.finish()?;
        Ok(Budget { limits })
    }

    pub fn of(envelope: &Envelope) -> Result<Option<Budget>, Error> {
        let Some(data) = envelope.data(NAMESPACE) else {
            return Ok(None);
        };
        Budget::decode(data).map(Some)
    }

    /// Carries the budget in `envelope`, requiring `budget/v1` if `required`, and requiring each
    /// of `units`, which must be units the budget limits.
    pub fn attach(&self, envelope: &mut Envelope, required: bool, units: &[&str]) {
        envelope.insert_extension(NAMESPACE.to_string(), self.encode(), required);
        for unit in units {
            envelope.require(unit);
        }
    }

    /// The units of the budget that `envelope` requires.
    pub fn required_units<'a>(&'a self, envelope: &Envelope) -> Vec<&'a str> {
        self.limits
            .keys()
            .map(String::as_str)
            .filter(|u| envelope.is_required(u))
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Exhausted {
    pub unit: String,
    pub spent: Option<BTreeMap<String, u64>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Detail {
    Exhausted(Exhausted),
}

impl Detail {
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&match self {
            Detail::Exhausted(e) => {
                let mut entries = vec![("unit", wire::text(&e.unit))];
                if let Some(spent) = &e.spent {
                    entries.push(("spent", amounts_value(spent)));
                }
                wire::map(entries)
            }
        })
    }

    pub fn decode(reason: &str, bytes: &[u8]) -> Result<Detail, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("a budget/v1 detail that isn't a map")),
        };
        let detail = match reason {
            EXHAUSTED => Detail::Exhausted(Exhausted {
                unit: to_unit(f.required("unit")?)?,
                spent: f.optional("spent").map(to_amounts).transpose()?,
            }),
            _ => return Err(Error::Invalid("not a budget/v1 failure reason")),
        };
        f.finish()?;
        Ok(detail)
    }

    pub fn of(outcome: &Outcome) -> Result<Option<Detail>, Error> {
        let Outcome::Failure(failure) = outcome else {
            return Ok(None);
        };
        let reason = failure.reason.as_str();
        if reason != EXHAUSTED {
            return Ok(None);
        }
        let detail = failure.detail.as_deref().ok_or(Error::Missing("detail"))?;
        Detail::decode(reason, detail).map(Some)
    }

    pub fn failure(&self) -> Failure {
        let reason = match self {
            Detail::Exhausted(_) => EXHAUSTED,
        };
        Failure {
            reason: Reason::Extension(reason.to_string()),
            detail: Some(self.encode()),
        }
    }
}

fn amounts_value(amounts: &BTreeMap<String, u64>) -> Value {
    wire::owned_map(
        amounts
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

fn to_amounts(value: Value) -> Result<BTreeMap<String, u64>, Error> {
    let Value::Map(entries) = value else {
        return Err(Error::Invalid("amounts that aren't a map"));
    };
    let mut amounts = BTreeMap::new();
    for (unit, amount) in entries {
        let unit = to_unit(Value::Text(unit))?;
        let Value::Uint(amount) = amount else {
            return Err(Error::Invalid("an amount that isn't an integer"));
        };
        amounts.insert(unit, amount);
    }
    if amounts.is_empty() {
        return Err(Error::Invalid("empty amounts"));
    }
    Ok(amounts)
}
