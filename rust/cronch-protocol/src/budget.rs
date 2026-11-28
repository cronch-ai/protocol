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
pub const EXHAUSTED: &str = "budget/v1:exhausted";
pub const UNKNOWN_UNITS: &str = "budget/v1:unknown_units";

pub const CALLS: &str = "budget/v1:calls";

pub fn is_unit(s: &str) -> bool {
    wire::is_extension_name(s.as_bytes())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Budget {
    limits: BTreeMap<String, u64>,
    critical: BTreeSet<String>,
}

impl Budget {
    pub fn new(limits: BTreeMap<String, u64>, critical: BTreeSet<String>) -> Option<Budget> {
        if limits.is_empty()
            || !limits.keys().all(|u| is_unit(u))
            || !critical.iter().all(|u| limits.contains_key(u))
        {
            return None;
        }
        Some(Budget { limits, critical })
    }

    pub fn limits(&self) -> &BTreeMap<String, u64> {
        &self.limits
    }

    pub fn critical(&self) -> &BTreeSet<String> {
        &self.critical
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut entries = vec![("limits", amounts_value(&self.limits))];
        if !self.critical.is_empty() {
            entries.push(("critical", units_value(&self.critical)));
        }
        cbor::encode(&wire::map(entries))
    }

    pub fn decode(bytes: &[u8]) -> Result<Budget, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("budget/v1 data isn't a map")),
        };
        let limits = to_amounts(f.required("limits")?)?;
        let critical = f.optional("critical").map(to_units).transpose()?;
        f.finish()?;
        Budget::new(limits, critical.unwrap_or_default())
            .ok_or(Error::Invalid("a critical unit without a limit"))
    }

    pub fn of(envelope: &Envelope) -> Result<Option<Budget>, Error> {
        let Some(data) = envelope.ext.get(NAMESPACE) else {
            return Ok(None);
        };
        let budget = Budget::decode(data)?;
        if !budget.critical.is_empty() && !envelope.critical.contains(NAMESPACE) {
            return Err(Error::Invalid(
                "critical units in a budget that isn't critical",
            ));
        }
        Ok(Some(budget))
    }

    pub fn attach(&self, envelope: &mut Envelope, critical: bool) {
        envelope.ext.insert(NAMESPACE.to_string(), self.encode());
        if critical || !self.critical.is_empty() {
            envelope.critical.insert(NAMESPACE.to_string());
        } else {
            envelope.critical.remove(NAMESPACE);
        }
    }

    pub fn unknown_units(&self, counted_units: &[&str]) -> Option<Detail> {
        let unknown: BTreeSet<String> = self
            .critical
            .iter()
            .filter(|u| !counted_units.contains(&u.as_str()))
            .cloned()
            .collect();
        (!unknown.is_empty()).then_some(Detail::UnknownUnits(unknown))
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
    UnknownUnits(BTreeSet<String>),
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
            Detail::UnknownUnits(units) => wire::map(vec![("units", units_value(units))]),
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
            UNKNOWN_UNITS => Detail::UnknownUnits(to_units(f.required("units")?)?),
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
        if reason != EXHAUSTED && reason != UNKNOWN_UNITS {
            return Ok(None);
        }
        let detail = failure.detail.as_deref().ok_or(Error::Missing("detail"))?;
        Detail::decode(reason, detail).map(Some)
    }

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

fn amounts_value(amounts: &BTreeMap<String, u64>) -> Value {
    wire::owned_map(
        amounts
            .iter()
            .map(|(unit, amount)| (unit.as_bytes().to_vec(), Value::Uint(*amount)))
            .collect(),
    )
}

fn units_value(units: &BTreeSet<String>) -> Value {
    let mut units: Vec<&String> = units.iter().collect();
    units.sort_by(|a, b| wire::key_order(a.as_bytes(), b.as_bytes()));
    Value::Array(units.into_iter().map(|u| wire::text(u)).collect())
}

fn to_unit(value: Value) -> Result<String, Error> {
    let s = wire::to_text(value)?;
    if !is_unit(&s) {
        return Err(Error::Invalid("not a unit"));
    }
    Ok(s)
}

fn to_units(value: Value) -> Result<BTreeSet<String>, Error> {
    let mut units = BTreeSet::new();
    let mut last: Option<String> = None;
    for item in wire::to_array(value)? {
        let unit = to_unit(item)?;
        if last
            .as_ref()
            .is_some_and(|l| wire::key_order(l.as_bytes(), unit.as_bytes()).is_ge())
        {
            return Err(Error::Invalid("units not in strictly ascending order"));
        }
        last = Some(unit.clone());
        units.insert(unit);
    }
    if units.is_empty() {
        return Err(Error::Invalid("an empty list of units"));
    }
    Ok(units)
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
