//! Language families and languages (core.md, Sections 4.1 and 7): the families this repository
//! defines, by the CDDL of their forms, and the combinators `not`, `all_of` and `any_of`.

use crate::cbor::Value;
use crate::hash::Hash;
use crate::object::{Goal, Language, LanguageFamily, Object};
use crate::wire;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

/// The forms of each family this repository defines: the bytes of `spec/languages/<name>.cddl`.
pub const LEAN4_FORMS: &str = include_str!("forms/lean4.cddl");
/// `lean4` with the facts that Lean states (spec/languages/lean4-facts.md).
pub const LEAN4_FACTS_FORMS: &str = include_str!("forms/lean4-facts.cddl");
pub const VERUS_FORMS: &str = include_str!("forms/verus.cddl");
pub const ROCQ_FORMS: &str = include_str!("forms/rocq.cddl");
pub const DAFNY_FORMS: &str = include_str!("forms/dafny.cddl");
pub const BEND2_FORMS: &str = include_str!("forms/bend2.cddl");
pub const EFFECTS_FORMS: &str = include_str!("forms/effects.cddl");
pub const COMBINATORS_FORMS: &str = include_str!("forms/combinators.cddl");

/// The family with this name and these forms.
pub fn family(name: &str, forms: &str) -> LanguageFamily {
    LanguageFamily {
        name: String::from(name),
        forms: String::from(forms),
    }
}

/// A form: a map with this `type` and these other entries.
pub fn form(kind: &str, entries: Vec<(&str, Value)>) -> Value {
    let mut all = entries;
    all.push(("type", wire::text(kind)));
    wire::map(all)
}

/// The language of `family` with `prelude`.
pub fn language(family: &LanguageFamily, prelude: Value) -> Language {
    Language {
        family: Object::LanguageFamily(family.clone()).content_hash(),
        prelude,
    }
}

pub fn lean4() -> LanguageFamily {
    family("lean4", LEAN4_FORMS)
}

pub fn lean4_facts() -> LanguageFamily {
    family("lean4", LEAN4_FACTS_FORMS)
}

pub fn verus() -> LanguageFamily {
    family("verus", VERUS_FORMS)
}

pub fn rocq() -> LanguageFamily {
    family("rocq", ROCQ_FORMS)
}

pub fn dafny() -> LanguageFamily {
    family("dafny", DAFNY_FORMS)
}

pub fn bend2() -> LanguageFamily {
    family("bend2", BEND2_FORMS)
}

pub fn effects() -> LanguageFamily {
    family("effects", EFFECTS_FORMS)
}

pub fn combinators() -> LanguageFamily {
    family("combinators", COMBINATORS_FORMS)
}

/// The one language of `effects`: its prelude is empty.
pub fn effects_language() -> Language {
    language(&effects(), form("effects/prelude", vec![]))
}

/// The language of the combinators `not`, `all_of` and `any_of`: goals about other goals.
pub fn combinators_language() -> Language {
    language(&combinators(), form("combinators/prelude", vec![]))
}

fn combinators_hash() -> Hash {
    Object::Language(combinators_language()).content_hash()
}

/// The goal that `goal` does not hold: a construction for it refutes `goal`.
pub fn not(goal: &Hash) -> Goal {
    Goal {
        language: combinators_hash(),
        spec: form("combinators/not", vec![("goal", wire::link(goal))]),
    }
}

/// The parts of a combinator, ascending and without repetition: `None` for fewer than two.
fn parts(goals: &[Hash]) -> Option<Value> {
    let mut links: Vec<Value> = goals.iter().map(wire::link).collect();
    links.sort_by_key(crate::cbor::encode);
    links.dedup();
    (links.len() >= 2).then_some(Value::Array(links))
}

/// The goal that one construction satisfies every one of `goals`.
pub fn all_of(goals: &[Hash]) -> Option<Goal> {
    Some(Goal {
        language: combinators_hash(),
        spec: form("combinators/all_of", vec![("goals", parts(goals)?)]),
    })
}

/// The goal that a construction satisfies any one of `goals`.
pub fn any_of(goals: &[Hash]) -> Option<Goal> {
    Some(Goal {
        language: combinators_hash(),
        spec: form("combinators/any_of", vec![("goals", parts(goals)?)]),
    })
}

/// A goal of the combinators, read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Combinator {
    Not(Hash),
    AllOf(Vec<Hash>),
    AnyOf(Vec<Hash>),
}

/// What `goal` combines, if it is a well-formed goal of the combinators.
pub fn combinator(goal: &Goal) -> Option<Combinator> {
    if goal.language != combinators_hash() {
        return None;
    }
    let Value::Map(es) = &goal.spec else {
        return None;
    };
    let get = |k: &[u8]| {
        es.iter()
            .find(|(key, _)| key.as_slice() == k)
            .map(|(_, v)| v)
    };
    if es.len() != 2 {
        return None;
    }
    let Some(Value::Text(kind)) = get(b"type") else {
        return None;
    };
    let link = |v: &Value| match v {
        Value::Link(b) => Hash::from_link(b),
        _ => None,
    };
    match kind.as_slice() {
        b"combinators/not" => Some(Combinator::Not(link(get(b"goal")?)?)),
        b"combinators/all_of" | b"combinators/any_of" => {
            let Value::Array(xs) = get(b"goals")? else {
                return None;
            };
            let hs: Vec<Hash> = xs.iter().map(link).collect::<Option<_>>()?;
            if Some(xs)
                != parts(&hs).as_ref().map(|p| match p {
                    Value::Array(a) => a,
                    _ => unreachable!(),
                })
            {
                return None;
            }
            Some(if kind.as_slice() == b"combinators/all_of" {
                Combinator::AllOf(hs)
            } else {
                Combinator::AnyOf(hs)
            })
        }
        _ => None,
    }
}
