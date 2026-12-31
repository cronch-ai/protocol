//! The built-in table (spec/languages/lean4.md, "The Built-in Table"): the constants that Lean's
//! kernel recognizes by name, the axioms a construction may rest on, the constants that identity
//! unfolds, and the rest of their inductive blocks. A language's prelude is its table.

use super::kernel::{ref_from, ref_value, Ref};
use super::Family;
use crate::cbor::Value;
use crate::error::Error;
use crate::wire;
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    Kernel,
    Axiom,
    Identity,
    Block,
}

impl Role {
    pub fn as_str(self) -> &'static str {
        match self {
            Role::Kernel => "kernel",
            Role::Axiom => "axiom",
            Role::Identity => "identity",
            Role::Block => "block",
        }
    }

    fn from_str(s: &str) -> Option<Role> {
        [Role::Kernel, Role::Axiom, Role::Identity, Role::Block]
            .into_iter()
            .find(|r| r.as_str() == s)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Builtin {
    /// The Lean name, its components joined by `.`.
    pub name: String,
    pub role: Role,
    pub reference: Ref,
}

/// The names of the built-ins, with their roles, in the order of every table: every one of the
/// family without facts, and the first ones of the family with them.
pub const NAMES: [(&str, Role); 57] = [
    ("Nat", Role::Kernel),
    ("Nat.zero", Role::Kernel),
    ("Nat.succ", Role::Kernel),
    ("Nat.add", Role::Kernel),
    ("Nat.sub", Role::Kernel),
    ("Nat.mul", Role::Kernel),
    ("Nat.pow", Role::Kernel),
    ("Nat.gcd", Role::Kernel),
    ("Nat.div", Role::Kernel),
    ("Nat.mod", Role::Kernel),
    ("Nat.beq", Role::Kernel),
    ("Nat.ble", Role::Kernel),
    ("Nat.land", Role::Kernel),
    ("Nat.lor", Role::Kernel),
    ("Nat.xor", Role::Kernel),
    ("Nat.shiftLeft", Role::Kernel),
    ("Nat.shiftRight", Role::Kernel),
    ("String", Role::Kernel),
    ("String.ofList", Role::Kernel),
    ("Char", Role::Kernel),
    ("Char.ofNat", Role::Kernel),
    ("List", Role::Kernel),
    ("List.nil", Role::Kernel),
    ("List.cons", Role::Kernel),
    ("Bool", Role::Kernel),
    ("Bool.true", Role::Kernel),
    ("eagerReduce", Role::Kernel),
    ("Eq", Role::Kernel),
    ("Quot", Role::Kernel),
    ("Quot.mk", Role::Kernel),
    ("Quot.lift", Role::Kernel),
    ("Quot.ind", Role::Kernel),
    ("outParam", Role::Kernel),
    ("semiOutParam", Role::Kernel),
    ("optParam", Role::Kernel),
    ("autoParam", Role::Kernel),
    ("propext", Role::Axiom),
    ("Quot.sound", Role::Axiom),
    ("Classical.choice", Role::Axiom),
    ("Not", Role::Identity),
    ("Ne", Role::Identity),
    ("GT.gt", Role::Identity),
    ("LT.lt", Role::Identity),
    ("GE.ge", Role::Identity),
    ("LE.le", Role::Identity),
    ("False", Role::Identity),
    ("Bool.false", Role::Block),
    ("Bool.rec", Role::Block),
    ("Char.mk", Role::Block),
    ("Char.rec", Role::Block),
    ("Eq.rec", Role::Block),
    ("Eq.refl", Role::Block),
    ("False.rec", Role::Block),
    ("List.rec", Role::Block),
    ("Nat.rec", Role::Block),
    ("String.ofByteArray", Role::Block),
    ("String.rec", Role::Block),
];

/// The built-ins that follow `NAMES` in the family with facts, each with the minor version of the
/// first export format 3.x whose releases know it (spec/languages/lean4-facts.md, Appendix B).
pub const LATER: &[(u32, &str, Role)] = &[
    (2, "Array.mk", Role::Kernel),
    (2, "ByteArray", Role::Kernel),
    (2, "ByteArray.size", Role::Kernel),
    (2, "ByteArray.getAsNat!", Role::Kernel),
    (2, "UInt8", Role::Kernel),
    (2, "UInt8.ofNat", Role::Kernel),
    (2, "Array", Role::Block),
    (2, "Array.rec", Role::Block),
    (2, "ByteArray.mk", Role::Block),
    (2, "ByteArray.rec", Role::Block),
    (2, "UInt8.ofBitVec", Role::Block),
    (2, "UInt8.rec", Role::Block),
];

/// The built-ins of the releases whose exports have this format version, in the order of their
/// table; none for a version without a family.
pub fn names(format: &str) -> Vec<(&'static str, Role)> {
    let minor = match Family::of_format(format) {
        None => return vec![],
        Some(Family::Fixed) => 0,
        Some(Family::Facts) => super::minor(format).unwrap_or(0),
    };
    let later = LATER.iter().filter(|(since, ..)| *since <= minor);
    NAMES
        .into_iter()
        .chain(later.map(|(_, name, role)| (*name, *role)))
        .collect()
}

/// The built-ins that a string literal's references name, in order.
pub fn text_names(family: Family) -> &'static [&'static str] {
    match family {
        Family::Fixed => &["String.ofList", "Char.ofNat"],
        Family::Facts => &["String.ofList", "Char.ofNat", "ByteArray", "UInt8.ofNat"],
    }
}

/// Those of a byte array literal, which only the family with facts has.
pub fn bytes_names(family: Family) -> &'static [&'static str] {
    match family {
        Family::Fixed => &[],
        Family::Facts => &["ByteArray", "UInt8.ofNat"],
    }
}

/// The type of a prelude of `lean4`.
pub const BUILTINS: &str = "lean4/builtins";

/// The prelude that holds `table`.
pub fn prelude(table: &[Builtin]) -> Value {
    let rows = table
        .iter()
        .map(|b| {
            Value::Array(vec![
                wire::text(&b.name),
                wire::text(b.role.as_str()),
                ref_value(&b.reference),
            ])
        })
        .collect();
    wire::map(vec![
        ("table", Value::Array(rows)),
        ("type", wire::text(BUILTINS)),
    ])
}

fn text(v: &Value) -> Result<&str, Error> {
    match v {
        Value::Text(t) => core::str::from_utf8(t).map_err(|_| Error::Invalid("a text")),
        _ => Err(Error::Invalid("a built-in's name or role that isn't text")),
    }
}

/// The table that a `lean4/builtins` prelude of `family` holds: empty, or the built-ins of `NAMES`
/// in order. In the family with facts, others may follow, whichever a release's kernel knows.
pub fn table(family: Family, prelude: &Value) -> Result<Vec<Builtin>, Error> {
    let bad = Error::Invalid("a prelude that isn't a table of lean4's built-ins");
    let Value::Map(es) = prelude else {
        return Err(bad);
    };
    if es.len() != 2 {
        return Err(bad);
    }
    let get = |k: &[u8]| {
        es.iter()
            .find(|(key, _)| key.as_slice() == k)
            .map(|(_, v)| v)
    };
    if get(b"type") != Some(&wire::text(BUILTINS)) {
        return Err(bad);
    }
    let Some(Value::Array(rows)) = get(b"table") else {
        return Err(bad);
    };
    let more = rows.len() > NAMES.len() && family == Family::Facts;
    if !rows.is_empty() && rows.len() != NAMES.len() && !more {
        return Err(bad);
    }
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (i, row) in rows.iter().enumerate() {
        let Value::Array(cells) = row else {
            return Err(bad);
        };
        let [n, r, reference] = cells.as_slice() else {
            return Err(bad);
        };
        let name = text(n)?;
        let role = Role::from_str(text(r)?).ok_or(bad)?;
        let known = match NAMES.get(i) {
            Some(row) => *row == (name, role),
            // An axiom is one that a construction may rest on: no release adds one.
            None => !name.is_empty() && matches!(role, Role::Kernel | Role::Block),
        };
        if !known || !seen.insert(name) {
            return Err(bad);
        }
        let reference = ref_from(reference)?;
        if !matches!(reference, Ref::Def(_) | Ref::Member(..)) {
            return Err(bad);
        }
        out.push(Builtin {
            name: String::from(name),
            role,
            reference,
        });
    }
    Ok(out)
}
