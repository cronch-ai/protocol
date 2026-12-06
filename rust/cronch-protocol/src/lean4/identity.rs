//! The identity function of `lean4` (spec/languages/lean4.md, "Identity"): a key for the type a
//! goal states, which unfolds `Not`, `Ne`, `GT.gt` and `GE.ge`.

use super::builtins::Builtin;
use super::kernel::{Expr, Level, Ref, Table};
use crate::cbor::{self, Value};
use crate::hash::Hash;
use alloc::vec;
use alloc::vec::Vec;

type Key = [u8; 32];

fn text(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}

fn key_of(items: Vec<Value>) -> Key {
    *Hash::of(&cbor::encode(&Value::Array(items))).digest()
}

fn key_value(k: &Key) -> Value {
    Value::Bytes(k.to_vec())
}

fn ref_key(r: &Ref) -> Option<Value> {
    match r {
        Ref::Def(h) | Ref::Lemma(h) | Ref::Value(h) => {
            Some(Value::Bytes(h.to_multihash().to_vec()))
        }
        Ref::Member(h, i) => Some(Value::Array(vec![
            Value::Bytes(h.to_multihash().to_vec()),
            Value::Uint(*i),
        ])),
        Ref::Own(_) | Ref::Hole(_) => None,
    }
}

fn builtin(table: &[Builtin], name: &str) -> Option<Ref> {
    table.iter().find(|b| b.name == name).map(|b| b.reference)
}

/// The identity key of a goal in `spec_lang` whose `spec` is the expression `root` of `t`, or
/// `None` if it refers to a hole or to a position of its own.
pub fn identity_key(
    spec_lang: &str,
    builtins: &[Builtin],
    t: &Table,
    root: usize,
) -> Option<Vec<u8>> {
    let key = keys(builtins, t, root)?;
    Some(cbor::encode(&Value::Array(vec![
        text("lean4/identity"),
        text(spec_lang),
        Value::Uint(t.uparams),
        key_value(&key),
    ])))
}

/// The identity key of the falsum goal of `spec_lang`: the built-in `False`, with no universe
/// parameters.
pub fn falsum_key(spec_lang: &str, builtins: &[Builtin]) -> Option<Vec<u8>> {
    let falsum = builtin(builtins, "False")?;
    let key = key_of(vec![text("const"), ref_key(&falsum)?, Value::Array(vec![])]);
    Some(cbor::encode(&Value::Array(vec![
        text("lean4/identity"),
        text(spec_lang),
        Value::Uint(0),
        key_value(&key),
    ])))
}

fn keys(builtins: &[Builtin], t: &Table, root: usize) -> Option<Key> {
    let mut levels: Vec<Key> = Vec::with_capacity(t.levels.len());
    for l in &t.levels {
        let at = |i: &usize| levels.get(*i).map(key_value);
        let k = match l {
            Level::Zero => key_of(vec![text("zero")]),
            Level::Succ(a) => key_of(vec![text("succ"), at(a)?]),
            Level::Max(a, b) => key_of(vec![text("max"), at(a)?, at(b)?]),
            Level::IMax(a, b) => key_of(vec![text("imax"), at(a)?, at(b)?]),
            Level::Param(p) => key_of(vec![text("param"), Value::Uint(*p)]),
        };
        levels.push(k);
    }
    let level_keys =
        |ls: &[usize]| -> Option<Vec<Key>> { ls.iter().map(|l| levels.get(*l).copied()).collect() };
    let constant = |r: &Ref, ls: &[Key]| -> Option<Key> {
        Some(key_of(vec![
            text("const"),
            ref_key(r)?,
            Value::Array(ls.iter().map(key_value).collect()),
        ]))
    };
    let named = |name: &str| builtin(builtins, name);
    let (not, ne, gt, ge) = (named("Not"), named("Ne"), named("GT.gt"), named("GE.ge"));
    let (eq, lt, le) = (named("Eq")?, named("LT.lt")?, named("LE.le")?);
    let false_key = constant(&named("False")?, &[])?;
    let mut exprs: Vec<Key> = Vec::with_capacity(t.exprs.len());
    for (i, e) in t.exprs.iter().enumerate() {
        if i > root {
            break;
        }
        let at = |j: &usize| (*j < i).then(|| exprs[*j]);
        let k = match e {
            Expr::BVar(n) => key_of(vec![text("bvar"), Value::Uint(*n)]),
            Expr::Sort(l) => key_of(vec![text("sort"), key_value(levels.get(*l)?)]),
            Expr::Const(r, ls) => constant(r, &level_keys(ls)?)?,
            Expr::App(..) => {
                let mut args: Vec<Key> = Vec::new();
                let mut head = i;
                while let Some(Expr::App(f, a)) = t.exprs.get(head) {
                    if *f >= head || *a >= i {
                        return None;
                    }
                    args.push(exprs[*a]);
                    head = *f;
                }
                args.reverse();
                let applied = |f: Key, args: &[Key]| {
                    args.iter().fold(f, |f, a| {
                        key_of(vec![text("app"), key_value(&f), key_value(a)])
                    })
                };
                let arrow = |from: Key| {
                    key_of(vec![
                        text("forall"),
                        key_value(&from),
                        key_value(&false_key),
                    ])
                };
                let head_ref = match t.exprs.get(head) {
                    Some(Expr::Const(r, ls)) => Some((*r, level_keys(ls)?)),
                    _ => None,
                };
                let is = |b: Option<Ref>, levels: usize, arity: usize| match (&head_ref, b) {
                    (Some((r, ls)), Some(b)) => {
                        *r == b && ls.len() == levels && args.len() == arity
                    }
                    _ => false,
                };
                let us = head_ref
                    .as_ref()
                    .map(|(_, ls)| ls.clone())
                    .unwrap_or_default();
                if is(not, 0, 1) {
                    arrow(args[0])
                } else if is(ne, 1, 3) {
                    arrow(applied(constant(&eq, &us)?, &args))
                } else if is(gt, 1, 4) {
                    applied(constant(&lt, &us)?, &[args[0], args[1], args[3], args[2]])
                } else if is(ge, 1, 4) {
                    applied(constant(&le, &us)?, &[args[0], args[1], args[3], args[2]])
                } else {
                    let (f, a) = match e {
                        Expr::App(f, a) => (at(f)?, at(a)?),
                        _ => return None,
                    };
                    key_of(vec![text("app"), key_value(&f), key_value(&a)])
                }
            }
            Expr::Lam(a, b) => key_of(vec![text("lam"), key_value(&at(a)?), key_value(&at(b)?)]),
            Expr::Forall(a, b) => {
                key_of(vec![text("forall"), key_value(&at(a)?), key_value(&at(b)?)])
            }
            Expr::Let(a, b, c) => key_of(vec![
                text("let"),
                key_value(&at(a)?),
                key_value(&at(b)?),
                key_value(&at(c)?),
            ]),
            Expr::Nat(n) => key_of(vec![text("nat"), text(n)]),
            Expr::Str(s) => key_of(vec![text("str"), text(s)]),
            Expr::Proj(r, idx, e) => key_of(vec![
                text("proj"),
                ref_key(r)?,
                Value::Uint(*idx),
                key_value(&at(e)?),
            ]),
        };
        exprs.push(k);
    }
    exprs.get(root).copied()
}
