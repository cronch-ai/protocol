//! The Lean 4 language definition (spec/languages/lean4.md): the rules of its specifications and
//! terms that bytes can show, the names by which a term refers to holes and cited constructions,
//! and composition. Acceptance needs Lean itself, and is not here.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::object::{Construction, Goal, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::{String, ToString};
use alloc::vec::Vec;

pub const PREFIX: &str = "lean4@";

/// The axioms that an accepted construction may assume.
pub const AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

const CITATION: &[u8] = b"sha256_";
const HOLE: &[u8] = b"hole_";

pub fn is_lean4(spec_lang: &str) -> bool {
    spec_lang.len() > PREFIX.len() && spec_lang.starts_with(PREFIX)
}

pub fn check_text(text: &[u8]) -> Result<(), Error> {
    let text =
        core::str::from_utf8(text).map_err(|_| Error::Invalid("Lean text that isn't UTF-8"))?;
    if text.is_empty() {
        return Err(Error::Invalid("empty Lean text"));
    }
    if text
        .chars()
        .any(|c| c.is_ascii_control() && c != '\t' && c != '\n')
    {
        return Err(Error::Invalid("a control character in Lean text"));
    }
    let blank = |c: char| c == '\t' || c == '\n' || c == ' ';
    if text.starts_with(blank) || text.ends_with(blank) {
        return Err(Error::Invalid(
            "Lean text that begins or ends with whitespace",
        ));
    }
    Ok(())
}

fn digest_hex(hash: &Hash) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    hash.digest()
        .iter()
        .flat_map(|byte| {
            [
                DIGITS[usize::from(byte >> 4)],
                DIGITS[usize::from(byte & 0xf)],
            ]
        })
        .map(char::from)
        .collect()
}

/// The name by which a term cites the construction with this content hash.
pub fn citation_name(construction: &Hash) -> String {
    let mut name = String::from("sha256_");
    name.push_str(&digest_hex(construction));
    name
}

/// The name by which a term refers to the hole whose goal has this content hash.
pub fn hole_name(goal: &Hash) -> String {
    let mut name = String::from("hole_sha256_");
    name.push_str(&digest_hex(goal));
    name
}

/// The digests that a term refers to: its holes' goals, and the constructions it cites.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct References {
    pub holes: BTreeSet<Hash>,
    pub citations: BTreeSet<Hash>,
}

pub fn references(term: &[u8]) -> Result<References, Error> {
    let mut found = References::default();
    let mut at = 0;
    while let Some(offset) = find(&term[at..], CITATION) {
        let start = at + offset;
        let digits = start + CITATION.len();
        let digest = term
            .get(digits..digits + 64)
            .and_then(parse_digest)
            .ok_or(Error::Invalid(
                "a reference that isn't followed by a digest",
            ))?;
        let hash = Hash::from_digest(digest);
        if term[..start].ends_with(HOLE) {
            found.holes.insert(hash);
        } else {
            found.citations.insert(hash);
        }
        at = digits;
    }
    Ok(found)
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn parse_digest(hex: &[u8]) -> Option<[u8; 32]> {
    let nibble = |c: &u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let mut digest = [0u8; 32];
    if hex.len() != 2 * digest.len() {
        return None;
    }
    for (byte, [high, low]) in digest.iter_mut().zip(hex.as_chunks::<2>().0) {
        *byte = nibble(high)? << 4 | nibble(low)?;
    }
    Some(digest)
}

pub fn check_goal(goal: &Goal) -> Result<(), Error> {
    if !is_lean4(&goal.spec_lang) {
        return Err(Error::Invalid("a goal that isn't in lean4"));
    }
    check_text(&goal.spec)?;
    let refs = references(&goal.spec)?;
    if !refs.holes.is_empty() {
        return Err(Error::Invalid("a spec that refers to a hole"));
    }
    if refs.citations != goal.context {
        return Err(Error::Invalid(
            "a spec whose citations aren't its goal's context",
        ));
    }
    Ok(())
}

/// Whether `construction` is well-formed as a construction for `goal`.
pub fn check_construction(construction: &Construction, goal: &Goal) -> Result<(), Error> {
    check_goal(goal)?;
    if construction.goal != goal.content_hash() {
        return Err(Error::Invalid("a construction for another goal"));
    }
    check_text(&construction.term)?;
    for (_, hole) in construction.holes.iter() {
        check_goal(hole)?;
        if hole.spec_lang != goal.spec_lang {
            return Err(Error::Invalid("a hole in another language"));
        }
    }
    let refs = references(&construction.term)?;
    let holes: BTreeSet<Hash> = construction.holes.iter().map(|(h, _)| *h).collect();
    if refs.holes != holes {
        return Err(Error::Invalid(
            "a term whose holes aren't its construction's",
        ));
    }
    if refs.citations != construction.deps {
        return Err(Error::Invalid(
            "a term whose citations aren't its construction's deps",
        ));
    }
    Ok(())
}

struct Declaration {
    name: String,
    needs: BTreeSet<String>,
    text: String,
}

fn declaration(
    name: String,
    goal: &Goal,
    construction: &Construction,
) -> Result<Declaration, Error> {
    let refs = references(&construction.term)?;
    let needs = refs
        .holes
        .iter()
        .map(hole_name)
        .chain(
            refs.citations
                .iter()
                .chain(&goal.context)
                .map(citation_name),
        )
        .collect();
    let spec = &goal.spec;
    let text = |bytes: &[u8]| {
        String::from_utf8(bytes.to_vec()).map_err(|_| Error::Invalid("Lean text that isn't UTF-8"))
    };
    let mut out = String::from("def ");
    out.push_str(&name);
    out.push_str(" : ");
    out.push_str(&text(spec)?);
    out.push_str(" :=\n");
    out.push_str(&text(&construction.term)?);
    out.push_str("\n\n");
    Ok(Declaration {
        name,
        needs,
        text: out,
    })
}

/// The module that composition forms for `construction`: `objects` holds the cited constructions
/// and the goal of each construction, by content hash, and `filling` the content hash of the
/// construction that fills each hole, by its goal's content hash.
pub fn module(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<String, Error> {
    let goal_of = |c: &Construction| match objects.get(&c.goal) {
        Some(Object::Goal(g)) => Ok(g.clone()),
        _ => Err(Error::Invalid("a construction whose goal is missing")),
    };
    let construction_at = |h: &Hash| match objects.get(h) {
        Some(Object::Construction(c)) => Ok(c.clone()),
        _ => Err(Error::Invalid("a construction that is missing")),
    };
    let root_goal = goal_of(construction)?;
    let mut declarations: BTreeMap<String, Declaration> = BTreeMap::new();
    let mut pending: Vec<(String, Construction, Goal)> = alloc::vec![(
        citation_name(&construction.content_hash()),
        construction.clone(),
        root_goal.clone(),
    )];
    while let Some((name, c, goal)) = pending.pop() {
        if declarations.contains_key(&name) {
            continue;
        }
        check_construction(&c, &goal)?;
        if goal.spec_lang != root_goal.spec_lang {
            return Err(Error::Invalid("a construction in another language"));
        }
        for dep in c.deps.iter().chain(&goal.context) {
            let cited = construction_at(dep)?;
            let cited_goal = goal_of(&cited)?;
            pending.push((citation_name(dep), cited, cited_goal));
        }
        for (hole, hole_goal) in c.holes.iter() {
            let filler = filling
                .get(hole)
                .ok_or(Error::Invalid("a hole the filling doesn't fill"))?;
            pending.push((hole_name(hole), construction_at(filler)?, hole_goal.clone()));
        }
        declarations.insert(name.clone(), declaration(name, &goal, &c)?);
    }
    let mut placed: BTreeSet<String> = BTreeSet::new();
    let mut out = String::new();
    while placed.len() < declarations.len() {
        let next = declarations
            .values()
            .find(|d| !placed.contains(&d.name) && d.needs.is_subset(&placed))
            .ok_or(Error::Invalid("a composition whose needs form a cycle"))?;
        out.push_str(&next.text);
        placed.insert(next.name.clone());
    }
    Ok(out)
}

/// A component of a Lean name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum NamePart {
    Str(String),
    Num(u64),
}

/// A Lean name, by its components from the root. The anonymous name has none.
pub type Name = Vec<NamePart>;

/// A universe level of an elaborated type. Each `usize` is the index of a level before it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Level {
    Zero,
    Succ(usize),
    Max(usize, usize),
    IMax(usize, usize),
    Param(Name),
}

/// An expression of Lean's kernel, without the parts that no key includes. Each `usize` is the
/// index of an expression before it, except a constant's and a sort's levels, which index levels.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    BVar(u64),
    Sort(usize),
    Const(Name, Vec<usize>),
    App(usize, usize),
    Lam(usize, usize),
    ForallE(usize, usize),
    LetE(usize, usize, usize),
    /// A natural number literal, in decimal.
    Nat(String),
    Str(String),
    Proj(Name, u64, usize),
    MData(usize),
}

/// The type of the theorem that a goal's `spec` elaborates to, and its universe parameters, in
/// order. The type is the last of `exprs`, which, like `levels`, refer only to earlier entries,
/// as an export of lean4export does (<https://github.com/leanprover/lean4export>).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElaboratedType {
    pub level_params: Vec<Name>,
    pub levels: Vec<Level>,
    pub exprs: Vec<Expr>,
}

const IDENTITY: &str = "lean4/identity";

/// The identity key of a goal in `spec_lang` whose elaborated type is `t`, or `None` if `t`
/// refers to an entry that doesn't precede it, or to a universe parameter it doesn't have.
pub fn identity_key(spec_lang: &str, t: &ElaboratedType) -> Option<Vec<u8>> {
    let key = keys(t)?;
    Some(cbor::encode(&Value::Array(alloc::vec![
        text(IDENTITY),
        text(spec_lang),
        Value::Bytes(key.to_vec()),
    ])))
}

/// The identity hash of a goal in `spec_lang` whose elaborated type is `t`.
pub fn identity(spec_lang: &str, t: &ElaboratedType) -> Option<Hash> {
    identity_key(spec_lang, t).map(|k| Hash::of(&k))
}

type Key = [u8; 32];

fn text(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}

fn node(items: Vec<Value>) -> Key {
    *Hash::of(&cbor::encode(&Value::Array(items))).digest()
}

fn key_value(k: &Key) -> Value {
    Value::Bytes(k.to_vec())
}

fn name_value(n: &Name) -> Value {
    Value::Array(
        n.iter()
            .map(|p| match p {
                NamePart::Str(s) => text(s),
                NamePart::Num(i) => Value::Uint(*i),
            })
            .collect(),
    )
}

fn name(parts: &[&str]) -> Name {
    parts.iter().map(|p| NamePart::Str(p.to_string())).collect()
}

fn is_decimal(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && (s == "0" || !s.starts_with('0'))
}

/// The key of `t`'s type: each level, then each expression, from the keys of those before it.
/// Which levels and expressions the type, the last expression, refers to, directly or not; or
/// `None` if one of them refers to an entry that doesn't precede it.
fn reachable(t: &ElaboratedType) -> Option<(Vec<bool>, Vec<bool>)> {
    let n = t.exprs.len();
    let mut exprs = alloc::vec![false; n];
    let mut levels = alloc::vec![false; t.levels.len()];
    *exprs.last_mut()? = true;
    for i in (0..n).rev() {
        if !exprs[i] {
            continue;
        }
        let (es, ls): (Vec<usize>, &[usize]) = match &t.exprs[i] {
            Expr::BVar(_) | Expr::Nat(_) | Expr::Str(_) => (Vec::new(), &[]),
            Expr::Sort(l) => (Vec::new(), core::slice::from_ref(l)),
            Expr::Const(_, us) => (Vec::new(), us),
            Expr::App(a, b) | Expr::Lam(a, b) | Expr::ForallE(a, b) => (alloc::vec![*a, *b], &[]),
            Expr::LetE(a, b, c) => (alloc::vec![*a, *b, *c], &[]),
            Expr::Proj(_, _, e) | Expr::MData(e) => (alloc::vec![*e], &[]),
        };
        for j in es {
            *exprs.get_mut(j).filter(|_| j < i)? = true;
        }
        for l in ls {
            *levels.get_mut(*l)? = true;
        }
    }
    for i in (0..levels.len()).rev() {
        if !levels[i] {
            continue;
        }
        let ls: &[usize] = match &t.levels[i] {
            Level::Zero | Level::Param(_) => &[],
            Level::Succ(l) => core::slice::from_ref(l),
            Level::Max(a, b) | Level::IMax(a, b) => &[*a, *b],
        };
        for l in ls.iter().copied() {
            *levels.get_mut(l).filter(|_| l < i)? = true;
        }
    }
    Some((levels, exprs))
}

/// The key of the type, computed from the entries it reaches. Others, such as the rest of an
/// export, are not part of it and are skipped.
fn keys(t: &ElaboratedType) -> Option<Key> {
    let (live_levels, live_exprs) = reachable(t)?;
    let mut levels: Vec<Key> = Vec::with_capacity(t.levels.len());
    for (i, level) in t.levels.iter().enumerate() {
        if !live_levels[i] {
            levels.push([0; 32]);
            continue;
        }
        let before = |i: &usize| levels.get(*i).map(key_value);
        let k = match level {
            Level::Zero => node(alloc::vec![text("zero")]),
            Level::Succ(l) => node(alloc::vec![text("succ"), before(l)?]),
            Level::Max(a, b) => node(alloc::vec![text("max"), before(a)?, before(b)?]),
            Level::IMax(a, b) => node(alloc::vec![text("imax"), before(a)?, before(b)?]),
            Level::Param(n) => {
                let i = t.level_params.iter().position(|p| p == n)?;
                node(alloc::vec![text("param"), Value::Uint(i as u64)])
            }
        };
        levels.push(k);
    }
    let level_keys = |us: &[usize]| -> Option<Value> {
        us.iter()
            .map(|u| levels.get(*u).map(key_value))
            .collect::<Option<Vec<_>>>()
            .map(Value::Array)
    };
    let constant = |n: &Name, us: &[usize]| -> Option<Key> {
        Some(node(alloc::vec![
            text("const"),
            name_value(n),
            level_keys(us)?
        ]))
    };
    let false_key = constant(&name(&["False"]), &[])?;
    let mut exprs: Vec<Key> = Vec::with_capacity(t.exprs.len());
    for (i, expr) in t.exprs.iter().enumerate() {
        if !live_exprs[i] {
            exprs.push([0; 32]);
            continue;
        }
        let before = |j: &usize| (*j < i).then(|| exprs[*j]);
        let k = match expr {
            Expr::BVar(n) => node(alloc::vec![text("bvar"), Value::Uint(*n)]),
            Expr::Sort(l) => node(alloc::vec![text("sort"), key_value(levels.get(*l)?)]),
            Expr::Const(n, us) => constant(n, us)?,
            Expr::App(f, a) => {
                let (f, a) = (before(f)?, before(a)?);
                application(t, i, &exprs, &constant, false_key)?
                    .unwrap_or_else(|| node(alloc::vec![text("app"), key_value(&f), key_value(&a)]))
            }
            Expr::ForallE(ty, body) => node(alloc::vec![
                text("forall"),
                key_value(&before(ty)?),
                key_value(&before(body)?)
            ]),
            Expr::Lam(ty, body) => node(alloc::vec![
                text("lam"),
                key_value(&before(ty)?),
                key_value(&before(body)?)
            ]),
            Expr::LetE(ty, value, body) => node(alloc::vec![
                text("let"),
                key_value(&before(ty)?),
                key_value(&before(value)?),
                key_value(&before(body)?)
            ]),
            Expr::Nat(n) if is_decimal(n) => node(alloc::vec![text("nat"), text(n)]),
            Expr::Nat(_) => return None,
            Expr::Str(s) => node(alloc::vec![text("str"), text(s)]),
            Expr::Proj(n, idx, e) => node(alloc::vec![
                text("proj"),
                name_value(n),
                Value::Uint(*idx),
                key_value(&before(e)?)
            ]),
            Expr::MData(e) => before(e)?,
        };
        exprs.push(k);
    }
    exprs.last().copied()
}

/// The key of the application at `i` if it applies `Not`, `Ne`, `GT.gt` or `GE.ge` to all its
/// arguments, which are unfolded; `None` inside if it is an application of anything else.
fn application(
    t: &ElaboratedType,
    i: usize,
    exprs: &[Key],
    constant: &dyn Fn(&Name, &[usize]) -> Option<Key>,
    false_key: Key,
) -> Option<Option<Key>> {
    let mut args: Vec<Key> = Vec::new();
    let mut head = i;
    while let Expr::App(f, a) = &t.exprs[head] {
        args.push(*exprs.get(*a)?);
        head = *f;
        if head >= i {
            return None;
        }
    }
    args.reverse();
    let Expr::Const(n, us) = &t.exprs[head] else {
        return Some(None);
    };
    let applied = |f: Key, args: &[Key]| {
        args.iter().fold(f, |f, a| {
            node(alloc::vec![text("app"), key_value(&f), key_value(a)])
        })
    };
    let arrow = |from: Key| {
        node(alloc::vec![
            text("forall"),
            key_value(&from),
            key_value(&false_key)
        ])
    };
    let is = |parts: &[&str], levels: usize, arity: usize| {
        *n == name(parts) && us.len() == levels && args.len() == arity
    };
    Some(if is(&["Not"], 0, 1) {
        Some(arrow(args[0]))
    } else if is(&["Ne"], 1, 3) {
        Some(arrow(applied(constant(&name(&["Eq"]), us)?, &args)))
    } else if is(&["GT", "gt"], 1, 4) {
        let lt = constant(&name(&["LT", "lt"]), us)?;
        Some(applied(lt, &[args[0], args[1], args[3], args[2]]))
    } else if is(&["GE", "ge"], 1, 4) {
        let le = constant(&name(&["LE", "le"]), us)?;
        Some(applied(le, &[args[0], args[1], args[3], args[2]]))
    } else {
        None
    })
}
