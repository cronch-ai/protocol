//! Translation (spec/languages/lean4.md, "Translation"): the declarations of an export that
//! lean4export (<https://github.com/leanprover/lean4export>) wrote, as kernel-form objects.

use super::builtins::{bytes_names, names, text_names, Builtin};
use super::fields::{Holds, FIELDS};
use super::json::{self, Json};
use super::kernel::{
    shape, Constructor, Expr, Fact, Facts, Flags, Hints, InductiveType, Item, Kernel, Level,
    QuotConstant, Recursor, Ref, Rule, TableBuilder,
};
use super::{Family, Name, NamePart};
use crate::error::Error;
use crate::hash::Hash;
use crate::object::{Construction, Definition, Goal, Language, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

#[derive(Debug, Clone, PartialEq, Eq)]
enum XLevel {
    Zero,
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum XExpr {
    BVar(u64),
    Sort(u64),
    Const(u64, Vec<u64>),
    App(u64, u64),
    Lam(u64, u64),
    Forall(u64, u64),
    Let(u64, u64, u64),
    Nat(String),
    Str(String),
    Bytes(Vec<u8>),
    Proj(u64, u64, u64),
    MData(u64),
    /// A `sorry` made a hole: the goal at this position of the holes being made, applied to the
    /// universe parameters (name ids) that its statement uses.
    Hole(usize),
}

/// What an export numbers, by id. lean4export numbers from 0 without gaps, so an id is a position
/// in `dense`; an id that comes out of that order is in `rest`.
#[derive(Debug)]
struct Ids<T> {
    dense: Vec<T>,
    rest: BTreeMap<u64, T>,
}

impl<T> Default for Ids<T> {
    fn default() -> Ids<T> {
        Ids {
            dense: Vec::new(),
            rest: BTreeMap::new(),
        }
    }
}

impl<T> Ids<T> {
    fn insert(&mut self, id: u64, v: T) {
        let i = usize::try_from(id).unwrap_or(usize::MAX);
        if i < self.dense.len() {
            self.dense[i] = v;
        } else if i == self.dense.len() {
            self.rest.remove(&id);
            self.dense.push(v);
        } else {
            self.rest.insert(id, v);
        }
    }

    fn get(&self, id: &u64) -> Option<&T> {
        usize::try_from(*id)
            .ok()
            .and_then(|i| self.dense.get(i))
            .or_else(|| self.rest.get(id))
    }

    /// The id after the last.
    fn next(&self) -> u64 {
        self.rest
            .last_key_value()
            .map_or(0, |(k, _)| k + 1)
            .max(self.dense.len() as u64)
    }

    fn iter(&self) -> impl Iterator<Item = (u64, &T)> {
        let dense = self.dense.iter().enumerate().map(|(i, v)| (i as u64, v));
        dense.chain(self.rest.iter().map(|(k, v)| (*k, v)))
    }
}

/// An export's names, levels, expressions and declarations.
#[derive(Debug, Default)]
pub struct Export {
    names: Ids<Name>,
    levels: Ids<XLevel>,
    exprs: Ids<XExpr>,
    /// The `let`s that Lean marks `nondep`, its `have`s (kept only by `--export-mdata`).
    haves: BTreeSet<u64>,
    /// By position in `exprs`: whether the expression reaches no `sorryAx`. False also when that
    /// isn't known: then `Holes` looks.
    sorry_free: Vec<bool>,
    decls: Vec<Json>,
    /// Its format version, and the family that its declarations are in by it.
    format: String,
    family: Family,
    /// What a number holds in a field besides those of `FIELDS`.
    fields: BTreeMap<String, Holds>,
}

fn bad(what: &'static str) -> Error {
    Error::Invalid(what)
}

fn num(j: Option<&Json>) -> Result<u64, Error> {
    j.and_then(Json::num)
        .ok_or(bad("an export line without a number it needs"))
}

/// The bytes that lowercase hex digits, two for each, give.
fn unhex(s: &str) -> Option<Vec<u8>> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    s.as_bytes()
        .chunks(2)
        .map(|pair| match pair {
            [a, b] => Some(digit(*a)? * 16 + digit(*b)?),
            _ => None,
        })
        .collect()
}

/// Refuses an object with a field that `known` doesn't list: ignoring one could make two
/// declarations that differ only in it one object.
fn only(j: &Json, known: &[&str]) -> Result<(), Error> {
    let fields = j
        .entries()
        .ok_or(bad("an export line without the fields it needs"))?;
    if fields.iter().all(|(k, _)| known.contains(&k.as_str())) {
        Ok(())
    } else {
        Err(bad(
            "an export with a field its format version doesn't have",
        ))
    }
}

/// A declaration's line has one kind, and only the fields that `lean4export` writes for it or, in
/// the family with facts, fields that can be facts.
fn only_declaration(j: &Json, family: Family) -> Result<(), Error> {
    let [(kind, v)] = j.entries().ok_or(bad("a declaration of no kind"))? else {
        return Err(bad("a declaration of more than one kind"));
    };
    let record = |record: &str, v: &Json| match (family, record) {
        (Family::Facts, _) => Ok(()),
        (Family::Fixed, "types") => {
            let mut known = shape(record).to_vec();
            known.extend(["isRec", "isReflexive"]);
            only(v, &known)
        }
        (Family::Fixed, _) => only(v, shape(record)),
    };
    match kind.as_str() {
        "axiom" | "def" | "opaque" | "quot" => record(kind, v),
        // A theorem is two objects, a goal and a construction, and neither has facts.
        "thm" => only(v, &["all", "levelParams", "name", "type", "value"]),
        "inductive" => {
            only(v, &["ctors", "recs", "types"])?;
            for kind in ["types", "ctors", "recs"] {
                for member in list(v, kind)? {
                    record(kind, member)?;
                    if kind == "recs" {
                        for rule in list(member, "rules")? {
                            only(rule, &["ctor", "nfields", "rhs"])?;
                        }
                    }
                }
            }
            Ok(())
        }
        _ => Err(bad("a declaration of a kind lean4export doesn't write")),
    }
}

/// The one entry of a name's, level's or expression's line besides its number, under `id`.
fn only_item<'a>(j: &'a Json, id: &str) -> Result<(&'a str, &'a Json), Error> {
    match j.entries() {
        Some([(a, v), (b, _)]) if b == id => Ok((a, v)),
        Some([(a, _), (b, v)]) if a == id => Ok((b, v)),
        _ => Err(bad("an export line that isn't one item and its number")),
    }
}

impl Export {
    pub fn parse(ndjson: &str) -> Result<Export, Error> {
        Export::parse_with(ndjson, BTreeMap::new())
    }

    /// `parse`, where `fields` says what numbers hold in fields that `FIELDS` doesn't have: as
    /// a table with a later release's fields would.
    pub fn parse_with(ndjson: &str, fields: BTreeMap<String, Holds>) -> Result<Export, Error> {
        let mut x = Export {
            fields,
            ..Export::default()
        };
        x.names.insert(0, Vec::new());
        x.levels.insert(0, XLevel::Zero);
        let mut lines = ndjson
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| json::parse(l).ok_or(bad("an export line that isn't JSON")));
        let meta = lines.next().ok_or(bad("an export of no lines"))??;
        let version = meta
            .get("meta")
            .and_then(|m| m.get("format"))
            .and_then(|f| f.get("version"))
            .and_then(Json::str);
        x.format = version.unwrap_or_default().into();
        x.family = version.and_then(Family::of_format).ok_or(bad(
            "an export whose format version isn't 3.1.0, 3.2.0 or a later 3.x",
        ))?;
        for j in lines {
            let j = j?;
            if let Some(k) = j.get("in") {
                only_item(&j, "in")?;
                let (pre, part) = if let Some(s) = j.get("str") {
                    only(s, &["pre", "str"])?;
                    let text = s.get("str").and_then(Json::str).ok_or(bad("a name part"))?;
                    (num(s.get("pre"))?, NamePart::Str(text.into()))
                } else if let Some(n) = j.get("num") {
                    only(n, &["i", "pre"])?;
                    (num(n.get("pre"))?, NamePart::Num(num(n.get("i"))?))
                } else {
                    return Err(bad("a name of neither kind"));
                };
                let mut name = x
                    .names
                    .get(&pre)
                    .cloned()
                    .ok_or(bad("a name before its prefix"))?;
                name.push(part);
                x.names.insert(num(Some(k))?, name);
            } else if let Some(k) = j.get("il") {
                only_item(&j, "il")?;
                let pair = |v: Option<&Json>| -> Result<(u64, u64), Error> {
                    match v.and_then(Json::arr) {
                        Some([a, b]) => Ok((num(Some(a))?, num(Some(b))?)),
                        _ => Err(bad("a level pair")),
                    }
                };
                let l = if let Some(s) = j.get("succ") {
                    XLevel::Succ(num(Some(s))?)
                } else if j.get("max").is_some() {
                    let (a, b) = pair(j.get("max"))?;
                    XLevel::Max(a, b)
                } else if j.get("imax").is_some() {
                    let (a, b) = pair(j.get("imax"))?;
                    XLevel::IMax(a, b)
                } else {
                    XLevel::Param(num(j.get("param"))?)
                };
                x.levels.insert(num(Some(k))?, l);
            } else if let Some(k) = j.get("ie") {
                let (kind, v) = only_item(&j, "ie")?;
                match kind {
                    "const" => only(v, &["name", "us"])?,
                    "app" => only(v, &["arg", "fn"])?,
                    "lam" | "forallE" => only(v, &["binderInfo", "body", "name", "type"])?,
                    "letE" => only(v, &["body", "name", "nondep", "type", "value"])?,
                    "proj" => only(v, &["idx", "struct", "typeName"])?,
                    "mdata" => only(v, &["data", "expr"])?,
                    _ => {}
                }
                let f = |key: &str| num(v.get(key));
                let e = match kind {
                    "bvar" => XExpr::BVar(num(Some(v))?),
                    "sort" => XExpr::Sort(num(Some(v))?),
                    "const" => XExpr::Const(
                        f("name")?,
                        v.get("us")
                            .and_then(Json::arr)
                            .ok_or(bad("a constant without levels"))?
                            .iter()
                            .map(|u| num(Some(u)))
                            .collect::<Result<_, _>>()?,
                    ),
                    "app" => XExpr::App(f("fn")?, f("arg")?),
                    "lam" => XExpr::Lam(f("type")?, f("body")?),
                    "forallE" => XExpr::Forall(f("type")?, f("body")?),
                    "letE" => XExpr::Let(f("type")?, f("value")?, f("body")?),
                    "natVal" => XExpr::Nat(v.str().ok_or(bad("a literal"))?.into()),
                    "strVal" => XExpr::Str(v.str().ok_or(bad("a literal"))?.into()),
                    "byteArrayVal" if x.family == Family::Facts => {
                        XExpr::Bytes(v.str().and_then(unhex).ok_or(bad("a literal"))?)
                    }
                    "proj" => XExpr::Proj(f("typeName")?, f("idx")?, f("struct")?),
                    "mdata" => XExpr::MData(f("expr")?),
                    _ => return Err(bad("an expression of a kind lean4export doesn't write")),
                };
                if kind == "letE" && v.get("nondep").and_then(Json::bool) == Some(true) {
                    x.haves.insert(num(Some(k))?);
                }
                x.exprs.insert(num(Some(k))?, e);
            } else {
                only_declaration(&j, x.family)?;
                x.decls.push(j);
            }
        }
        x.sorry_free = x.find_sorry_free();
        Ok(x)
    }

    /// Each expression comes after the ones it is made of, so one pass finds them all.
    fn find_sorry_free(&self) -> Vec<bool> {
        let sorry = [NamePart::Str("sorryAx".into())];
        let sorry: BTreeSet<u64> = self
            .names
            .iter()
            .filter(|(_, n)| n[..] == sorry)
            .map(|(i, _)| i)
            .collect();
        let mut free: Vec<bool> = Vec::with_capacity(self.exprs.dense.len());
        for e in &self.exprs.dense {
            let is = |i: &u64| free.get(*i as usize) == Some(&true);
            let f = match e {
                XExpr::Const(n, _) => self.names.get(n).is_some() && !sorry.contains(n),
                XExpr::App(a, b) | XExpr::Lam(a, b) | XExpr::Forall(a, b) => is(a) && is(b),
                XExpr::Let(a, b, c) => is(a) && is(b) && is(c),
                XExpr::Proj(_, _, s) | XExpr::MData(s) => is(s),
                XExpr::BVar(_)
                | XExpr::Sort(_)
                | XExpr::Nat(_)
                | XExpr::Str(_)
                | XExpr::Bytes(_) => true,
                XExpr::Hole(_) => false,
            };
            free.push(f);
        }
        free
    }

    pub fn family(&self) -> Family {
        self.family
    }

    /// The fields of a record that its form has no place for, by name.
    fn stated<'a>(&self, record: &str, v: &'a Json) -> Result<BTreeMap<&'a str, &'a Json>, Error> {
        let mut out = BTreeMap::new();
        if self.family == Family::Facts {
            for (k, v) in v.entries().ok_or(bad("a declaration without fields"))? {
                if !shape(record).contains(&k.as_str()) && out.insert(k.as_str(), v).is_some() {
                    return Err(bad("a declaration that gives a field twice"));
                }
            }
        }
        Ok(out)
    }

    /// What a number in the field `path` holds. Lean's own structures say, and nothing else: a
    /// count and the number of a name look the same in an export.
    fn holds(&self, path: &str) -> Result<Holds, Error> {
        FIELDS
            .iter()
            .find(|(p, _)| *p == path)
            .map(|(_, h)| *h)
            .or_else(|| self.fields.get(path).copied())
            .filter(|h| *h != Holds::Other)
            .ok_or(bad(
                "a number in a field that the table of fields doesn't have",
            ))
    }

    /// Adds the expressions and the names of the constants that a fact refers to.
    fn uses(
        &self,
        path: &str,
        v: &Json,
        roots: &mut Vec<u64>,
        names: &mut Vec<Name>,
    ) -> Result<(), Error> {
        match v {
            Json::Bool(_) | Json::Str(_) => {}
            Json::Null => return Err(bad("a fact that is null")),
            Json::Num(n) => match self.holds(path)? {
                Holds::Expr => roots.push(*n),
                Holds::Name => names.push(self.name(*n)?.clone()),
                _ => {}
            },
            Json::Arr(vs) => {
                for v in vs {
                    self.uses(path, v, roots, names)?;
                }
            }
            Json::Obj(vs) => {
                for (k, v) in vs {
                    self.uses(&format!("{path}.{k}"), v, roots, names)?;
                }
            }
        }
        Ok(())
    }

    fn name(&self, id: u64) -> Result<&Name, Error> {
        self.names
            .get(&id)
            .ok_or(bad("a reference to a name the export doesn't have"))
    }
}

/// What translating an export makes: its objects, and the reference of each constant that was
/// translated. Theorems are referred to as lemmas.
#[derive(Debug, Default, Clone)]
pub struct Translation {
    pub objects: BTreeMap<Hash, Object>,
    pub refs: BTreeMap<Name, Ref>,
    /// The constants that have no translation: partial or unsafe, or referring to one.
    pub untranslated: BTreeSet<Name>,
}

struct Group<'a> {
    decls: Vec<&'a Json>,
    names: Vec<Name>,
    roots: Vec<u64>,
    /// Names that the declarations name besides in expressions: recursor rules' constructors, and
    /// those that are facts.
    extra: Vec<Name>,
}

fn kind_of(d: &Json) -> Option<(&str, &Json)> {
    d.entries()?.first().map(|(k, v)| (k.as_str(), v))
}

fn list<'a>(v: &'a Json, key: &str) -> Result<&'a [Json], Error> {
    v.get(key)
        .and_then(Json::arr)
        .ok_or(bad("a declaration without a list it needs"))
}

/// The records of a declaration's line that can state facts, each with its kind.
fn records<'a>(kind: &'a str, v: &'a Json) -> Result<Vec<(&'a str, &'a Json)>, Error> {
    match kind {
        "thm" => Ok(vec![]),
        "inductive" => {
            let mut out = Vec::new();
            for kind in ["types", "ctors", "recs"] {
                out.extend(list(v, kind)?.iter().map(|m| (kind, m)));
            }
            Ok(out)
        }
        _ => Ok(vec![(kind, v)]),
    }
}

pub fn translate(x: &Export, language: &Hash, builtins: &[Builtin]) -> Result<Translation, Error> {
    translate_with(x, language, builtins, &BTreeMap::new())
}

/// Translates an export in which the constants of `fixed` are already objects, with these
/// references, and are not translated again.
pub fn translate_with(
    x: &Export,
    language: &Hash,
    builtins: &[Builtin],
    fixed: &BTreeMap<Name, Ref>,
) -> Result<Translation, Error> {
    translate_only(x, &Groups::of(x)?, language, builtins, fixed, None)
}

/// The constants that the export declares.
pub fn declared(x: &Export) -> Result<BTreeSet<Name>, Error> {
    let mut out = BTreeSet::new();
    for d in &x.decls {
        let (kind, v) = kind_of(d).ok_or(bad("a declaration of no kind"))?;
        if kind == "inductive" {
            for key in ["types", "ctors", "recs"] {
                for t in list(v, key)? {
                    out.insert(x.name(num(t.get("name"))?)?.clone());
                }
            }
        } else {
            out.insert(x.name(num(v.get("name"))?)?.clone());
        }
    }
    Ok(out)
}

/// The language of an export and its translation (spec/languages/lean4.md, "Translation"). The
/// built-ins come from `fixed` if it has a reference for each, as the summary of the library that
/// declares them gives; otherwise the export declares every one of them, and they and the
/// declarations they use are translated in the base language first. Each built-in's reference
/// makes the table, and the table the language. The family, the base language and the language
/// are among the objects made only when the export declares the built-ins.
pub fn translate_language(
    x: &Export,
    fixed: &BTreeMap<Name, Ref>,
) -> Result<(Language, Translation), Error> {
    let built_ins = names(&x.format);
    let names: Vec<Name> = built_ins.iter().map(|(n, _)| builtin_name(n)).collect();
    let table_from = |refs: &BTreeMap<Name, Ref>| -> Option<Vec<Builtin>> {
        built_ins
            .iter()
            .zip(&names)
            .map(|((n, role), name)| {
                Some(Builtin {
                    name: (*n).into(),
                    role: *role,
                    reference: *refs.get(name)?,
                })
            })
            .collect()
    };
    if let Some(table) = table_from(fixed) {
        let l = super::language(x.family, &table);
        let h = Object::Language(l.clone()).content_hash();
        // The language and its family are the summary's, as the built-ins are.
        return Ok((l, translate_with(x, &h, &table, fixed)?));
    }
    let own = declared(x)?;
    if !names.iter().all(|n| own.contains(n)) {
        return Err(bad(
            "an export that declares not every built-in, without a summary that has them",
        ));
    }
    let base = super::base(x.family);
    let base_hash = Object::Language(base.clone()).content_hash();
    let groups = Groups::of(x)?;
    let first = translate_only(x, &groups, &base_hash, &[], fixed, Some(&names))?;
    let table = table_from(&first.refs).ok_or(bad(
        "a built-in that has no translation in the base language",
    ))?;
    let l = super::language(x.family, &table);
    let h = Object::Language(l.clone()).content_hash();
    let mut both = fixed.clone();
    both.extend(first.refs.iter().map(|(n, r)| (n.clone(), *r)));
    let mut t = translate_only(x, &groups, &h, &table, &both, None)?;
    t.objects.extend(first.objects);
    t.refs.extend(first.refs);
    t.untranslated.extend(first.untranslated);
    t.objects.insert(base_hash, Object::Language(base));
    t.objects.insert(h, Object::Language(l.clone()));
    with_family(&mut t, x.family);
    Ok((l, t))
}

fn with_family(t: &mut Translation, family: Family) {
    let f = Object::LanguageFamily(family.object());
    t.objects.insert(f.content_hash(), f);
}

/// An export's declarations in groups that are translated together, and what each group uses.
struct Groups<'a> {
    groups: Vec<Group<'a>>,
    owner: BTreeMap<Name, usize>,
    uses: Vec<BTreeSet<usize>>,
    /// Each group after the groups it uses.
    order: Vec<usize>,
}

impl<'a> Groups<'a> {
    fn of(x: &'a Export) -> Result<Groups<'a>, Error> {
        let mut groups: Vec<Group> = Vec::new();
        let mut quot = Group {
            decls: vec![],
            names: vec![],
            roots: vec![],
            extra: vec![],
        };
        for d in &x.decls {
            let (kind, v) = kind_of(d).ok_or(bad("a declaration of no kind"))?;
            let mut g = Group {
                decls: vec![d],
                names: vec![],
                roots: vec![],
                extra: vec![],
            };
            if kind == "inductive" {
                for t in list(v, "types")? {
                    g.names.push(x.name(num(t.get("name"))?)?.clone());
                    g.roots.push(num(t.get("type"))?);
                }
                for c in list(v, "ctors")? {
                    g.names.push(x.name(num(c.get("name"))?)?.clone());
                    g.roots.push(num(c.get("type"))?);
                }
                for r in list(v, "recs")? {
                    g.names.push(x.name(num(r.get("name"))?)?.clone());
                    g.roots.push(num(r.get("type"))?);
                    for rule in list(r, "rules")? {
                        g.roots.push(num(rule.get("rhs"))?);
                        g.extra.push(x.name(num(rule.get("ctor"))?)?.clone());
                    }
                }
            } else {
                g.names.push(x.name(num(v.get("name"))?)?.clone());
                g.roots.push(num(v.get("type"))?);
                if let Some(val) = v.get("value") {
                    g.roots.push(num(Some(val))?);
                }
            }
            for (record, v) in records(kind, v)? {
                for (field, v) in x.stated(record, v)? {
                    x.uses(&format!("{record}.{field}"), v, &mut g.roots, &mut g.extra)?;
                }
            }
            if kind == "quot" {
                quot.decls.extend(g.decls);
                quot.names.extend(g.names);
                quot.roots.extend(g.roots);
                quot.extra.extend(g.extra);
            } else {
                groups.push(g);
            }
        }
        if !quot.decls.is_empty() {
            groups.push(quot);
        }

        // Each group after the groups it uses.
        let mut owner: BTreeMap<Name, usize> = BTreeMap::new();
        for (i, g) in groups.iter().enumerate() {
            for n in &g.names {
                owner.insert(n.clone(), i);
            }
        }
        let mut constants = Constants::new(x, &owner);
        let uses: Vec<BTreeSet<usize>> = groups
            .iter()
            .enumerate()
            .map(|(i, g)| {
                let mut out = constants.groups(i, &g.roots)?;
                out.extend(g.extra.iter().filter_map(|n| owner.get(n)));
                out.remove(&i);
                Ok(out)
            })
            .collect::<Result<_, Error>>()?;
        let order = topological(&uses)?;
        Ok(Groups {
            groups,
            owner,
            uses,
            order,
        })
    }
}

/// The translation of `groups`: of only the declarations that `roots` need, if given.
fn translate_only(
    x: &Export,
    groups: &Groups,
    language: &Hash,
    builtins: &[Builtin],
    fixed: &BTreeMap<Name, Ref>,
    roots: Option<&[Name]>,
) -> Result<Translation, Error> {
    let builtin_refs = builtin_refs(builtins);
    let Groups {
        groups,
        owner,
        uses,
        order,
    } = groups;
    let mut order = order.clone();
    if let Some(roots) = roots {
        let mut needed = BTreeSet::new();
        let mut stack: Vec<usize> = roots.iter().filter_map(|n| owner.get(n).copied()).collect();
        while let Some(g) = stack.pop() {
            if needed.insert(g) {
                stack.extend(uses[g].iter().copied());
            }
        }
        order.retain(|g| needed.contains(g));
    }

    let mut t = Translation {
        refs: fixed.clone(),
        ..Translation::default()
    };
    for gi in order {
        let g = &groups[gi];
        if g.names.iter().any(|n| fixed.contains_key(n)) {
            continue;
        }
        let made = translate_group(x, g, language, &builtin_refs, &t.refs);
        match made {
            Ok(Some((objects, refs))) => {
                t.objects.extend(objects);
                t.refs.extend(refs);
            }
            Ok(None) => t.untranslated.extend(g.names.iter().cloned()),
            Err(e) => return Err(e),
        }
    }
    Ok(t)
}

/// The type of the declaration `name` of `x`, as a `lean4/expr` in which references to theorems
/// are lemmas: the elaborated type of a source-form goal, when `name` is the definition that
/// elaborating it adds. `t` is the translation of `x`.
pub fn declared_type(
    x: &Export,
    t: &Translation,
    builtins: &[Builtin],
    name: &Name,
) -> Result<Kernel, Error> {
    let builtin_refs = builtin_refs(builtins);
    let ctx = Ctx {
        x,
        own: BTreeMap::new(),
        builtins: &builtin_refs,
        refs: &t.refs,
        in_definition: false,
        extra: &BTreeMap::new(),
        holes: &[],
    };
    for d in &x.decls {
        let Some((kind, v)) = kind_of(d) else {
            continue;
        };
        if kind == "inductive" || x.name(num(v.get("name"))?)? != name {
            continue;
        }
        let ups = uparams(x, v)?;
        let mut b = TableBuilder::default();
        let root = num(v.get("type"))?;
        return match add(
            &ctx,
            &mut b,
            &ups,
            &mut BTreeMap::new(),
            &mut BTreeMap::new(),
            root,
        ) {
            Ok(_) => Ok(Kernel {
                table: b.finish(ups.len() as u64),
                item: Item::Expr,
                facts: None,
            }),
            Err(Fail::Missing) => Err(bad("a type that refers to a constant with no translation")),
            Err(Fail::Bad(e)) => Err(e),
        };
    }
    Err(bad("an export without the declaration"))
}

fn builtin_refs(builtins: &[Builtin]) -> BTreeMap<Name, Ref> {
    builtins
        .iter()
        .map(|b| {
            (
                b.name.split('.').map(|p| NamePart::Str(p.into())).collect(),
                b.reference,
            )
        })
        .collect()
}

/// Finds the groups that expressions use.
struct Constants<'a> {
    x: &'a Export,
    /// The group that declares each name, by the name's id.
    by_id: BTreeMap<u64, usize>,
    nat: Option<usize>,
    text: Vec<usize>,
    bytes: Vec<usize>,
    /// By position in the export's expressions: one more than the group that last reached it.
    seen: Vec<usize>,
    rest: BTreeSet<u64>,
}

impl<'a> Constants<'a> {
    fn new(x: &'a Export, owner: &BTreeMap<Name, usize>) -> Constants<'a> {
        let literal = |name: &str| owner.get(&builtin_name(name)).copied();
        Constants {
            x,
            by_id: x
                .names
                .iter()
                .filter_map(|(i, n)| Some((i, *owner.get(n)?)))
                .collect(),
            nat: literal("Nat"),
            text: text_names(x.family)
                .iter()
                .filter_map(|n| literal(n))
                .collect(),
            bytes: bytes_names(x.family)
                .iter()
                .filter_map(|n| literal(n))
                .collect(),
            seen: vec![0; x.exprs.dense.len()],
            rest: BTreeSet::new(),
        }
    }

    /// The groups declaring the constants that the expressions reachable from `roots`, the
    /// expressions of `group`, name.
    fn groups(&mut self, group: usize, roots: &[u64]) -> Result<BTreeSet<usize>, Error> {
        let mut stack: Vec<u64> = roots.to_vec();
        let mut out = BTreeSet::new();
        self.rest.clear();
        while let Some(e) = stack.pop() {
            match usize::try_from(e).ok().and_then(|i| self.seen.get_mut(i)) {
                Some(s) if *s == group + 1 => continue,
                Some(s) => *s = group + 1,
                None if !self.rest.insert(e) => continue,
                None => {}
            }
            match self
                .x
                .exprs
                .get(&e)
                .ok_or(bad("a reference to an expression the export doesn't have"))?
            {
                XExpr::Const(n, _) => {
                    self.x.name(*n)?;
                    out.extend(self.by_id.get(n));
                }
                XExpr::Proj(n, _, s) => {
                    self.x.name(*n)?;
                    out.extend(self.by_id.get(n));
                    stack.push(*s);
                }
                XExpr::App(a, b) | XExpr::Lam(a, b) | XExpr::Forall(a, b) => stack.extend([*a, *b]),
                XExpr::Let(a, b, c) => stack.extend([*a, *b, *c]),
                XExpr::MData(a) => stack.push(*a),
                XExpr::Nat(_) => out.extend(self.nat),
                XExpr::Str(_) => out.extend(&self.text),
                XExpr::Bytes(_) => out.extend(&self.bytes),
                _ => {}
            }
        }
        Ok(out)
    }
}

/// The name of a built-in that a literal unfolds to.
fn builtin_name(name: &str) -> Name {
    name.split('.').map(|p| NamePart::Str(p.into())).collect()
}

fn topological(uses: &[BTreeSet<usize>]) -> Result<Vec<usize>, Error> {
    let mut state = vec![0u8; uses.len()];
    let mut out = Vec::with_capacity(uses.len());
    for start in 0..uses.len() {
        if state[start] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, Vec<usize>)> =
            vec![(start, uses[start].iter().copied().collect())];
        state[start] = 1;
        while let Some((g, mut rest)) = stack.pop() {
            match rest.pop() {
                Some(d) => {
                    stack.push((g, rest));
                    match state[d] {
                        0 => {
                            state[d] = 1;
                            stack.push((d, uses[d].iter().copied().collect()));
                        }
                        1 => return Err(bad("declarations that use one another in a cycle")),
                        _ => {}
                    }
                }
                None => {
                    state[g] = 2;
                    out.push(g);
                }
            }
        }
    }
    Ok(out)
}

type Made = Option<(Vec<(Hash, Object)>, Vec<(Name, Ref)>)>;

/// Unresolvable: a constant that has no translation, which makes this group have none.
struct Missing;

struct Ctx<'a> {
    x: &'a Export,
    own: BTreeMap<Name, u64>,
    builtins: &'a BTreeMap<Name, Ref>,
    refs: &'a BTreeMap<Name, Ref>,
    in_definition: bool,
    /// Expressions that the holes of a theorem's value add to the export's.
    extra: &'a BTreeMap<u64, XExpr>,
    /// The goal of each hole, and the universe parameters it takes.
    holes: &'a [(Hash, Vec<u64>)],
}

impl Ctx<'_> {
    fn expr(&self, e: u64) -> Result<&XExpr, Error> {
        self.extra
            .get(&e)
            .or_else(|| self.x.exprs.get(&e))
            .ok_or(bad("an expression the export doesn't have"))
    }

    fn built_ins(&self, names: &[&str]) -> Result<Vec<Ref>, Missing> {
        names
            .iter()
            .map(|n| self.resolve(&builtin_name(n)))
            .collect()
    }

    fn resolve(&self, n: &Name) -> Result<Ref, Missing> {
        if let Some(i) = self.own.get(n) {
            return Ok(Ref::Own(*i));
        }
        if let Some(r) = self.builtins.get(n) {
            return Ok(*r);
        }
        match self.refs.get(n) {
            // A theorem is cited by its goal; only a definition names its value.
            Some(Ref::Value(_, g)) if !self.in_definition => Ok(Ref::Goal(*g)),
            Some(r) => Ok(*r),
            None => Err(Missing),
        }
    }
}

enum Fail {
    Missing,
    Bad(Error),
}

impl From<Error> for Fail {
    fn from(e: Error) -> Fail {
        Fail::Bad(e)
    }
}

impl From<Missing> for Fail {
    fn from(_: Missing) -> Fail {
        Fail::Missing
    }
}

/// Adds the expressions that `root` reaches to `b`, with universe parameters `uparams`, and
/// returns its index; `memo` maps the export's expressions to the table's for these parameters.
fn add(
    ctx: &Ctx,
    b: &mut TableBuilder,
    uparams: &[Name],
    level_memo: &mut BTreeMap<u64, usize>,
    memo: &mut BTreeMap<u64, usize>,
    root: u64,
) -> Result<usize, Fail> {
    enum Visit {
        Enter(u64),
        Exit(u64),
    }
    let x = ctx.x;
    let mut stack = vec![Visit::Enter(root)];
    while let Some(v) = stack.pop() {
        match v {
            Visit::Enter(e) => {
                if memo.contains_key(&e) {
                    continue;
                }
                stack.push(Visit::Exit(e));
                let node = ctx.expr(e)?;
                let children: Vec<u64> = match node {
                    XExpr::App(a, c) | XExpr::Lam(a, c) | XExpr::Forall(a, c) => vec![*a, *c],
                    XExpr::Let(a, c, d) => vec![*a, *c, *d],
                    XExpr::Proj(_, _, s) | XExpr::MData(s) => vec![*s],
                    _ => vec![],
                };
                stack.extend(children.into_iter().rev().map(Visit::Enter));
            }
            Visit::Exit(e) => {
                if memo.contains_key(&e) {
                    continue;
                }
                let node = ctx.expr(e)?;
                let at = |memo: &BTreeMap<u64, usize>, c: &u64| -> Result<usize, Error> {
                    memo.get(c)
                        .copied()
                        .ok_or(bad("an expression that refers to a later one"))
                };
                let made = match node {
                    XExpr::MData(s) => {
                        let i = at(memo, s)?;
                        memo.insert(e, i);
                        continue;
                    }
                    XExpr::BVar(n) => Expr::BVar(*n),
                    XExpr::Sort(l) => Expr::Sort(level(ctx, b, uparams, level_memo, *l)?),
                    XExpr::Const(n, ls) => {
                        let r = ctx.resolve(x.name(*n)?)?;
                        let ls = ls
                            .iter()
                            .map(|l| level(ctx, b, uparams, level_memo, *l))
                            .collect::<Result<_, _>>()?;
                        Expr::Const(r, ls)
                    }
                    XExpr::App(f, a) => Expr::App(at(memo, f)?, at(memo, a)?),
                    XExpr::Lam(t, c) => Expr::Lam(at(memo, t)?, at(memo, c)?),
                    XExpr::Forall(t, c) => Expr::Forall(at(memo, t)?, at(memo, c)?),
                    XExpr::Let(t, v, c) => Expr::Let(at(memo, t)?, at(memo, v)?, at(memo, c)?),
                    XExpr::Nat(n) => Expr::Nat(n.clone(), ctx.resolve(&builtin_name("Nat"))?),
                    XExpr::Str(s) => Expr::Str(s.clone(), ctx.built_ins(text_names(x.family))?),
                    XExpr::Bytes(b) => {
                        Expr::Bytes(b.clone(), ctx.built_ins(bytes_names(x.family))?)
                    }
                    XExpr::Proj(n, i, s) => Expr::Proj(ctx.resolve(x.name(*n)?)?, *i, at(memo, s)?),
                    XExpr::Hole(k) => {
                        let (g, ups) = ctx.holes.get(*k).ok_or(bad("a hole that isn't made"))?;
                        let mut ls = Vec::new();
                        for u in ups {
                            let name = x.name(*u)?;
                            let p = uparams
                                .iter()
                                .position(|v| v == name)
                                .ok_or(bad("a universe parameter the declaration doesn't have"))?;
                            ls.push(b.level(Level::Param(p as u64)));
                        }
                        Expr::Const(Ref::Goal(*g), ls)
                    }
                };
                let i = b.expr(made);
                memo.insert(e, i);
            }
        }
    }
    Ok(memo.get(&root).copied().unwrap_or_default())
}

fn level(
    ctx: &Ctx,
    b: &mut TableBuilder,
    uparams: &[Name],
    memo: &mut BTreeMap<u64, usize>,
    root: u64,
) -> Result<usize, Error> {
    let mut stack = vec![(root, false)];
    while let Some((l, done)) = stack.pop() {
        if memo.contains_key(&l) {
            continue;
        }
        let node = ctx
            .x
            .levels
            .get(&l)
            .ok_or(bad("a level the export doesn't have"))?;
        let children: Vec<u64> = match node {
            XLevel::Succ(a) => vec![*a],
            XLevel::Max(a, c) | XLevel::IMax(a, c) => vec![*a, *c],
            _ => vec![],
        };
        if !done {
            stack.push((l, true));
            stack.extend(children.into_iter().rev().map(|c| (c, false)));
            continue;
        }
        let at = |c: &u64| {
            memo.get(c)
                .copied()
                .ok_or(bad("a level that refers to a later one"))
        };
        let made = match node {
            XLevel::Zero => Level::Zero,
            XLevel::Succ(a) => Level::Succ(at(a)?),
            XLevel::Max(a, c) => Level::Max(at(a)?, at(c)?),
            XLevel::IMax(a, c) => Level::IMax(at(a)?, at(c)?),
            XLevel::Param(n) => {
                let name = ctx.x.name(*n)?;
                let p = uparams
                    .iter()
                    .position(|u| u == name)
                    .ok_or(bad("a universe parameter the declaration doesn't have"))?;
                Level::Param(p as u64)
            }
        };
        let i = b.level(made);
        memo.insert(l, i);
    }
    memo.get(&root).copied().ok_or(bad("a level"))
}

/// The facts of a definition's constants, given the kind and the record of each, in order; none
/// in the family without them. Their expressions go in `b`, after every other.
fn facts(
    ctx: &Ctx,
    b: &mut TableBuilder,
    constants: &[(&str, &Json)],
) -> Result<Option<Vec<Facts>>, Fail> {
    if ctx.x.family == Family::Fixed {
        return Ok(None);
    }
    let mut out = Vec::new();
    for (record, v) in constants {
        let mut to = FactTable {
            ctx,
            b: &mut *b,
            uparams: &uparams(ctx.x, v)?,
            levels: BTreeMap::new(),
            exprs: BTreeMap::new(),
        };
        out.push(
            ctx.x
                .stated(record, v)?
                .into_iter()
                .map(|(field, v)| {
                    Ok((
                        String::from(field),
                        to.fact(&format!("{record}.{field}"), v)?,
                    ))
                })
                .collect::<Result<_, Fail>>()?,
        );
    }
    Ok(Some(out))
}

/// Where the facts of one constant go.
struct FactTable<'a, 'b> {
    ctx: &'a Ctx<'a>,
    b: &'b mut TableBuilder,
    uparams: &'a [Name],
    levels: BTreeMap<u64, usize>,
    exprs: BTreeMap<u64, usize>,
}

impl FactTable<'_, '_> {
    fn fact(&mut self, path: &str, v: &Json) -> Result<Fact, Fail> {
        let x = self.ctx.x;
        Ok(match v {
            Json::Bool(b) => Fact::Bool(*b),
            Json::Str(s) => Fact::Text(s.clone()),
            Json::Null => return Err(bad("a fact that is null").into()),
            Json::Num(n) => match x.holds(path)? {
                Holds::Nat | Holds::Other => Fact::Nat(*n),
                Holds::Name => Fact::Name(self.ctx.resolve(x.name(*n)?)?),
                Holds::Level => {
                    let l = level(self.ctx, self.b, self.uparams, &mut self.levels, *n)?;
                    Fact::Level(self.b.expr(Expr::Sort(l)))
                }
                Holds::Expr => Fact::Expr(add(
                    self.ctx,
                    self.b,
                    self.uparams,
                    &mut self.levels,
                    &mut self.exprs,
                    *n,
                )?),
            },
            Json::Arr(vs) => Fact::List(
                vs.iter()
                    .map(|v| self.fact(path, v))
                    .collect::<Result<_, _>>()?,
            ),
            Json::Obj(vs) => {
                let sorted: BTreeMap<&str, &Json> =
                    vs.iter().map(|(k, v)| (k.as_str(), v)).collect();
                if sorted.len() != vs.len() {
                    return Err(bad("a declaration that gives a field twice").into());
                }
                Fact::Map(
                    sorted
                        .into_iter()
                        .map(|(k, v)| Ok((String::from(k), self.fact(&format!("{path}.{k}"), v)?)))
                        .collect::<Result<_, Fail>>()?,
                )
            }
        })
    }
}

fn uparams(x: &Export, v: &Json) -> Result<Vec<Name>, Error> {
    list(v, "levelParams")?
        .iter()
        .map(|n| x.name(num(Some(n))?).cloned())
        .collect()
}

fn translate_group(
    x: &Export,
    g: &Group,
    language: &Hash,
    builtins: &BTreeMap<Name, Ref>,
    refs: &BTreeMap<Name, Ref>,
) -> Result<Made, Error> {
    match make(x, g, language, builtins, refs) {
        Ok(m) => Ok(m),
        Err(Fail::Missing) => Ok(None),
        Err(Fail::Bad(e)) => Err(e),
    }
}

fn definition(language: &Hash, k: &Kernel) -> (Hash, Object) {
    let d = Object::Definition(Definition {
        language: *language,
        body: k.to_value(),
    });
    (d.content_hash(), d)
}

fn make(
    x: &Export,
    g: &Group,
    language: &Hash,
    builtins: &BTreeMap<Name, Ref>,
    refs: &BTreeMap<Name, Ref>,
) -> Result<Made, Fail> {
    let no_extra = BTreeMap::new();
    let mut ctx = Ctx {
        x,
        own: BTreeMap::new(),
        builtins,
        refs,
        in_definition: true,
        extra: &no_extra,
        holes: &[],
    };
    let first = g.decls.first().ok_or(bad("an empty group"))?;
    let (kind, v) = kind_of(first).ok_or(bad("a declaration of no kind"))?;
    let unsafe_ = v.get("isUnsafe").and_then(Json::bool) == Some(true)
        || v.get("safety").is_some_and(|s| s.str() != Some("safe"));
    if unsafe_ {
        return Ok(None);
    }
    let name = |v: &Json| -> Result<Name, Error> { x.name(num(v.get("name"))?).cloned() };
    match kind {
        "thm" => {
            ctx.in_definition = false;
            let ups = uparams(x, v)?;
            let up_ids: Vec<u64> = list(v, "levelParams")?
                .iter()
                .map(|u| num(Some(u)))
                .collect::<Result<_, _>>()?;
            let expr = |ctx: &Ctx, ups: &[Name], root: u64| -> Result<Kernel, Fail> {
                let mut b = TableBuilder::default();
                add(
                    ctx,
                    &mut b,
                    ups,
                    &mut BTreeMap::new(),
                    &mut BTreeMap::new(),
                    root,
                )?;
                Ok(Kernel {
                    table: b.finish(ups.len() as u64),
                    item: Item::Expr,
                    facts: None,
                })
            };
            let ty = expr(&ctx, &ups, num(v.get("type"))?)?;
            let goal = Goal {
                language: *language,
                spec: ty.to_value(),
            };
            let g = goal.content_hash();
            let mut objects = vec![(g, Object::Goal(goal))];

            // Each `sorry` in the value becomes a hole: a goal of its own.
            let mut h = Holes::new(x);
            let root = h.rewrite(num(v.get("value"))?, &mut Vec::new())?;
            let mut holes = Vec::new();
            for (spec, used) in &h.made {
                let hole_ups: Vec<u64> = up_ids
                    .iter()
                    .filter(|u| used.contains(u))
                    .copied()
                    .collect();
                let names = hole_ups
                    .iter()
                    .map(|u| x.name(*u).cloned())
                    .collect::<Result<Vec<Name>, Error>>()?;
                let hctx = Ctx {
                    x,
                    own: BTreeMap::new(),
                    builtins,
                    refs,
                    in_definition: false,
                    extra: &h.extra,
                    holes: &[],
                };
                let hole = Goal {
                    language: *language,
                    spec: expr(&hctx, &names, *spec)?.to_value(),
                };
                let hg = hole.content_hash();
                objects.push((hg, Object::Goal(hole)));
                holes.push((hg, hole_ups));
            }
            let vctx = Ctx {
                x,
                own: BTreeMap::new(),
                builtins,
                refs,
                in_definition: false,
                extra: &h.extra,
                holes: &holes,
            };
            let value = expr(&vctx, &ups, root)?;
            // Hashed as the object it is stored as: hashing a `Construction` copies it first.
            let c = Object::Construction(Construction {
                term: value.to_value(),
            });
            let c_hash = c.content_hash();
            objects.push((c_hash, c));
            Ok(Some((objects, vec![(name(v)?, Ref::Value(c_hash, g))])))
        }
        "def" | "opaque" | "axiom" => {
            let ups = uparams(x, v)?;
            let mut b = TableBuilder::default();
            let (mut lm, mut em) = (BTreeMap::new(), BTreeMap::new());
            let ty = add(&ctx, &mut b, &ups, &mut lm, &mut em, num(v.get("type"))?)?;
            let value = match v.get("value") {
                Some(val) => Some(add(&ctx, &mut b, &ups, &mut lm, &mut em, num(Some(val))?)?),
                None => None,
            };
            let item = match (kind, value) {
                ("def", Some(value)) => Item::Def {
                    ty,
                    value,
                    hints: match v.get("hints") {
                        Some(Json::Str(s)) if s == "opaque" => Hints::Opaque,
                        Some(Json::Str(s)) if s == "abbrev" => Hints::Abbrev,
                        Some(h) => Hints::Regular(num(h.get("regular"))?),
                        None => return Err(bad("a definition without hints").into()),
                    },
                },
                ("opaque", Some(value)) => Item::Opaque {
                    name: name(v)?,
                    ty,
                    value,
                },
                ("axiom", None) => Item::Axiom { name: name(v)?, ty },
                _ => return Err(bad("a declaration without its value").into()),
            };
            let facts = facts(&ctx, &mut b, &[(kind, v)])?;
            let k = Kernel {
                table: b.finish(ups.len() as u64),
                item,
                facts,
            };
            let (h, o) = definition(language, &k);
            Ok(Some((vec![(h, o)], vec![(name(v)?, Ref::Def(h))])))
        }
        "quot" => {
            const KINDS: [&str; 4] = ["type", "ctor", "lift", "ind"];
            let mut consts: Vec<&Json> = Vec::new();
            for kind in KINDS {
                consts.push(
                    g.decls
                        .iter()
                        .filter_map(|d| kind_of(d).map(|(_, v)| v))
                        .find(|v| v.get("kind").and_then(Json::str) == Some(kind))
                        .ok_or(bad("a Quot constant that is missing"))?,
                );
            }
            for (i, c) in consts.iter().enumerate() {
                ctx.own.insert(name(c)?, i as u64);
            }
            let mut b = TableBuilder::default();
            let mut out = Vec::new();
            for c in &consts {
                let ups = uparams(x, c)?;
                let ty = add(
                    &ctx,
                    &mut b,
                    &ups,
                    &mut BTreeMap::new(),
                    &mut BTreeMap::new(),
                    num(c.get("type"))?,
                )?;
                out.push(QuotConstant {
                    uparams: ups.len() as u64,
                    ty,
                });
            }
            let constants: Vec<(&str, &Json)> = consts.iter().map(|c| ("quot", *c)).collect();
            let facts = facts(&ctx, &mut b, &constants)?;
            let k = Kernel {
                table: b.finish(0),
                item: Item::Quot { consts: out },
                facts,
            };
            let (h, o) = definition(language, &k);
            let refs = ctx
                .own
                .iter()
                .map(|(n, i)| (n.clone(), Ref::Member(h, *i)))
                .collect();
            Ok(Some((vec![(h, o)], refs)))
        }
        "inductive" => {
            let types = list(v, "types")?;
            let ctors = list(v, "ctors")?;
            let first_type = types
                .first()
                .ok_or(bad("an inductive block with no types"))?;
            let type_names: Vec<Name> = types.iter().map(name).collect::<Result<_, _>>()?;
            let mut recs: Vec<&Json> = list(v, "recs")?.iter().collect();
            let mut ranked = Vec::new();
            for r in recs.drain(..) {
                ranked.push((rec_rank(&name(r)?, &type_names)?, r));
            }
            ranked.sort_by_key(|(k, _)| *k);
            let recs: Vec<&Json> = ranked.into_iter().map(|(_, r)| r).collect();
            let ctor_of = |n: &Name| -> Result<&Json, Error> {
                ctors
                    .iter()
                    .find(|c| name(c).ok().as_ref() == Some(n))
                    .ok_or(bad("a constructor the block doesn't declare"))
            };
            let mut members: Vec<Name> = type_names.clone();
            for t in types {
                for c in list(t, "ctors")? {
                    members.push(x.name(num(Some(c))?)?.clone());
                }
            }
            for r in &recs {
                members.push(name(r)?);
            }
            for (i, m) in members.iter().enumerate() {
                ctx.own.insert(m.clone(), i as u64);
            }
            let ups = uparams(x, first_type)?;
            let mut b = TableBuilder::default();
            let (mut lm, mut em) = (BTreeMap::new(), BTreeMap::new());
            let mut out_types = Vec::new();
            for (t, type_name) in types.iter().zip(&type_names) {
                out_types.push(InductiveType {
                    name: type_name.clone(),
                    ty: add(&ctx, &mut b, &ups, &mut lm, &mut em, num(t.get("type"))?)?,
                    indices: num(t.get("numIndices"))?,
                    flags: match x.family {
                        Family::Facts => None,
                        Family::Fixed => Some(Flags {
                            rec: t.get("isRec").and_then(Json::bool).ok_or(bad("isRec"))?,
                            reflexive: t
                                .get("isReflexive")
                                .and_then(Json::bool)
                                .ok_or(bad("isReflexive"))?,
                        }),
                    },
                    nested: num(t.get("numNested"))?,
                    ctors: vec![],
                });
            }
            for (t, out) in types.iter().zip(out_types.iter_mut()) {
                for c in list(t, "ctors")? {
                    let ctor_name = x.name(num(Some(c))?)?;
                    let c = ctor_of(ctor_name)?;
                    out.ctors.push(Constructor {
                        name: ctor_name.clone(),
                        ty: add(&ctx, &mut b, &ups, &mut lm, &mut em, num(c.get("type"))?)?,
                        fields: num(c.get("numFields"))?,
                    });
                }
            }
            let mut out_recs = Vec::new();
            for r in &recs {
                let rups = uparams(x, r)?;
                let (mut lm, mut em) = (BTreeMap::new(), BTreeMap::new());
                let ty = add(&ctx, &mut b, &rups, &mut lm, &mut em, num(r.get("type"))?)?;
                let mut rules = Vec::new();
                for rule in list(r, "rules")? {
                    rules.push(Rule {
                        ctor: ctx.resolve(x.name(num(rule.get("ctor"))?)?)?,
                        fields: num(rule.get("nfields"))?,
                        rhs: add(&ctx, &mut b, &rups, &mut lm, &mut em, num(rule.get("rhs"))?)?,
                    });
                }
                out_recs.push(Recursor {
                    uparams: rups.len() as u64,
                    ty,
                    indices: num(r.get("numIndices"))?,
                    motives: num(r.get("numMotives"))?,
                    minors: num(r.get("numMinors"))?,
                    k: r.get("k").and_then(Json::bool).ok_or(bad("k"))?,
                    rules,
                });
            }
            let mut constants: Vec<(&str, &Json)> = types.iter().map(|t| ("types", t)).collect();
            for t in types {
                for c in list(t, "ctors")? {
                    constants.push(("ctors", ctor_of(x.name(num(Some(c))?)?)?));
                }
            }
            constants.extend(recs.iter().map(|r| ("recs", *r)));
            let facts = facts(&ctx, &mut b, &constants)?;
            let k = Kernel {
                table: b.finish(ups.len() as u64),
                item: Item::Inductive {
                    params: num(first_type.get("numParams"))?,
                    types: out_types,
                    recs: out_recs,
                },
                facts,
            };
            let (h, o) = definition(language, &k);
            let refs = members
                .iter()
                .enumerate()
                .map(|(i, n)| (n.clone(), Ref::Member(h, i as u64)))
                .collect();
            Ok(Some((vec![(h, o)], refs)))
        }
        _ => Err(bad("a declaration of a kind lean4export doesn't write").into()),
    }
}

/// The canonical order of recursors: each type's, in the order of the types, then the auxiliary
/// recursors `rec_1`, `rec_2` and so on.
fn rec_rank(n: &Name, types: &[Name]) -> Result<(u8, u64), Error> {
    for (i, t) in types.iter().enumerate() {
        if n.len() == t.len() + 1
            && n.starts_with(t)
            && n.last() == Some(&NamePart::Str("rec".into()))
        {
            return Ok((0, i as u64));
        }
    }
    if let Some(NamePart::Str(s)) = n.last() {
        if let Some(k) = s.strip_prefix("rec_").and_then(|k| k.parse::<u64>().ok()) {
            return Ok((1, k));
        }
    }
    Err(bad("a recursor named as Lean's kernel doesn't name them"))
}

/// Makes the holes of a theorem's value (spec/languages/lean4.md, "Translation"): each
/// `sorryAx T s` applied to further arguments becomes the goal `forall xs, T` applied to `xs`,
/// every enclosing binder, outermost first, a `let` kept with its value and not applied (a `have`
/// is kept as a hypothesis, as a `fun` is). A labeled `sorry`, `sorryAx (forall tag : Lean.Name, T) s tag`, is `sorryAx T s`.
struct Holes<'a> {
    x: &'a Export,
    /// The expressions that rewriting adds, with ids past the export's.
    extra: BTreeMap<u64, XExpr>,
    next: u64,
    /// Each hole's statement, and the universe parameters (name ids) that it uses.
    made: Vec<(u64, BTreeSet<u64>)>,
    sorry: BTreeMap<u64, bool>,
    loose: BTreeMap<u64, BTreeSet<u64>>,
}

impl<'a> Holes<'a> {
    fn new(x: &'a Export) -> Holes<'a> {
        Holes {
            x,
            extra: BTreeMap::new(),
            next: x.exprs.next(),
            made: Vec::new(),
            sorry: BTreeMap::new(),
            loose: BTreeMap::new(),
        }
    }

    fn get(&self, e: u64) -> Result<XExpr, Error> {
        self.extra
            .get(&e)
            .or_else(|| self.x.exprs.get(&e))
            .cloned()
            .ok_or(bad("an expression the export doesn't have"))
    }

    fn mk(&mut self, e: XExpr) -> u64 {
        let id = self.next;
        self.next += 1;
        self.extra.insert(id, e);
        id
    }

    fn named(&self, e: u64, name: &[&str]) -> Result<bool, Error> {
        Ok(match self.get(e)? {
            XExpr::Const(n, _) => {
                let n = self.x.name(n)?;
                n.len() == name.len()
                    && n.iter()
                        .zip(name)
                        .all(|(a, b)| *a == NamePart::Str((*b).into()))
            }
            XExpr::MData(s) => self.named(s, name)?,
            _ => false,
        })
    }

    /// Whether `root` names `sorryAx`.
    fn has_sorry(&mut self, root: u64) -> Result<bool, Error> {
        let known = usize::try_from(root).ok();
        if known.and_then(|i| self.x.sorry_free.get(i)) == Some(&true) {
            return Ok(false);
        }
        let mut stack = vec![(root, false)];
        while let Some((e, done)) = stack.pop() {
            if self.sorry.contains_key(&e) {
                continue;
            }
            let kids: Vec<u64> = match self.get(e)? {
                XExpr::App(a, b) | XExpr::Lam(a, b) | XExpr::Forall(a, b) => vec![a, b],
                XExpr::Let(a, b, c) => vec![a, b, c],
                XExpr::Proj(_, _, s) | XExpr::MData(s) => vec![s],
                _ => vec![],
            };
            if !done {
                stack.push((e, true));
                stack.extend(kids.into_iter().map(|k| (k, false)));
                continue;
            }
            let found = self.named(e, &["sorryAx"])? || kids.iter().any(|k| self.sorry[k]);
            self.sorry.insert(e, found);
        }
        Ok(self.sorry[&root])
    }

    /// The loose bound variables of `e`, as de Bruijn indices at `e`.
    fn loose(&mut self, e: u64) -> Result<BTreeSet<u64>, Error> {
        if let Some(s) = self.loose.get(&e) {
            return Ok(s.clone());
        }
        let under = |s: BTreeSet<u64>| s.into_iter().filter(|i| *i > 0).map(|i| i - 1);
        let out: BTreeSet<u64> = match self.get(e)? {
            XExpr::BVar(i) => [i].into(),
            XExpr::App(a, b) => self.loose(a)?.into_iter().chain(self.loose(b)?).collect(),
            XExpr::Lam(t, b) | XExpr::Forall(t, b) => self
                .loose(t)?
                .into_iter()
                .chain(under(self.loose(b)?))
                .collect(),
            XExpr::Let(t, v, b) => self
                .loose(t)?
                .into_iter()
                .chain(self.loose(v)?)
                .chain(under(self.loose(b)?))
                .collect(),
            XExpr::Proj(_, _, s) | XExpr::MData(s) => self.loose(s)?,
            _ => BTreeSet::new(),
        };
        self.loose.insert(e, out.clone());
        Ok(out)
    }

    /// `e` with each loose bound variable `i` (at depth `depth`) renumbered to `f(i)`.
    fn remap(&mut self, e: u64, depth: u64, f: &dyn Fn(u64) -> u64) -> Result<u64, Error> {
        if self.loose(e)?.iter().all(|i| *i < depth) {
            return Ok(e);
        }
        let made = match self.get(e)? {
            XExpr::BVar(i) => XExpr::BVar(f(i - depth) + depth),
            XExpr::App(a, b) => XExpr::App(self.remap(a, depth, f)?, self.remap(b, depth, f)?),
            XExpr::Lam(t, b) => XExpr::Lam(self.remap(t, depth, f)?, self.remap(b, depth + 1, f)?),
            XExpr::Forall(t, b) => {
                XExpr::Forall(self.remap(t, depth, f)?, self.remap(b, depth + 1, f)?)
            }
            XExpr::Let(t, v, b) => XExpr::Let(
                self.remap(t, depth, f)?,
                self.remap(v, depth, f)?,
                self.remap(b, depth + 1, f)?,
            ),
            XExpr::Proj(n, i, s) => XExpr::Proj(n, i, self.remap(s, depth, f)?),
            XExpr::MData(s) => return self.remap(s, depth, f),
            _ => return Ok(e),
        };
        Ok(self.mk(made))
    }

    /// The universe parameters (name ids) that the expressions reachable from `root` use.
    fn params(&self, root: u64) -> Result<BTreeSet<u64>, Error> {
        let (mut seen, mut stack, mut levels) = (BTreeSet::new(), vec![root], Vec::new());
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.get(e)? {
                XExpr::Sort(l) => levels.push(l),
                XExpr::Const(_, ls) => levels.extend(ls),
                XExpr::App(a, b) | XExpr::Lam(a, b) | XExpr::Forall(a, b) => stack.extend([a, b]),
                XExpr::Let(a, b, c) => stack.extend([a, b, c]),
                XExpr::Proj(_, _, s) | XExpr::MData(s) => stack.push(s),
                _ => {}
            }
        }
        let mut out = BTreeSet::new();
        while let Some(l) = levels.pop() {
            match self
                .x
                .levels
                .get(&l)
                .ok_or(bad("a level the export doesn't have"))?
            {
                XLevel::Succ(a) => levels.push(*a),
                XLevel::Max(a, b) | XLevel::IMax(a, b) => levels.extend([*a, *b]),
                XLevel::Param(n) => {
                    out.insert(*n);
                }
                XLevel::Zero => {}
            }
        }
        Ok(out)
    }

    /// `e`, under `binders` (outermost first: each one's type, and a `let`'s value), with each
    /// `sorry` a hole.
    fn rewrite(&mut self, e: u64, binders: &mut Vec<(u64, Option<u64>)>) -> Result<u64, Error> {
        if !self.has_sorry(e)? {
            return Ok(e);
        }
        let made = match self.get(e)? {
            XExpr::App(f, a) => {
                let (mut head, mut args) = (e, Vec::new());
                while let XExpr::App(f, a) = self.get(head)? {
                    args.push(a);
                    head = f;
                }
                args.reverse();
                if self.named(head, &["sorryAx"])? && args.len() >= 2 {
                    let (mut ty, mut rest) = (args[0], &args[2..]);
                    if let (Some(t), [_, more @ ..]) = (self.labeled(ty)?, rest) {
                        ty = t;
                        rest = more;
                    }
                    let mut out = self.hole(ty, binders)?;
                    for r in rest {
                        let r = self.rewrite(*r, binders)?;
                        out = self.mk(XExpr::App(out, r));
                    }
                    return Ok(out);
                }
                XExpr::App(self.rewrite(f, binders)?, self.rewrite(a, binders)?)
            }
            XExpr::Lam(t, b) | XExpr::Forall(t, b) => {
                let t2 = self.rewrite(t, binders)?;
                binders.push((t, None));
                let b2 = self.rewrite(b, binders);
                binders.pop();
                match self.get(e)? {
                    XExpr::Lam(..) => XExpr::Lam(t2, b2?),
                    _ => XExpr::Forall(t2, b2?),
                }
            }
            XExpr::Let(t, v, b) => {
                let (t2, v2) = (self.rewrite(t, binders)?, self.rewrite(v, binders)?);
                // A `have` is a hypothesis: its value is a proof, which the goal doesn't need.
                binders.push((t, (!self.x.haves.contains(&e)).then_some(v)));
                let b2 = self.rewrite(b, binders);
                binders.pop();
                XExpr::Let(t2, v2, b2?)
            }
            XExpr::Proj(n, i, s) => XExpr::Proj(n, i, self.rewrite(s, binders)?),
            XExpr::MData(s) => return self.rewrite(s, binders),
            _ => return Ok(e),
        };
        Ok(self.mk(made))
    }

    /// `T`, when `ty` is `forall tag : Lean.Name, T` and `T` doesn't use `tag`.
    fn labeled(&mut self, ty: u64) -> Result<Option<u64>, Error> {
        match self.get(ty)? {
            XExpr::MData(s) => self.labeled(s),
            XExpr::Forall(t, body)
                if self.named(t, &["Lean", "Name"])? && !self.loose(body)?.contains(&0) =>
            {
                Ok(Some(self.remap(body, 0, &|i| i - 1)?))
            }
            _ => Ok(None),
        }
    }

    /// The hole for `T` under `binders`: its goal, every binder kept, applied to the binders that
    /// aren't `let`s.
    fn hole(&mut self, t: u64, binders: &[(u64, Option<u64>)]) -> Result<u64, Error> {
        let mut spec = t;
        for (ty, value) in binders.iter().rev() {
            spec = self.mk(match value {
                Some(v) => XExpr::Let(*ty, *v, spec),
                None => XExpr::Forall(*ty, spec),
            });
        }
        let params = self.params(spec)?;
        self.made.push((spec, params));
        let mut out = self.mk(XExpr::Hole(self.made.len() - 1));
        let d = binders.len() as u64;
        for (p, (_, value)) in binders.iter().enumerate() {
            if value.is_none() {
                let var = self.mk(XExpr::BVar(d - 1 - p as u64));
                out = self.mk(XExpr::App(out, var));
            }
        }
        Ok(out)
    }
}
