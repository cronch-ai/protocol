//! Translation (spec/languages/lean4.md, "Translation"): the declarations of an export that
//! lean4export (<https://github.com/leanprover/lean4export>) wrote, as kernel-form objects.

use super::builtins::Builtin;
use super::json::{self, Json};
use super::kernel::{
    Constructor, Expr, Hints, InductiveType, Item, Kernel, Level, QuotConstant, Recursor, Ref,
    Rule, TableBuilder,
};
use super::{Name, NamePart};
use crate::error::Error;
use crate::hash::Hash;
use crate::object::{Construction, Definition, Goal, Holes, Object};
use alloc::collections::{BTreeMap, BTreeSet};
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
    Proj(u64, u64, u64),
    MData(u64),
}

/// An export's names, levels, expressions and declarations.
#[derive(Debug, Default)]
pub struct Export {
    names: BTreeMap<u64, Name>,
    levels: BTreeMap<u64, XLevel>,
    exprs: BTreeMap<u64, XExpr>,
    decls: Vec<Json>,
}

fn bad(what: &'static str) -> Error {
    Error::Invalid(what)
}

fn num(j: Option<&Json>) -> Result<u64, Error> {
    j.and_then(Json::num)
        .ok_or(bad("an export line without a number it needs"))
}

impl Export {
    pub fn parse(ndjson: &str) -> Result<Export, Error> {
        let mut x = Export::default();
        x.names.insert(0, Vec::new());
        x.levels.insert(0, XLevel::Zero);
        for line in ndjson.lines().filter(|l| !l.trim().is_empty()) {
            let j = json::parse(line).ok_or(bad("an export line that isn't JSON"))?;
            if let Some(k) = j.get("in") {
                let (pre, part) = if let Some(s) = j.get("str") {
                    let text = s.get("str").and_then(Json::str).ok_or(bad("a name part"))?;
                    (num(s.get("pre"))?, NamePart::Str(text.into()))
                } else if let Some(n) = j.get("num") {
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
                let (kind, v) = j
                    .entries()
                    .and_then(|es| es.iter().find(|(k, _)| k != "ie"))
                    .ok_or(bad("an expression of no kind"))?;
                let f = |key: &str| num(v.get(key));
                let e = match kind.as_str() {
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
                    "proj" => XExpr::Proj(f("typeName")?, f("idx")?, f("struct")?),
                    "mdata" => XExpr::MData(f("expr")?),
                    _ => return Err(bad("an expression of a kind lean4export doesn't write")),
                };
                x.exprs.insert(num(Some(k))?, e);
            } else if j.get("meta").is_none() {
                x.decls.push(j);
            }
        }
        Ok(x)
    }

    fn name(&self, id: u64) -> Result<&Name, Error> {
        self.names
            .get(&id)
            .ok_or(bad("a reference to a name the export doesn't have"))
    }
}

/// What translating an export makes: its objects, and the reference of each constant that was
/// translated. Theorems are referred to as lemmas.
#[derive(Debug, Default)]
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
    /// Names that the declarations name besides in expressions: recursor rules' constructors.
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

pub fn translate(x: &Export, spec_lang: &str, builtins: &[Builtin]) -> Result<Translation, Error> {
    translate_with(x, spec_lang, builtins, &BTreeMap::new())
}

/// Translates an export in which the constants of `fixed` are already objects, with these
/// references, and are not translated again.
pub fn translate_with(
    x: &Export,
    spec_lang: &str,
    builtins: &[Builtin],
    fixed: &BTreeMap<Name, Ref>,
) -> Result<Translation, Error> {
    let builtin_refs = builtin_refs(builtins);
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
        if kind == "quot" {
            quot.decls.extend(g.decls);
            quot.names.extend(g.names);
            quot.roots.extend(g.roots);
        } else {
            groups.push(g);
        }
    }
    if !quot.decls.is_empty() {
        groups.push(quot);
    }

    // Each group after the groups it uses.
    let mut owner: BTreeMap<&Name, usize> = BTreeMap::new();
    for (i, g) in groups.iter().enumerate() {
        for n in &g.names {
            owner.insert(n, i);
        }
    }
    let uses: Vec<BTreeSet<usize>> = groups
        .iter()
        .enumerate()
        .map(|(i, g)| {
            let mut out = BTreeSet::new();
            for n in constants(x, &g.roots)?.iter().chain(&g.extra) {
                if let Some(o) = owner.get(n) {
                    if *o != i {
                        out.insert(*o);
                    }
                }
            }
            Ok(out)
        })
        .collect::<Result<_, Error>>()?;
    let order = topological(&uses)?;

    let mut t = Translation {
        refs: fixed.clone(),
        ..Translation::default()
    };
    for gi in order {
        let g = &groups[gi];
        if g.names.iter().any(|n| fixed.contains_key(n)) {
            continue;
        }
        let made = translate_group(x, g, spec_lang, &builtin_refs, &t.refs);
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

/// The constants that the expressions reachable from `roots` name.
fn constants(x: &Export, roots: &[u64]) -> Result<BTreeSet<Name>, Error> {
    let mut seen = BTreeSet::new();
    let mut stack: Vec<u64> = roots.to_vec();
    let mut out = BTreeSet::new();
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match x
            .exprs
            .get(&e)
            .ok_or(bad("a reference to an expression the export doesn't have"))?
        {
            XExpr::Const(n, _) => {
                out.insert(x.name(*n)?.clone());
            }
            XExpr::Proj(n, _, s) => {
                out.insert(x.name(*n)?.clone());
                stack.push(*s);
            }
            XExpr::App(a, b) | XExpr::Lam(a, b) | XExpr::Forall(a, b) => stack.extend([*a, *b]),
            XExpr::Let(a, b, c) => stack.extend([*a, *b, *c]),
            XExpr::MData(a) => stack.push(*a),
            _ => {}
        }
    }
    Ok(out)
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
}

impl Ctx<'_> {
    fn resolve(&self, n: &Name) -> Result<Ref, Missing> {
        if let Some(i) = self.own.get(n) {
            return Ok(Ref::Own(*i));
        }
        if let Some(r) = self.builtins.get(n) {
            return Ok(*r);
        }
        match self.refs.get(n) {
            Some(Ref::Lemma(h)) if self.in_definition => Ok(Ref::Value(*h)),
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
                let node = x
                    .exprs
                    .get(&e)
                    .ok_or(bad("an expression the export doesn't have"))?;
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
                let node = x
                    .exprs
                    .get(&e)
                    .ok_or(bad("an expression the export doesn't have"))?;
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
                    XExpr::Nat(n) => Expr::Nat(n.clone()),
                    XExpr::Str(s) => Expr::Str(s.clone()),
                    XExpr::Proj(n, i, s) => Expr::Proj(ctx.resolve(x.name(*n)?)?, *i, at(memo, s)?),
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

fn uparams(x: &Export, v: &Json) -> Result<Vec<Name>, Error> {
    list(v, "levelParams")?
        .iter()
        .map(|n| x.name(num(Some(n))?).cloned())
        .collect()
}

fn translate_group(
    x: &Export,
    g: &Group,
    spec_lang: &str,
    builtins: &BTreeMap<Name, Ref>,
    refs: &BTreeMap<Name, Ref>,
) -> Result<Made, Error> {
    match make(x, g, spec_lang, builtins, refs) {
        Ok(m) => Ok(m),
        Err(Fail::Missing) => Ok(None),
        Err(Fail::Bad(e)) => Err(e),
    }
}

fn definition(spec_lang: &str, k: &Kernel) -> (Hash, Object) {
    let d = Definition {
        spec_lang: spec_lang.into(),
        body: k.encode(),
        context: k.hashes(),
    };
    (d.content_hash(), Object::Definition(d))
}

fn make(
    x: &Export,
    g: &Group,
    spec_lang: &str,
    builtins: &BTreeMap<Name, Ref>,
    refs: &BTreeMap<Name, Ref>,
) -> Result<Made, Fail> {
    let mut ctx = Ctx {
        x,
        own: BTreeMap::new(),
        builtins,
        refs,
        in_definition: true,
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
            let n = ups.len() as u64;
            let expr = |root: u64| -> Result<Kernel, Fail> {
                let mut b = TableBuilder::default();
                add(
                    &ctx,
                    &mut b,
                    &ups,
                    &mut BTreeMap::new(),
                    &mut BTreeMap::new(),
                    root,
                )?;
                Ok(Kernel {
                    table: b.finish(n),
                    item: Item::Expr,
                })
            };
            let ty = expr(num(v.get("type"))?)?;
            let value = expr(num(v.get("value"))?)?;
            let goal = Goal {
                spec_lang: spec_lang.into(),
                spec: ty.encode(),
                context: ty.hashes(),
            };
            let c = Construction {
                goal: goal.content_hash(),
                term: value.encode(),
                holes: Holes::default(),
                deps: value.hashes(),
            };
            let h = c.content_hash();
            Ok(Some((
                vec![
                    (goal.content_hash(), Object::Goal(goal)),
                    (h, Object::Construction(c)),
                ],
                vec![(name(v)?, Ref::Lemma(h))],
            )))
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
                ("opaque", Some(value)) => Item::Opaque { ty, value },
                ("axiom", None) => Item::Axiom { ty },
                _ => return Err(bad("a declaration without its value").into()),
            };
            let k = Kernel {
                table: b.finish(ups.len() as u64),
                item,
            };
            let (h, o) = definition(spec_lang, &k);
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
            let k = Kernel {
                table: b.finish(0),
                item: Item::Quot { consts: out },
            };
            let (h, o) = definition(spec_lang, &k);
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
            for t in types {
                out_types.push(InductiveType {
                    ty: add(&ctx, &mut b, &ups, &mut lm, &mut em, num(t.get("type"))?)?,
                    indices: num(t.get("numIndices"))?,
                    rec: t.get("isRec").and_then(Json::bool).ok_or(bad("isRec"))?,
                    reflexive: t
                        .get("isReflexive")
                        .and_then(Json::bool)
                        .ok_or(bad("isReflexive"))?,
                    nested: num(t.get("numNested"))?,
                    ctors: vec![],
                });
            }
            for (t, out) in types.iter().zip(out_types.iter_mut()) {
                for c in list(t, "ctors")? {
                    let c = ctor_of(x.name(num(Some(c))?)?)?;
                    out.ctors.push(Constructor {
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
            let k = Kernel {
                table: b.finish(ups.len() as u64),
                item: Item::Inductive {
                    params: num(first_type.get("numParams"))?,
                    types: out_types,
                    recs: out_recs,
                },
            };
            let (h, o) = definition(spec_lang, &k);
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
