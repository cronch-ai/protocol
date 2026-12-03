//! Kernel composition (spec/languages/lean4.md, "Kernel Composition" and "Export Lines"): the
//! export, in the format of lean4export (<https://github.com/leanprover/lean4export>), of a
//! kernel-form construction and everything it reaches.

use super::builtins::{Builtin, Role};
use super::kernel::{reach, Expr, Hints, Item, Kernel, Level, Ref};
use super::{kernel_form, Name, NamePart, Release};
use crate::error::Error;
use crate::hash::Hash;
use crate::names::{citation_name, hole_name};
use crate::object::{Construction, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Root,
    Def,
    Lemma,
    Value,
    /// Filling the hole whose goal has this content hash.
    Hole(Hash),
    /// A goal that is an open hole: no construction fills it, so it is an axiom of its type.
    Open,
}

fn rank(m: Mode) -> u8 {
    match m {
        Mode::Root => 4,
        Mode::Hole(_) | Mode::Open => 3,
        Mode::Value => 2,
        Mode::Lemma => 1,
        Mode::Def => 0,
    }
}

fn str_name(s: &str) -> Name {
    s.split('.').map(|p| NamePart::Str(p.into())).collect()
}

fn name_text(n: &Name) -> String {
    let mut out = String::new();
    for (i, p) in n.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        match p {
            NamePart::Str(s) => out.push_str(s),
            NamePart::Num(k) => {
                let _ = write!(out, "{k}");
            }
        }
    }
    out
}

struct Objects<'a> {
    objects: &'a BTreeMap<Hash, Object>,
    spec_lang: &'a str,
}

impl Objects<'_> {
    fn construction(&self, h: &Hash) -> Result<&Construction, Error> {
        match self.objects.get(h) {
            Some(Object::Construction(c)) => Ok(c),
            Some(_) => Err(Error::Invalid("a reference to an object of the wrong kind")),
            None => Err(Error::Invalid("an object that is missing")),
        }
    }

    fn form(&self, spec_lang: &str, bytes: &[u8]) -> Result<Kernel, Error> {
        if spec_lang != self.spec_lang {
            return Err(Error::Invalid("an object in another language"));
        }
        let k = kernel_form(bytes)?;
        k.check()?;
        Ok(k)
    }

    fn goal(&self, h: &Hash) -> Result<Kernel, Error> {
        match self.objects.get(h) {
            Some(Object::Goal(g)) => {
                let k = self.form(&g.spec_lang, &g.spec)?;
                if !matches!(k.item, Item::Expr) || g.context != k.hashes() {
                    return Err(Error::Invalid("a goal that isn't well-formed"));
                }
                Ok(k)
            }
            Some(_) => Err(Error::Invalid("a reference to an object of the wrong kind")),
            None => Err(Error::Invalid("an object that is missing")),
        }
    }

    fn term(&self, c: &Construction, goal: &Kernel) -> Result<Kernel, Error> {
        let k = self.form(self.spec_lang, &c.term)?;
        if !matches!(k.item, Item::Expr) || k.table.uparams != goal.table.uparams {
            return Err(Error::Invalid(
                "a term that isn't an expression of its goal's",
            ));
        }
        Ok(k)
    }

    fn definition(&self, h: &Hash) -> Result<Kernel, Error> {
        match self.objects.get(h) {
            Some(Object::Definition(d)) => {
                let k = self.form(&d.spec_lang, &d.body)?;
                if matches!(k.item, Item::Expr) || d.context != k.hashes() {
                    return Err(Error::Invalid("a definition that isn't well-formed"));
                }
                Ok(k)
            }
            Some(_) => Err(Error::Invalid("a reference to an object of the wrong kind")),
            None => Err(Error::Invalid("an object that is missing")),
        }
    }
}

/// One object's declarations, before they are written.
struct Decl {
    hash: Hash,
    names: Vec<Name>,
    needs: BTreeSet<Name>,
}

type Forms = BTreeMap<Hash, (Kernel, Option<Kernel>)>;

const LITERALS: [(bool, &[&str]); 2] =
    [(true, &["Nat"]), (false, &["String.ofList", "Char.ofNat"])];

/// Whether composition requires the filling to fill every hole, or may leave holes open
/// (spec/languages/lean4.md, "Kernel Composition", with open holes).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpenHoles {
    /// Every hole must be filled: a hole the filling doesn't fill fails composition.
    Refused,
    /// A hole the filling doesn't fill is open, and its goal is assumed: an axiom of its type.
    Assumed,
}

/// What a composition is of: a construction, or the definition with a content hash.
#[derive(Clone, Copy)]
pub enum Root<'a> {
    Construction(&'a Construction),
    Definition(Hash),
}

impl Root<'_> {
    fn hash(&self) -> Hash {
        match self {
            Root::Construction(c) => c.content_hash(),
            Root::Definition(h) => *h,
        }
    }
}

/// The objects involved in composing `construction`, how each is involved, and its forms: a
/// definition's body, or a construction's goal and, unless it is a lemma, its term; or an open
/// hole's goal.
fn involve(
    root: Root,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    holes: OpenHoles,
    builtins: &[Builtin],
) -> Result<(BTreeMap<Hash, Mode>, Forms), Error> {
    let mut all = objects.clone();
    if holes == OpenHoles::Assumed {
        let mut goals: Vec<(Hash, Object)> = Vec::new();
        let own = match root {
            Root::Construction(c) => Some(Object::Construction(c.clone())),
            Root::Definition(_) => None,
        };
        for o in objects.values().chain(own.as_ref()) {
            if let Object::Construction(c) = o {
                for (h, g) in c.holes.iter() {
                    goals.push((*h, Object::Goal(g.clone())));
                }
            }
        }
        for (h, g) in goals {
            all.entry(h).or_insert(g);
        }
    }
    let (spec_lang, start) = match root {
        Root::Construction(c) => {
            all.insert(c.content_hash(), Object::Construction(c.clone()));
            match all.get(&c.goal) {
                Some(Object::Goal(g)) => (g.spec_lang.clone(), Mode::Root),
                _ => return Err(Error::Invalid("a construction whose goal is missing")),
            }
        }
        Root::Definition(h) => match all.get(&h) {
            Some(Object::Definition(d)) => (d.spec_lang.clone(), Mode::Def),
            _ => return Err(Error::Invalid("a definition that is missing")),
        },
    };
    let store = Objects {
        objects: &all,
        spec_lang: &spec_lang,
    };
    let mut modes: BTreeMap<Hash, Mode> = BTreeMap::new();
    let mut forms: Forms = BTreeMap::new();
    let mut stack: Vec<(Hash, Mode)> = vec![(root.hash(), start)];
    while let Some((h, mode)) = stack.pop() {
        if let Some(p) = modes.get(&h).copied() {
            if rank(p) >= rank(mode) && (p == Mode::Def) == (mode == Mode::Def) {
                continue;
            }
            if (p == Mode::Def) != (mode == Mode::Def) || p == Mode::Root || mode == Mode::Root {
                return Err(Error::Invalid("a reference to an object of the wrong kind"));
            }
        }
        modes.insert(h, mode);
        let (first, second) = if mode == Mode::Def {
            (store.definition(&h)?, None)
        } else if mode == Mode::Open {
            (store.goal(&h)?, None)
        } else {
            let c = store.construction(&h)?;
            let goal = store.goal(&c.goal)?;
            match all.get(&c.goal) {
                Some(Object::Goal(g)) => super::check_construction(c, g)?,
                _ => return Err(Error::Invalid("a construction whose goal is missing")),
            }
            if let Mode::Hole(g) = mode {
                if c.goal != g {
                    return Err(Error::Invalid("a filling for another goal"));
                }
            }
            let term = match mode {
                Mode::Lemma => None,
                _ => Some(store.term(c, &goal)?),
            };
            (goal, term)
        };
        for k in core::iter::once(&first).chain(second.as_ref()) {
            for (nat, names) in LITERALS {
                if k.has_literal(nat) {
                    for n in names {
                        let r = builtins
                            .iter()
                            .find(|b| b.name == *n)
                            .and_then(|b| b.reference.hash())
                            .ok_or(Error::Invalid("a literal without its built-in"))?;
                        stack.push((r, Mode::Def));
                    }
                }
            }
            for r in k.refs() {
                match r {
                    Ref::Def(x) | Ref::Member(x, _) => stack.push((x, Mode::Def)),
                    Ref::Lemma(x) => stack.push((x, Mode::Lemma)),
                    Ref::Value(x) => stack.push((x, Mode::Value)),
                    Ref::Hole(g) => match (filling.get(&g), holes) {
                        (Some(filler), _) => stack.push((*filler, Mode::Hole(g))),
                        (None, OpenHoles::Assumed) => stack.push((g, Mode::Open)),
                        (None, OpenHoles::Refused) => {
                            return Err(Error::Invalid("a hole the filling doesn't fill"))
                        }
                    },
                    Ref::Own(_) => {}
                }
            }
        }
        forms.insert(h, (first, second));
    }
    for (first, second) in forms.values() {
        for k in core::iter::once(first).chain(second.as_ref()) {
            check_kind_refs(k, &forms, &modes)?;
        }
    }
    Ok((modes, forms))
}

/// The axioms involved in composing `root` that aren't the built-in table's.
pub fn axioms(
    root: Root,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    holes: OpenHoles,
    builtins: &[Builtin],
) -> Result<BTreeSet<Hash>, Error> {
    let (modes, forms) = involve(root, objects, filling, holes, builtins)?;
    Ok(modes
        .iter()
        .filter(|(h, m)| {
            **m == Mode::Def
                && matches!(forms[*h].0.item, Item::Axiom { .. })
                && !builtins
                    .iter()
                    .any(|b| b.role == Role::Axiom && b.reference == Ref::Def(**h))
        })
        .map(|(h, _)| *h)
        .collect())
}

/// The export of `root`, a kernel-form construction or definition, from `objects`, which holds
/// every object it reaches, and `filling`, which gives the content hash of the construction that
/// fills each hole, by its goal's content hash. `release` is the release that checks it.
pub fn export(
    root: Root,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    holes: OpenHoles,
    release: &Release,
    builtins: &[Builtin],
) -> Result<String, Error> {
    let (modes, forms) = involve(root, objects, filling, holes, builtins)?;
    let last = match root {
        Root::Construction(c) => Some(c.content_hash()),
        Root::Definition(_) => None,
    };
    let mut builtin_names: BTreeMap<Ref, Name> = BTreeMap::new();
    for b in builtins {
        builtin_names
            .entry(b.reference)
            .or_insert_with(|| str_name(b.name));
    }

    // Names.
    let mut hole_goal: BTreeMap<Hash, Hash> = BTreeMap::new();
    for (h, m) in &modes {
        match m {
            Mode::Hole(g) => {
                hole_goal.insert(*h, *g);
            }
            Mode::Open => {
                hole_goal.insert(*h, *h);
            }
            _ => {}
        }
    }
    let constant_name = |h: &Hash, position: Option<u64>| -> Result<Name, Error> {
        let r = match position {
            None => Ref::Def(*h),
            Some(i) => Ref::Member(*h, i),
        };
        if let Some(n) = builtin_names.get(&r) {
            return Ok(n.clone());
        }
        if let Some(g) = hole_goal.get(h) {
            return Ok(vec![NamePart::Str(hole_name(g))]);
        }
        let mut n = vec![NamePart::Str(citation_name(h))];
        if let Some(i) = position {
            let (k, _) = forms
                .get(h)
                .ok_or(Error::Invalid("an object that is missing"))?;
            n.extend(
                member_suffix(k, i)
                    .ok_or(Error::Invalid("a position its definition doesn't have"))?,
            );
        }
        Ok(n)
    };
    let ref_name = |r: &Ref, own: &Hash| -> Result<Name, Error> {
        match r {
            Ref::Own(i) => constant_name(own, Some(*i)),
            Ref::Def(h) | Ref::Lemma(h) | Ref::Value(h) => constant_name(h, None),
            Ref::Member(h, i) => constant_name(h, Some(*i)),
            Ref::Hole(g) => Ok(vec![NamePart::Str(hole_name(g))]),
        }
    };

    // Declarations, and their order.
    let mut decls: Vec<Decl> = Vec::new();
    for (h, mode) in &modes {
        let (first, second) = &forms[h];
        let names: Vec<Name> = match (&first.item, mode) {
            (Item::Inductive { .. } | Item::Quot { .. }, Mode::Def) => (0..first.members())
                .map(|i| constant_name(h, Some(i)))
                .collect::<Result<_, _>>()?,
            _ => vec![constant_name(h, None)?],
        };
        let needs_of = |k: &Kernel, roots: &[usize]| -> Result<BTreeSet<Name>, Error> {
            let (_, live) = reach(&k.table, roots);
            let mut needs = BTreeSet::new();
            for (e, _) in k.table.exprs.iter().zip(live).filter(|(_, l)| *l) {
                match e {
                    Expr::Const(r, _) | Expr::Proj(r, _, _) => {
                        needs.insert(ref_name(r, h)?);
                    }
                    Expr::Nat(_) => {
                        needs.insert(str_name("Nat"));
                    }
                    Expr::Str(_) => {
                        needs.insert(str_name("String.ofList"));
                        needs.insert(str_name("Char.ofNat"));
                    }
                    _ => {}
                }
            }
            Ok(needs)
        };
        if let (Item::Quot { consts }, Mode::Def) = (&first.item, mode) {
            for (n, q) in names.iter().zip(consts) {
                let mut needs = needs_of(first, &[q.ty])?;
                needs.remove(n);
                decls.push(Decl {
                    hash: *h,
                    names: vec![n.clone()],
                    needs,
                });
            }
            continue;
        }
        let mut needs = BTreeSet::new();
        for k in core::iter::once(first).chain(second.as_ref()) {
            let roots: Vec<usize> = k.parts().into_iter().flat_map(|p| p.roots).collect();
            needs.extend(needs_of(k, &roots)?);
            for r in k.refs() {
                needs.insert(ref_name(&r, h)?);
            }
        }
        if let Item::Inductive { .. } = first.item {
            for n in &names {
                needs.remove(n);
            }
        }
        decls.push(Decl {
            hash: *h,
            names,
            needs,
        });
    }
    let last = last.map(|h| constant_name(&h, None)).transpose()?;
    let order = order(&decls, last.as_ref())?;

    // Lines.
    let mut w = Writer::default();
    let mut decl_lines: Vec<String> = Vec::new();
    for i in order {
        let d = &decls[i];
        let mode = modes[&d.hash];
        let (first, second) = &forms[&d.hash];
        decl_lines.push(w.declaration(d, mode, first, second.as_ref(), &|r| ref_name(r, &d.hash))?);
    }
    let mut out = format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"lean4export\",\"version\":\"3.1.0\"}},\"format\":{{\"version\":\"3.1.0\"}},\"lean\":{{\"githash\":{},\"version\":{}}}}}}}\n",
        json_string(release.commit),
        json_string(release.name)
    );
    for line in w.lines.iter().chain(&decl_lines) {
        out.push_str(line);
        out.push('\n');
    }
    Ok(out)
}

/// Checks that each `def` and `member` reference of a definition names a definition of its kind.
fn check_kind_refs(
    k: &Kernel,
    forms: &BTreeMap<Hash, (Kernel, Option<Kernel>)>,
    modes: &BTreeMap<Hash, Mode>,
) -> Result<(), Error> {
    for r in k.refs() {
        let ok = match r {
            Ref::Def(h) => matches!(
                forms.get(&h).map(|f| &f.0.item),
                Some(Item::Def { .. } | Item::Opaque { .. } | Item::Axiom { .. })
            ),
            Ref::Member(h, i) => forms.get(&h).is_some_and(|f| {
                matches!(f.0.item, Item::Inductive { .. } | Item::Quot { .. }) && i < f.0.members()
            }),
            Ref::Lemma(h) | Ref::Value(h) => modes.get(&h).is_some_and(|m| *m != Mode::Def),
            Ref::Own(_) | Ref::Hole(_) => true,
        };
        if !ok {
            return Err(Error::Invalid("a reference to an object of the wrong kind"));
        }
    }
    Ok(())
}

/// The components after the object's own name of the member at `position`.
fn member_suffix(k: &Kernel, position: u64) -> Option<Vec<NamePart>> {
    match &k.item {
        Item::Inductive { types, recs, .. } => {
            let mut i = usize::try_from(position).ok()?;
            if i < types.len() {
                return Some(vec![NamePart::Num(i as u64)]);
            }
            i -= types.len();
            for (t, ty) in types.iter().enumerate() {
                if i < ty.ctors.len() {
                    return Some(vec![NamePart::Num(t as u64), NamePart::Num(i as u64)]);
                }
                i -= ty.ctors.len();
            }
            if i < types.len().min(recs.len()) {
                Some(vec![NamePart::Num(i as u64), NamePart::Str("rec".into())])
            } else if i < recs.len() {
                Some(vec![
                    NamePart::Num(0),
                    NamePart::Str(format!("rec_{}", i - types.len() + 1)),
                ])
            } else {
                None
            }
        }
        Item::Quot { consts } => {
            (position < consts.len() as u64).then(|| vec![NamePart::Num(position)])
        }
        _ => None,
    }
}

/// The order of the declarations: of those whose needs are placed, the least first name first,
/// and the root's last.
fn order(decls: &[Decl], root: Option<&Name>) -> Result<Vec<usize>, Error> {
    let mut provider: BTreeMap<&Name, usize> = BTreeMap::new();
    for (i, d) in decls.iter().enumerate() {
        for n in &d.names {
            provider.insert(n, i);
        }
    }
    let mut waiting: Vec<usize> = vec![0; decls.len()];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); decls.len()];
    for (i, d) in decls.iter().enumerate() {
        for n in &d.needs {
            let p = *provider
                .get(n)
                .ok_or(Error::Invalid("a constant that no object declares"))?;
            if p != i {
                waiting[i] += 1;
                dependents[p].push(i);
            }
        }
    }
    let key = |i: usize| (decls[i].names.first().map(name_text).unwrap_or_default(), i);
    let root_index = root.and_then(|root| decls.iter().position(|d| d.names.first() == Some(root)));
    let mut ready: BTreeSet<(String, usize)> = (0..decls.len())
        .filter(|i| waiting[*i] == 0 && Some(*i) != root_index)
        .map(key)
        .collect();
    let mut out = Vec::with_capacity(decls.len());
    let mut root_ready = root_index.is_some_and(|r| waiting[r] == 0);
    loop {
        let next = match ready.pop_first() {
            Some((_, i)) => i,
            None if root_ready && out.len() + 1 == decls.len() => {
                root_ready = false;
                root_index.unwrap_or_default()
            }
            None => break,
        };
        out.push(next);
        for d in dependents[next].clone() {
            waiting[d] -= 1;
            if waiting[d] == 0 {
                if Some(d) == root_index {
                    root_ready = true;
                } else {
                    ready.insert(key(d));
                }
            }
        }
    }
    if out.len() != decls.len() {
        return Err(Error::Invalid(
            "declarations that refer to one another in a cycle",
        ));
    }
    Ok(out)
}

/// A JSON string, escaped as Lean's JSON writer escapes it.
fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn list(ids: &[u64]) -> String {
    let mut out = String::from("[");
    for (i, id) in ids.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{id}");
    }
    out.push(']');
    out
}

#[derive(Default)]
struct Writer {
    lines: Vec<String>,
    names: BTreeMap<Name, u64>,
    levels: BTreeMap<String, u64>,
    exprs: BTreeMap<String, u64>,
}

impl Writer {
    fn name(&mut self, n: &Name) -> u64 {
        if n.is_empty() {
            return 0;
        }
        if let Some(i) = self.names.get(n) {
            return *i;
        }
        let pre = self.name(&n[..n.len() - 1].to_vec());
        let k = self.names.len() as u64 + 1;
        self.lines.push(match &n[n.len() - 1] {
            NamePart::Str(s) => format!(
                "{{\"in\":{k},\"str\":{{\"pre\":{pre},\"str\":{}}}}}",
                json_string(s)
            ),
            NamePart::Num(i) => format!("{{\"in\":{k},\"num\":{{\"i\":{i},\"pre\":{pre}}}}}"),
        });
        self.names.insert(n.clone(), k);
        k
    }

    fn level(&mut self, body: String) -> u64 {
        if let Some(i) = self.levels.get(&body) {
            return *i;
        }
        let k = self.levels.len() as u64 + 1;
        self.lines.push(format!("{{\"il\":{k},{body}}}"));
        self.levels.insert(body, k);
        k
    }

    /// `before` and `after` are the keys of the line on either side of `"ie"`.
    fn expr(&mut self, before: String, after: String) -> u64 {
        let key = format!("{before}|{after}");
        if let Some(i) = self.exprs.get(&key) {
            return *i;
        }
        let k = self.exprs.len() as u64;
        let mut line = String::from("{");
        line.push_str(&before);
        if !before.is_empty() {
            line.push(',');
        }
        let _ = write!(line, "\"ie\":{k}");
        if !after.is_empty() {
            line.push(',');
            line.push_str(&after);
        }
        line.push('}');
        self.lines.push(line);
        self.exprs.insert(key, k);
        k
    }

    /// Writes the levels and expressions of `k` that `roots` reach, with universe parameters
    /// `uparams`; returns the number of each expression of the table that they reach.
    fn part(
        &mut self,
        k: &Kernel,
        roots: &[usize],
        uparams: &[Name],
        ref_name: &dyn Fn(&Ref) -> Result<Name, Error>,
    ) -> Result<Vec<u64>, Error> {
        let t = &k.table;
        let ups: Vec<u64> = uparams.iter().map(|n| self.name(n)).collect();
        let (live_levels, live_exprs) = reach(t, roots);
        let mut lv: Vec<u64> = vec![0; t.levels.len()];
        for (i, l) in t.levels.iter().enumerate() {
            if !live_levels[i] {
                continue;
            }
            lv[i] = match l {
                Level::Zero => 0,
                Level::Succ(a) => self.level(format!("\"succ\":{}", lv[*a])),
                Level::Max(a, b) => self.level(format!("\"max\":[{},{}]", lv[*a], lv[*b])),
                Level::IMax(a, b) => self.level(format!("\"imax\":[{},{}]", lv[*a], lv[*b])),
                Level::Param(p) => {
                    let n = *ups
                        .get(usize::try_from(*p).unwrap_or(usize::MAX))
                        .ok_or(Error::Invalid("a universe parameter it doesn't have"))?;
                    self.level(format!("\"param\":{n}"))
                }
            };
        }
        let mut ex: Vec<u64> = vec![0; t.exprs.len()];
        for (i, e) in t.exprs.iter().enumerate() {
            if !live_exprs[i] {
                continue;
            }
            let (before, after) = match e {
                Expr::BVar(n) => (format!("\"bvar\":{n}"), String::new()),
                Expr::Sort(l) => (String::new(), format!("\"sort\":{}", lv[*l])),
                Expr::Const(r, ls) => {
                    let n = self.name(&ref_name(r)?);
                    let us: Vec<u64> = ls.iter().map(|l| lv[*l]).collect();
                    (
                        format!("\"const\":{{\"name\":{n},\"us\":{}}}", list(&us)),
                        String::new(),
                    )
                }
                Expr::App(f, a) => (
                    format!("\"app\":{{\"arg\":{},\"fn\":{}}}", ex[*a], ex[*f]),
                    String::new(),
                ),
                Expr::Lam(ty, b) => {
                    let x = self.name(&vec![NamePart::Str("x".into())]);
                    (String::new(), format!("\"lam\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":{x},\"type\":{}}}", ex[*b], ex[*ty]))
                }
                Expr::Forall(ty, b) => {
                    let x = self.name(&vec![NamePart::Str("x".into())]);
                    (format!("\"forallE\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":{x},\"type\":{}}}", ex[*b], ex[*ty]), String::new())
                }
                Expr::Let(ty, v, b) => {
                    let x = self.name(&vec![NamePart::Str("x".into())]);
                    (String::new(), format!("\"letE\":{{\"body\":{},\"name\":{x},\"nondep\":false,\"type\":{},\"value\":{}}}", ex[*b], ex[*ty], ex[*v]))
                }
                Expr::Nat(n) => (String::new(), format!("\"natVal\":{}", json_string(n))),
                Expr::Str(s) => (String::new(), format!("\"strVal\":{}", json_string(s))),
                Expr::Proj(r, idx, s) => {
                    let n = self.name(&ref_name(r)?);
                    (
                        String::new(),
                        format!(
                            "\"proj\":{{\"idx\":{idx},\"struct\":{},\"typeName\":{n}}}",
                            ex[*s]
                        ),
                    )
                }
            };
            ex[i] = self.expr(before, after);
        }
        Ok(ex)
    }

    fn declaration(
        &mut self,
        d: &Decl,
        mode: Mode,
        first: &Kernel,
        second: Option<&Kernel>,
        ref_name: &dyn Fn(&Ref) -> Result<Name, Error>,
    ) -> Result<String, Error> {
        let names: Vec<u64> = d.names.iter().map(|n| self.name(n)).collect();
        let c = names.first().copied().unwrap_or_default();
        let unames = |n: u64| -> Vec<Name> {
            (0..n)
                .map(|i| vec![NamePart::Str(format!("u_{i}"))])
                .collect()
        };
        let lps =
            |w: &mut Self, ns: &[Name]| list(&ns.iter().map(|n| w.name(n)).collect::<Vec<_>>());
        if mode != Mode::Def {
            let ups = unames(first.table.uparams);
            let root = first
                .root()
                .ok_or(Error::Invalid("a goal that isn't an expression"))?;
            let ty = self.part(first, &[root], &ups, ref_name)?[root];
            let lp = lps(self, &ups);
            return Ok(match second {
                None => format!("{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":{lp},\"name\":{c},\"type\":{ty}}}}}"),
                Some(term) => {
                    let r = term.root().ok_or(Error::Invalid("a term that isn't an expression"))?;
                    let v = self.part(term, &[r], &ups, ref_name)?[r];
                    format!("{{\"def\":{{\"all\":[{c}],\"hints\":{{\"regular\":0}},\"levelParams\":{lp},\"name\":{c},\"safety\":\"safe\",\"type\":{ty},\"value\":{v}}}}}")
                }
            });
        }
        let ups = unames(first.table.uparams);
        Ok(match &first.item {
            Item::Def { ty, value, hints } => {
                let ex = self.part(first, &[*ty, *value], &ups, ref_name)?;
                let lp = lps(self, &ups);
                let h = match hints {
                    Hints::Opaque => "\"opaque\"".to_string(),
                    Hints::Abbrev => "\"abbrev\"".to_string(),
                    Hints::Regular(h) => format!("{{\"regular\":{h}}}"),
                };
                format!("{{\"def\":{{\"all\":[{c}],\"hints\":{h},\"levelParams\":{lp},\"name\":{c},\"safety\":\"safe\",\"type\":{},\"value\":{}}}}}", ex[*ty], ex[*value])
            }
            Item::Opaque { ty, value } => {
                let ex = self.part(first, &[*ty, *value], &ups, ref_name)?;
                let lp = lps(self, &ups);
                format!("{{\"opaque\":{{\"all\":[{c}],\"isUnsafe\":false,\"levelParams\":{lp},\"name\":{c},\"type\":{},\"value\":{}}}}}", ex[*ty], ex[*value])
            }
            Item::Axiom { ty } => {
                let ex = self.part(first, &[*ty], &ups, ref_name)?;
                let lp = lps(self, &ups);
                format!("{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":{lp},\"name\":{c},\"type\":{}}}}}", ex[*ty])
            }
            Item::Quot { consts } => {
                let i = names_position(d, first, ref_name)?;
                let q = consts
                    .get(i)
                    .ok_or(Error::Invalid("Quot constants that aren't Lean's"))?;
                let ups: Vec<Name> = ["u", "v"]
                    .iter()
                    .take(usize::try_from(q.uparams).unwrap_or(0))
                    .map(|n| vec![NamePart::Str((*n).into())])
                    .collect();
                let ex = self.part(first, &[q.ty], &ups, ref_name)?;
                let lp = lps(self, &ups);
                let kind = ["type", "ctor", "lift", "ind"][i.min(3)];
                format!("{{\"quot\":{{\"kind\":\"{kind}\",\"levelParams\":{lp},\"name\":{c},\"type\":{}}}}}", ex[q.ty])
            }
            Item::Inductive {
                params,
                types,
                recs,
            } => {
                let roots: Vec<usize> = types
                    .iter()
                    .map(|t| t.ty)
                    .chain(types.iter().flat_map(|t| t.ctors.iter().map(|c| c.ty)))
                    .collect();
                let ex = self.part(first, &roots, &ups, ref_name)?;
                let lp = lps(self, &ups);
                let all = list(&names[..types.len()]);
                let mut ctor_lines = Vec::new();
                let mut type_lines = Vec::new();
                let mut at = types.len();
                for (ti, ty) in types.iter().enumerate() {
                    let ids = &names[at..at + ty.ctors.len()];
                    for (j, ctor) in ty.ctors.iter().enumerate() {
                        ctor_lines.push(format!("{{\"cidx\":{j},\"induct\":{},\"isUnsafe\":false,\"levelParams\":{lp},\"name\":{},\"numFields\":{},\"numParams\":{params},\"type\":{}}}", names[ti], ids[j], ctor.fields, ex[ctor.ty]));
                    }
                    type_lines.push(format!("{{\"all\":{all},\"ctors\":{},\"isRec\":{},\"isReflexive\":{},\"isUnsafe\":false,\"levelParams\":{lp},\"name\":{},\"numIndices\":{},\"numNested\":{},\"numParams\":{params},\"type\":{}}}", list(ids), ty.rec, ty.reflexive, names[ti], ty.indices, ty.nested, ex[ty.ty]));
                    at += ty.ctors.len();
                }
                let mut rec_lines = Vec::new();
                for (ri, r) in recs.iter().enumerate() {
                    let mut rups: Vec<Name> = Vec::new();
                    if r.uparams > first.table.uparams {
                        rups.push(vec![NamePart::Str("u".into())]);
                    }
                    rups.extend(ups.iter().cloned());
                    let roots: Vec<usize> = core::iter::once(r.ty)
                        .chain(r.rules.iter().map(|x| x.rhs))
                        .collect();
                    let rex = self.part(first, &roots, &rups, ref_name)?;
                    let rlp = lps(self, &rups);
                    let mut rules = String::from("[");
                    for (i, rule) in r.rules.iter().enumerate() {
                        let n = self.name(&ref_name(&rule.ctor)?);
                        if i > 0 {
                            rules.push(',');
                        }
                        let _ = write!(
                            rules,
                            "{{\"ctor\":{n},\"nfields\":{},\"rhs\":{}}}",
                            rule.fields, rex[rule.rhs]
                        );
                    }
                    rules.push(']');
                    rec_lines.push(format!("{{\"all\":{all},\"isUnsafe\":false,\"k\":{},\"levelParams\":{rlp},\"name\":{},\"numIndices\":{},\"numMinors\":{},\"numMotives\":{},\"numParams\":{params},\"rules\":{rules},\"type\":{}}}", r.k, names[at + ri], r.indices, r.minors, r.motives, rex[r.ty]));
                }
                format!(
                    "{{\"inductive\":{{\"ctors\":[{}],\"recs\":[{}],\"types\":[{}]}}}}",
                    ctor_lines.join(","),
                    rec_lines.join(","),
                    type_lines.join(",")
                )
            }
            Item::Expr => return Err(Error::Invalid("a definition that isn't well-formed")),
        })
    }
}

/// The position, among its definition's constants, of a `Quot` declaration.
fn names_position(
    d: &Decl,
    k: &Kernel,
    ref_name: &dyn Fn(&Ref) -> Result<Name, Error>,
) -> Result<usize, Error> {
    (0..k.members())
        .position(|i| ref_name(&Ref::Own(i)).ok().as_ref() == d.names.first())
        .ok_or(Error::Invalid("Quot constants that aren't Lean's"))
}
