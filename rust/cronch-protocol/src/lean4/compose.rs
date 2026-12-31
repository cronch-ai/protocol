//! Kernel composition (spec/languages/lean4.md, "Kernel Composition" and "Export Lines"): the
//! export, in the format of lean4export (<https://github.com/leanprover/lean4export>), of a
//! kernel-form construction and everything it reaches.

use super::builtins::{Builtin, Role};
use super::kernel::{reach, Expr, Hints, Item, Kernel, Level, Ref};
use super::recursors;
use super::{kernel_form, Name, NamePart, Release};
use crate::error::Error;
use crate::hash::Hash;
use crate::names::Composed;
use crate::object::{Construction, Goal, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write;

/// How an object is involved in a composition, by its content hash.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// The construction `C`, checked against the goal with this content hash.
    Root(Hash),
    /// A definition.
    Def,
    /// A construction cited by value, as a construction of the goal with this content hash.
    Value(Hash),
    /// A cited goal to which the filling assigns the construction with this content hash.
    Filled(Hash),
    /// A cited goal that the filling leaves open: an axiom of its type.
    Open,
}

impl Mode {
    /// Whether the constant is named for a cited goal.
    fn cited(self) -> bool {
        matches!(self, Mode::Filled(_) | Mode::Open)
    }

    /// The key of the constant: a construction's is its pair with the goal it is a construction
    /// of, any other object's its content hash alone.
    fn key(self, h: Hash) -> Key {
        match self {
            Mode::Root(g) | Mode::Value(g) => (h, Some(g)),
            _ => (h, None),
        }
    }
}

/// A constant of a composition: an object's content hash and, for a construction, the content
/// hash of the goal it is a construction of. One construction of two goals is two constants.
type Key = (Hash, Option<Hash>);

/// The name of the constant with `key`, for a construction or another object's own constant:
/// `<c>.<g>` for the construction `c` of the goal `g`, `<h>` otherwise.
fn key_name(key: &Key) -> Name {
    let mut n = vec![NamePart::Str(crate::names::name(&key.0))];
    if let Some(g) = key.1 {
        n.push(NamePart::Str(crate::names::name(&g)));
    }
    n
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
    /// The construction and goal composed, which `objects` needn't hold.
    root: BTreeMap<Hash, Object>,
    language: Hash,
    /// The base language, in which the built-ins are declared: an object in it may be involved
    /// in composing an object of any language of `lean4`.
    base: Hash,
}

impl Objects<'_> {
    fn get(&self, h: &Hash) -> Option<&Object> {
        self.root.get(h).or_else(|| self.objects.get(h))
    }

    fn construction(&self, h: &Hash) -> Result<&Construction, Error> {
        match self.get(h) {
            Some(Object::Construction(c)) => Ok(c),
            Some(_) => Err(Error::Invalid("a reference to an object of the wrong kind")),
            None => Err(Error::Invalid("an object that is missing")),
        }
    }

    fn form(&self, language: &Hash, form: &crate::cbor::Value) -> Result<Kernel, Error> {
        if *language != self.language && *language != self.base {
            return Err(Error::Invalid("an object in another language"));
        }
        let k = kernel_form(form)?;
        k.check()?;
        Ok(k)
    }

    fn goal_form(&self, g: &Goal) -> Result<Kernel, Error> {
        let k = self.form(&g.language, &g.spec)?;
        if !matches!(k.item, Item::Expr) {
            return Err(Error::Invalid("a goal that isn't well-formed"));
        }
        Ok(k)
    }

    fn goal(&self, h: &Hash) -> Result<Kernel, Error> {
        match self.get(h) {
            Some(Object::Goal(g)) => self.goal_form(g),
            Some(_) => Err(Error::Invalid("a reference to an object of the wrong kind")),
            None => Err(Error::Invalid("an object that is missing")),
        }
    }

    fn term(&self, c: &Construction, goal: &Kernel) -> Result<Kernel, Error> {
        let k = kernel_form(&c.term)?;
        k.check()?;
        if !matches!(k.item, Item::Expr) || k.table.uparams != goal.table.uparams {
            return Err(Error::Invalid(
                "a term that isn't an expression of its goal's",
            ));
        }
        Ok(k)
    }

    fn definition(&self, h: &Hash) -> Result<Kernel, Error> {
        match self.get(h) {
            Some(Object::Definition(d)) => {
                let k = self.form(&d.language, &d.body)?;
                if matches!(k.item, Item::Expr)
                    || k.refs().iter().any(|r| matches!(r, Ref::Goal(_)))
                {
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
    key: Key,
    names: Vec<Name>,
    needs: BTreeSet<Name>,
}

type Forms = BTreeMap<Key, (Kernel, Option<Kernel>)>;

/// What a composition is of: a construction and the goal it is checked against, or the
/// definition with a content hash.
#[derive(Clone, Copy)]
pub enum Root<'a> {
    Construction(&'a Construction, &'a Goal),
    Definition(Hash),
}

impl Root<'_> {
    fn hash(&self) -> Hash {
        match self {
            Root::Construction(c, _) => c.content_hash(),
            Root::Definition(h) => *h,
        }
    }
}

/// The objects involved in composing `root`, how each is involved, and its forms: a definition's
/// body; or the type and, unless it is an open cited goal, the value of a declaration.
fn involve(
    root: Root,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<(BTreeMap<Key, Mode>, Forms), Error> {
    let mut own = BTreeMap::new();
    let (language, start) = match root {
        Root::Construction(c, g) => {
            let gh = g.content_hash();
            own.insert(c.content_hash(), Object::Construction(c.clone()));
            own.insert(gh, Object::Goal(g.clone()));
            (g.language, Mode::Root(gh))
        }
        Root::Definition(h) => match objects.get(&h) {
            Some(Object::Definition(d)) => (d.language, Mode::Def),
            _ => return Err(Error::Invalid("a definition that is missing")),
        },
    };
    let store = Objects {
        objects,
        root: own,
        language,
        base: Object::Language(super::base()).content_hash(),
    };
    let mut modes: BTreeMap<Key, Mode> = BTreeMap::new();
    let mut forms: Forms = BTreeMap::new();
    let mut stack: Vec<(Hash, Mode)> = vec![(root.hash(), start)];
    while let Some((h, mode)) = stack.pop() {
        let key = mode.key(h);
        match modes.get(&key) {
            // `C` cited by value as a construction of `G` is the constant `C` itself.
            Some(p) if *p == mode || matches!((p, mode), (Mode::Root(_), Mode::Value(_))) => {
                continue
            }
            Some(_) => return Err(Error::Invalid("a reference to an object of the wrong kind")),
            None => {}
        }
        modes.insert(key, mode);
        let (first, second) = match mode {
            Mode::Def => (store.definition(&h)?, None),
            Mode::Open => (store.goal(&h)?, None),
            Mode::Root(g) | Mode::Value(g) => {
                let goal = store.goal(&g)?;
                let term = store.term(store.construction(&h)?, &goal)?;
                (goal, Some(term))
            }
            Mode::Filled(c) => {
                let goal = store.goal(&h)?;
                let term = store.term(store.construction(&c)?, &goal)?;
                (goal, Some(term))
            }
        };
        for k in core::iter::once(&first).chain(second.as_ref()) {
            for r in k.refs() {
                match r {
                    Ref::Def(x) | Ref::Member(x, _) => stack.push((x, Mode::Def)),
                    Ref::Value(c, g) => stack.push((c, Mode::Value(g))),
                    Ref::Goal(g) => match filling.get(&g) {
                        Some(filler) => stack.push((g, Mode::Filled(*filler))),
                        None => stack.push((g, Mode::Open)),
                    },
                    Ref::Own(_) => {}
                }
            }
        }
        forms.insert(key, (first, second));
    }
    for (first, second) in forms.values() {
        for k in core::iter::once(first).chain(second.as_ref()) {
            check_kind_refs(k, &forms, &modes)?;
        }
    }
    Ok((modes, forms))
}

/// The cited goals that composition leaves open, by their content hashes.
fn open(modes: &BTreeMap<Key, Mode>) -> BTreeSet<Hash> {
    modes
        .iter()
        .filter(|(_, m)| **m == Mode::Open)
        .map(|(k, _)| k.0)
        .collect()
}

fn axioms_of(modes: &BTreeMap<Key, Mode>, forms: &Forms, builtins: &[Builtin]) -> BTreeSet<Hash> {
    modes
        .iter()
        .filter(|(k, m)| {
            **m == Mode::Def
                && matches!(forms[*k].0.item, Item::Axiom { .. })
                && !builtins
                    .iter()
                    .any(|b| b.role == Role::Axiom && b.reference == Ref::Def(k.0))
        })
        .map(|(k, _)| k.0)
        .collect()
}

/// The axioms involved in composing `root` that aren't the built-in table's. The axioms of the
/// open holes are not among them, since they aren't `lean4/axiom` definitions.
pub fn axioms(
    root: Root,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    builtins: &[Builtin],
) -> Result<Composed<BTreeSet<Hash>>, Error> {
    let (modes, forms) = involve(root, objects, filling)?;
    let formed = axioms_of(&modes, &forms, builtins);
    Ok(Composed {
        formed,
        open: open(&modes),
    })
}

/// The export of `root`, a kernel-form construction or definition, from `objects`, which holds
/// every object it reaches, and `filling`, which gives the content hash of the construction that
/// fills each hole, by its goal's content hash. `release` is the release that checks it. With it,
/// what `axioms` gives.
pub fn export(
    root: Root,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    release: &Release,
    builtins: &[Builtin],
) -> Result<(Composed<String>, BTreeSet<Hash>), Error> {
    let (modes, mut forms) = involve(root, objects, filling)?;
    let axioms = axioms_of(&modes, &forms, builtins);
    for (first, _) in forms.values_mut() {
        if let Some(k) = recursors::as_derived(first, builtins) {
            *first = k;
        }
    }
    let last = match root {
        Root::Construction(c, g) => Some(key_name(&(c.content_hash(), Some(g.content_hash())))),
        Root::Definition(_) => None,
    };
    let mut builtin_names: BTreeMap<Ref, Name> = BTreeMap::new();
    for b in builtins {
        builtin_names
            .entry(b.reference)
            .or_insert_with(|| str_name(&b.name));
    }

    // Names.
    let constant_name = |h: &Hash, position: Option<u64>| -> Result<Name, Error> {
        let r = match position {
            None => Ref::Def(*h),
            Some(i) => Ref::Member(*h, i),
        };
        if let Some(n) = builtin_names.get(&r) {
            return Ok(n.clone());
        }
        if modes.get(&(*h, None)).is_some_and(|m| m.cited()) {
            return Ok(key_name(&(*h, None)));
        }
        let mut n = key_name(&(*h, None));
        let (k, _) = forms
            .get(&(*h, None))
            .ok_or(Error::Invalid("an object that is missing"))?;
        match (position, &k.item) {
            (Some(i), _) => n.extend(
                member_suffix(k, i)
                    .ok_or(Error::Invalid("a position its definition doesn't have"))?,
            ),
            (None, Item::Opaque { name, .. } | Item::Axiom { name, .. }) => {
                n.extend(name.iter().cloned())
            }
            _ => {}
        }
        Ok(n)
    };
    let ref_name = |r: &Ref, own: &Hash| -> Result<Name, Error> {
        match r {
            Ref::Own(i) => constant_name(own, Some(*i)),
            Ref::Def(h) => constant_name(h, None),
            Ref::Value(c, g) => Ok(key_name(&(*c, Some(*g)))),
            Ref::Member(h, i) => constant_name(h, Some(*i)),
            Ref::Goal(g) => Ok(vec![NamePart::Str(crate::names::name(g))]),
        }
    };
    // A literal names the built-in it unfolds to; the reference must be that built-in's.
    let built_in = |r: &Ref, own: &Hash, want: &str| -> Result<Name, Error> {
        let n = ref_name(r, own)?;
        if n != str_name(want) {
            return Err(Error::Invalid(
                "a literal whose reference isn't its built-in",
            ));
        }
        Ok(n)
    };

    // Declarations, and their order.
    let mut decls: Vec<Decl> = Vec::new();
    for (key, mode) in &modes {
        let h = &key.0;
        let (first, second) = &forms[key];
        let names: Vec<Name> = match (&first.item, mode) {
            (Item::Inductive { .. } | Item::Quot { .. }, Mode::Def) => (0..first.members())
                .map(|i| constant_name(h, Some(i)))
                .collect::<Result<_, _>>()?,
            (_, Mode::Root(_) | Mode::Value(_)) => vec![key_name(key)],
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
                    Expr::Nat(_, r) => {
                        needs.insert(built_in(r, h, "Nat")?);
                    }
                    Expr::Str(_, a, b) => {
                        needs.insert(built_in(a, h, "String.ofList")?);
                        needs.insert(built_in(b, h, "Char.ofNat")?);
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
                    key: *key,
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
            key: *key,
            names,
            needs,
        });
    }
    let order = order(&decls, last.as_ref())?;

    // Lines.
    let mut w = Writer::default();
    let mut decl_lines: Vec<String> = Vec::new();
    for i in order {
        let d = &decls[i];
        let mode = modes[&d.key];
        let (first, second) = &forms[&d.key];
        decl_lines
            .push(w.declaration(d, mode, first, second.as_ref(), &|r| ref_name(r, &d.key.0))?);
    }
    let mut out = format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"lean4export\",\"version\":\"3.1.0\"}},\"format\":{{\"version\":\"3.1.0\"}},\"lean\":{{\"githash\":{},\"version\":{}}}}}}}\n",
        json_string(&release.commit),
        json_string(&release.name)
    );
    for line in w.lines.iter().chain(&decl_lines) {
        out.push_str(line);
        out.push('\n');
    }
    let export = Composed {
        formed: out,
        open: open(&modes),
    };
    Ok((export, axioms))
}

/// Checks that each `def` and `member` reference of a definition names a definition of its kind.
fn check_kind_refs(k: &Kernel, forms: &Forms, modes: &BTreeMap<Key, Mode>) -> Result<(), Error> {
    for r in k.refs() {
        let ok = match r {
            Ref::Def(h) => matches!(
                forms.get(&(h, None)).map(|f| &f.0.item),
                Some(Item::Def { .. } | Item::Opaque { .. } | Item::Axiom { .. })
            ),
            Ref::Member(h, i) => forms.get(&(h, None)).is_some_and(|f| {
                matches!(f.0.item, Item::Inductive { .. } | Item::Quot { .. }) && i < f.0.members()
            }),
            Ref::Value(c, g) => matches!(
                modes.get(&(c, Some(g))),
                Some(Mode::Value(_) | Mode::Root(_))
            ),
            Ref::Goal(g) => modes.get(&(g, None)).is_some_and(|m| m.cited()),
            Ref::Own(_) => true,
        };
        if !ok {
            return Err(Error::Invalid("a reference to an object of the wrong kind"));
        }
    }
    Ok(())
}

/// The components after the object's own name of the member at `position`: a type's or
/// constructor's own name, and a recursor's type's name followed by `rec` or `rec_k`.
fn member_suffix(k: &Kernel, position: u64) -> Option<Vec<NamePart>> {
    match &k.item {
        Item::Inductive { types, recs, .. } => {
            let mut i = usize::try_from(position).ok()?;
            if let Some(ty) = types.get(i) {
                return Some(ty.name.clone());
            }
            i -= types.len();
            for ty in types {
                if let Some(c) = ty.ctors.get(i) {
                    return Some(c.name.clone());
                }
                i -= ty.ctors.len();
            }
            let (ty, rec) = if i < types.len().min(recs.len()) {
                (types.get(i)?, String::from("rec"))
            } else if i < recs.len() {
                (types.first()?, format!("rec_{}", i - types.len() + 1))
            } else {
                return None;
            };
            let mut n = ty.name.clone();
            n.push(NamePart::Str(rec));
            Some(n)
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
            // An inductive's own names are not among its needs, so a declaration that needs
            // itself is a cycle: a goal filled by a construction that cites it.
            if p == i {
                return Err(Error::Invalid(
                    "declarations that refer to one another in a cycle",
                ));
            }
            waiting[i] += 1;
            dependents[p].push(i);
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
                Expr::Nat(n, _) => (String::new(), format!("\"natVal\":{}", json_string(n))),
                Expr::Str(s, _, _) => (String::new(), format!("\"strVal\":{}", json_string(s))),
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
            Item::Opaque { ty, value, .. } => {
                let ex = self.part(first, &[*ty, *value], &ups, ref_name)?;
                let lp = lps(self, &ups);
                format!("{{\"opaque\":{{\"all\":[{c}],\"isUnsafe\":false,\"levelParams\":{lp},\"name\":{c},\"type\":{},\"value\":{}}}}}", ex[*ty], ex[*value])
            }
            Item::Axiom { ty, .. } => {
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
