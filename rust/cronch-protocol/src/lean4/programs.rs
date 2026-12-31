//! Programs in `lean4` (spec/languages/lean4.md, "Programs"): the program goal of a list of uses
//! and a property, the uses that a runner reads from one, the expression of each datum and
//! action, and the split of a program goal by a machine into an obligation and a sketch.

use super::builtins::text_names;
use super::kernel::{canonical, Expr, Item, Kernel, Level, Ref, Table, TableBuilder};
use super::Family;
use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
use crate::object::{Construction, Goal, Object};
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

/// The constants that the library's expressions name, by their Lean names.
pub const NAMES: [&str; 32] = [
    "Goal",
    "Machine",
    "Machine.Trace",
    "Event",
    "Allowed",
    "And",
    "Machine.State",
    "Machine.start",
    "Machine.resume",
    "Action",
    "Data",
    "Data.uint",
    "Data.bytes",
    "Data.text",
    "Data.array",
    "Data.map",
    "Action.request",
    "Action.halt",
    "List",
    "List.nil",
    "List.cons",
    "Prod",
    "Prod.mk",
    "String",
    "UInt8",
    "UInt8.ofNat",
    "Prod.fst",
    "Prod.snd",
    "Nat",
    "Eq",
    "Eq.refl",
    "Subtype.mk",
];

/// A language of the family and the references that the library's declarations translate to in it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Library {
    pub language: Hash,
    refs: BTreeMap<&'static str, Ref>,
    /// Those of the built-ins that a string literal names.
    text: Vec<Ref>,
}

impl Library {
    /// The library in `language`, of `family`, given the reference of each name of `NAMES` and of
    /// the built-ins that a string literal names, as translation gives them.
    pub fn new(
        family: Family,
        language: Hash,
        reference: impl Fn(&str) -> Option<Ref>,
    ) -> Result<Library, Error> {
        let missing = Error::Invalid("a library without a reference for one of its constants");
        let mut refs = BTreeMap::new();
        for n in NAMES {
            refs.insert(n, reference(n).ok_or(missing)?);
        }
        Ok(Library {
            language,
            refs,
            text: text_names(family)
                .iter()
                .map(|n| reference(n).ok_or(missing))
                .collect::<Result<_, _>>()?,
        })
    }

    fn c(&self, name: &str) -> T {
        T::Const(self.refs[name], vec![])
    }

    fn c0(&self, name: &str, levels: usize) -> T {
        T::Const(self.refs[name], vec![L::Zero; levels])
    }

    fn str(&self, s: String) -> T {
        T::Str(s, self.text.clone())
    }

    fn nat(&self, n: u64) -> T {
        T::Nat(n, self.refs["Nat"])
    }

    /// `@List.cons.{0} ty x (... (@List.nil.{0} ty))`
    fn list(&self, ty: T, xs: Vec<T>) -> T {
        let nil = app(self.c0("List.nil", 1), vec![ty.clone()]);
        xs.into_iter().rev().fold(nil, |tail, x| {
            app(self.c0("List.cons", 1), vec![ty.clone(), x, tail])
        })
    }

    fn data(&self, value: &Value) -> Result<T, Error> {
        Ok(match value {
            Value::Uint(n) => app(self.c("Data.uint"), vec![self.nat(*n)]),
            Value::Bytes(b) => {
                let bytes = b
                    .iter()
                    .map(|x| app(self.c("UInt8.ofNat"), vec![self.nat(u64::from(*x))]))
                    .collect();
                app(
                    self.c("Data.bytes"),
                    vec![self.list(self.c("UInt8"), bytes)],
                )
            }
            Value::Text(t) => app(self.c("Data.text"), vec![self.str(utf8(t)?)]),
            Value::Array(xs) => {
                let xs = xs.iter().map(|x| self.data(x)).collect::<Result<_, _>>()?;
                app(self.c("Data.array"), vec![self.list(self.c("Data"), xs)])
            }
            Value::Map(kvs) => {
                let pair = app(self.c0("Prod", 2), vec![self.c("String"), self.c("Data")]);
                let kvs = kvs
                    .iter()
                    .map(|(k, v)| {
                        Ok(app(
                            self.c0("Prod.mk", 2),
                            vec![
                                self.c("String"),
                                self.c("Data"),
                                self.str(utf8(k)?),
                                self.data(v)?,
                            ],
                        ))
                    })
                    .collect::<Result<_, Error>>()?;
                app(self.c("Data.map"), vec![self.list(pair, kvs)])
            }
            Value::Link(_) => return Err(Error::Invalid("a link, which is not data")),
        })
    }
}

/// An action of a machine: a request of the operation `operation` of the effect signature whose
/// content hash, in text form, is `signature`, or a halt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    Request {
        signature: String,
        operation: String,
        args: Value,
    },
    Halt(Value),
}

/// The host expression `⌜d⌝` of the datum `value`, as a `lean4/expr`.
pub fn datum(value: &Value, library: &Library) -> Result<Kernel, Error> {
    kernel(&library.data(value)?, &[])
}

/// The host expression `⌜a⌝` of the action `action`, as a `lean4/expr`.
pub fn action(action: &Action, library: &Library) -> Result<Kernel, Error> {
    kernel(&library.action(action)?, &[])
}

impl Library {
    fn action(&self, action: &Action) -> Result<T, Error> {
        Ok(match action {
            Action::Request {
                signature,
                operation,
                args,
            } => app(
                self.c("Action.request"),
                vec![
                    self.str(signature.clone()),
                    self.str(operation.clone()),
                    self.data(args)?,
                ],
            ),
            Action::Halt(result) => app(self.c("Action.halt"), vec![self.data(result)?]),
        })
    }
}

/// The goal that the machine `machine` (a `lean4/expr`), started with `input` and resumed with
/// each of `responses` in turn, takes the action `action` next: with `p0 = m.start ⌜input⌝` and
/// `pk = m.resume pj.1 ⌜rk⌝`, the goal `pn.2 = ⌜action⌝`.
pub fn step_goal(
    machine: &Kernel,
    input: &Value,
    responses: &[Value],
    action: &Action,
    library: &Library,
) -> Result<Goal, Error> {
    let m = T::Copy(0, machine_expr(machine)?);
    let state = app(library.c("Machine.State"), vec![m.clone()]);
    let fst_snd = |name: &str, p: T| {
        app(
            library.c0(name, 2),
            vec![state.clone(), library.c("Action"), p],
        )
    };
    let mut p = app(
        library.c("Machine.start"),
        vec![m.clone(), library.data(input)?],
    );
    for r in responses {
        p = app(
            library.c("Machine.resume"),
            vec![m.clone(), fst_snd("Prod.fst", p), library.data(r)?],
        );
    }
    let eq = app(
        T::Const(library.refs["Eq"], vec![L::One]),
        vec![
            library.c("Action"),
            fst_snd("Prod.snd", p),
            library.action(action)?,
        ],
    );
    Ok(Goal {
        language: library.language,
        spec: kernel(&eq, &[&machine.table])?.to_value(),
    })
}

/// The construction `@Eq.refl.{1} Action ⌜action⌝`, which a checker accepts against a step goal
/// (Section 10.4) exactly when `action` is the machine's next action.
pub fn step_construction(action: &Action, library: &Library) -> Result<Construction, Error> {
    let refl = app(
        T::Const(library.refs["Eq.refl"], vec![L::One]),
        vec![library.c("Action"), library.action(action)?],
    );
    Ok(Construction {
        term: kernel(&refl, &[])?.to_value(),
    })
}

/// The uses of a program goal: the content hash of each effect signature, in text form, with the
/// names of the operations it may request.
pub type Uses = Vec<(String, Vec<String>)>;

/// The program goal of `uses` and the property `property` (a `lean4/expr`): the goal whose `spec`
/// is `@Goal U P`, where `U` lists each use as `(signature, [operation, ...])`.
pub fn goal(
    uses: &[(String, Vec<String>)],
    property: &Kernel,
    library: &Library,
) -> Result<Goal, Error> {
    if !matches!(property.item, Item::Expr) || property.table.uparams != 0 {
        return Err(Error::Invalid(
            "a property that isn't a lean4/expr without universe parameters",
        ));
    }
    property.check()?;
    let string = || library.c("String");
    let list_string = app(library.c0("List", 1), vec![string()]);
    let pair = app(library.c0("Prod", 2), vec![string(), list_string.clone()]);
    let uses = uses
        .iter()
        .map(|(signature, operations)| {
            let operations = operations.iter().map(|o| library.str(o.clone())).collect();
            app(
                library.c0("Prod.mk", 2),
                vec![
                    string(),
                    list_string.clone(),
                    library.str(signature.clone()),
                    library.list(string(), operations),
                ],
            )
        })
        .collect();
    let t = app(
        library.c("Goal"),
        vec![library.list(pair, uses), T::Copy(0, last(property)?)],
    );
    Ok(Goal {
        language: library.language,
        spec: kernel(&t, &[&property.table])?.to_value(),
    })
}

/// The uses of `program`, if it is a program goal: the goal that `goal` forms from some uses and
/// some property. A runner refuses every other goal.
pub fn uses(program: &Goal, library: &Library) -> Result<Uses, Error> {
    let not = Error::Invalid("a goal that isn't a program goal");
    if program.language != library.language {
        return Err(not);
    }
    let k = super::kernel_form(&program.spec).map_err(|_| not)?;
    if !matches!(k.item, Item::Expr) {
        return Err(not);
    }
    let t = &k.table;
    let root = last(&k).map_err(|_| not)?;
    // `@Goal U P`: read U, then check that the goal formed from it and P is `goal` itself.
    let (head, args) = spine(t, root);
    if args.len() != 2 || !is_const(t, head, library.refs["Goal"]) {
        return Err(not);
    }
    let mut out = Vec::new();
    for pair in list(t, args[0], library).ok_or(not)? {
        let (head, args) = spine(t, pair);
        if args.len() != 4 || !is_const(t, head, library.refs["Prod.mk"]) {
            return Err(not);
        }
        let operations = list(t, args[3], library)
            .ok_or(not)?
            .into_iter()
            .map(|o| text(t, o).ok_or(not))
            .collect::<Result<_, _>>()?;
        out.push((text(t, args[2]).ok_or(not)?, operations));
    }
    let property = sub(&k, args[1]);
    if goal(&out, &property, library).ok().as_ref() != Some(program) {
        return Err(not);
    }
    Ok(out)
}

/// The machine of the program `program` (Section 10.4): `m`, if its term is
/// `@Subtype.mk.{u} T P m h`. A runner refuses every other construction.
pub fn machine(program: &Construction, library: &Library) -> Result<Kernel, Error> {
    let not = Error::Invalid("a construction that isn't Subtype.mk of a machine and a proof");
    let k = super::kernel_form(&program.term).map_err(|_| not)?;
    if !matches!(k.item, Item::Expr) {
        return Err(not);
    }
    let (head, args) = spine(&k.table, last(&k).map_err(|_| not)?);
    if args.len() != 4 || !is_const(&k.table, head, library.refs["Subtype.mk"]) {
        return Err(not);
    }
    Ok(sub(&k, args[2]))
}

/// The obligation of the machine `machine` (a `lean4/expr`) against the program goal `program`
/// `@Goal U P` (Section 10.5): the goal
/// `∀ input : Data, ∀ t : List Event, Machine.Trace m input t → And (Allowed U t) (P input t)`.
pub fn obligation(program: &Goal, machine: &Kernel, library: &Library) -> Result<Goal, Error> {
    let (goal, uses, property) = parts(program, library)?;
    let m = machine_expr(machine)?;
    let safe = library.safe(T::Copy(1, m), T::Copy(0, uses), T::Copy(0, property));
    Ok(Goal {
        language: library.language,
        spec: kernel(&safe, &[&goal.table, &machine.table])?.to_value(),
    })
}

/// The sketch of the machine `machine` against the program goal `program` (Section 10.5): the
/// construction `@Subtype.mk.{2} Machine (fun m => ∀ input t, ...) m h`, where `h` cites the
/// obligation `obligation(program, machine)` as its one hole.
pub fn sketch(program: &Goal, machine: &Kernel, library: &Library) -> Result<Construction, Error> {
    let hole = Object::Goal(obligation(program, machine, library)?).content_hash();
    let (goal, uses, property) = parts(program, library)?;
    let m = machine_expr(machine)?;
    let predicate = T::Lam(
        Box::new(library.c("Machine")),
        Box::new(library.safe(T::BVar(2), T::Copy(0, uses), T::Copy(0, property))),
    );
    let term = app(
        T::Const(library.refs["Subtype.mk"], vec![L::Two]),
        vec![
            library.c("Machine"),
            predicate,
            T::Copy(1, m),
            T::Const(Ref::Goal(hole), vec![]),
        ],
    );
    Ok(Construction {
        term: kernel(&term, &[&goal.table, &machine.table])?.to_value(),
    })
}

impl Library {
    /// `∀ input : Data, ∀ t : List Event, Machine.Trace m input t → And (Allowed U t) (P input t)`,
    /// where `m` is the machine as it reads under the three binders.
    fn safe(&self, m: T, uses: T, property: T) -> T {
        let forall = |ty: T, body: T| T::Forall(Box::new(ty), Box::new(body));
        let trace = app(self.c("Machine.Trace"), vec![m, T::BVar(1), T::BVar(0)]);
        let holds = app(
            self.c("And"),
            vec![
                app(self.c("Allowed"), vec![uses, T::BVar(1)]),
                app(property, vec![T::BVar(2), T::BVar(1)]),
            ],
        );
        forall(
            self.c("Data"),
            forall(
                app(self.c0("List", 1), vec![self.c("Event")]),
                forall(trace, holds),
            ),
        )
    }
}

/// The kernel form of the program goal `program`, with the indices of its `U` and `P`.
fn parts(program: &Goal, library: &Library) -> Result<(Kernel, usize, usize), Error> {
    uses(program, library)?;
    let not = Error::Invalid("a goal that isn't a program goal");
    let k = super::kernel_form(&program.spec).map_err(|_| not)?;
    let (_, args) = spine(&k.table, last(&k)?);
    match args.as_slice() {
        [u, p] => Ok((k, *u, *p)),
        _ => Err(not),
    }
}

/// The index of the expression of `machine`, a closed `lean4/expr`.
fn machine_expr(machine: &Kernel) -> Result<usize, Error> {
    if !matches!(machine.item, Item::Expr) || machine.table.uparams != 0 {
        return Err(Error::Invalid(
            "a machine that isn't a lean4/expr without universe parameters",
        ));
    }
    machine.check()?;
    last(machine)
}

/// The head of the application `e` and its arguments, in order.
fn spine(t: &Table, mut e: usize) -> (usize, Vec<usize>) {
    let mut args = Vec::new();
    while let Some(Expr::App(f, a)) = t.exprs.get(e) {
        args.push(*a);
        e = *f;
    }
    args.reverse();
    (e, args)
}

fn is_const(t: &Table, e: usize, r: Ref) -> bool {
    matches!(t.exprs.get(e), Some(Expr::Const(c, _)) if *c == r)
}

fn text(t: &Table, e: usize) -> Option<String> {
    match t.exprs.get(e) {
        Some(Expr::Str(s, _)) => Some(s.clone()),
        _ => None,
    }
}

/// The elements of the list `@List.cons _ x0 (... (@List.nil _))`.
fn list(t: &Table, mut e: usize, library: &Library) -> Option<Vec<usize>> {
    let mut out = Vec::new();
    loop {
        let (head, args) = spine(t, e);
        if args.len() == 3 && is_const(t, head, library.refs["List.cons"]) {
            out.push(args[1]);
            e = args[2];
        } else if args.len() == 1 && is_const(t, head, library.refs["List.nil"]) {
            return Some(out);
        } else {
            return None;
        }
    }
}

/// The expression `e` of `k` as a `lean4/expr` of its own.
fn sub(k: &Kernel, e: usize) -> Kernel {
    let (levels, exprs) = canonical(&k.table, &[e]);
    Kernel {
        table: Table {
            uparams: k.table.uparams,
            levels,
            exprs,
        },
        item: Item::Expr,
        facts: None,
    }
}

/// The index of the expression of a `lean4/expr`: the last of its table.
fn last(k: &Kernel) -> Result<usize, Error> {
    k.table
        .exprs
        .len()
        .checked_sub(1)
        .ok_or(Error::Invalid("an expression with an empty table"))
}

fn utf8(b: &[u8]) -> Result<String, Error> {
    String::from_utf8(b.to_vec()).map_err(|_| Error::Invalid("a text string that isn't UTF-8"))
}

#[derive(Clone)]
enum L {
    Zero,
    One,
    Two,
}

#[derive(Clone)]
enum T {
    Const(Ref, Vec<L>),
    App(Box<T>, Box<T>),
    Nat(u64, Ref),
    Str(String, Vec<Ref>),
    BVar(u64),
    Lam(Box<T>, Box<T>),
    Forall(Box<T>, Box<T>),
    /// The expression at an index (the second) of one of the tables that `kernel` is given (the
    /// first).
    Copy(usize, usize),
}

fn app(f: T, args: Vec<T>) -> T {
    args.into_iter()
        .fold(f, |f, a| T::App(Box::new(f), Box::new(a)))
}

/// The `lean4/expr` of `t`, whose `Copy` nodes are expressions of `from`, in a canonical table.
fn kernel(t: &T, from: &[&Table]) -> Result<Kernel, Error> {
    let mut b = TableBuilder::default();
    let mut copied = BTreeMap::new();
    let root = add(&mut b, t, from, &mut copied)?;
    let table = b.finish(0);
    let (levels, exprs) = canonical(&table, &[root]);
    Ok(Kernel {
        table: Table {
            uparams: 0,
            levels,
            exprs,
        },
        item: Item::Expr,
        facts: None,
    })
}

fn add(
    b: &mut TableBuilder,
    t: &T,
    from: &[&Table],
    copied: &mut BTreeMap<(usize, usize), usize>,
) -> Result<usize, Error> {
    let e = match t {
        T::Const(r, ls) => {
            let ls = ls
                .iter()
                .map(|l| {
                    let zero = b.level(Level::Zero);
                    let one = b.level(Level::Succ(zero));
                    match l {
                        L::Zero => zero,
                        L::One => one,
                        L::Two => b.level(Level::Succ(one)),
                    }
                })
                .collect();
            Expr::Const(*r, ls)
        }
        T::App(f, a) => {
            let f = add(b, f, from, copied)?;
            let a = add(b, a, from, copied)?;
            Expr::App(f, a)
        }
        T::Nat(n, r) => Expr::Nat(n.to_string(), *r),
        T::Str(s, rs) => Expr::Str(s.clone(), rs.clone()),
        T::BVar(i) => Expr::BVar(*i),
        T::Lam(ty, x) => Expr::Lam(add(b, ty, from, copied)?, add(b, x, from, copied)?),
        T::Forall(ty, x) => Expr::Forall(add(b, ty, from, copied)?, add(b, x, from, copied)?),
        T::Copy(n, i) => {
            let table = from
                .get(*n)
                .ok_or(Error::Invalid("no table to copy an expression from"))?;
            return copy(b, table, *n, *i, copied);
        }
    };
    Ok(b.expr(e))
}

/// Adds the expression `i` of `from`, the table numbered `n`, with what it reaches, and returns
/// its index in `b`.
fn copy(
    b: &mut TableBuilder,
    from: &Table,
    n: usize,
    i: usize,
    copied: &mut BTreeMap<(usize, usize), usize>,
) -> Result<usize, Error> {
    if let Some(j) = copied.get(&(n, i)) {
        return Ok(*j);
    }
    let missing = Error::Invalid("an index past the end of its table");
    let e = match from.exprs.get(i).ok_or(missing)? {
        Expr::BVar(n) => Expr::BVar(*n),
        Expr::Sort(l) => Expr::Sort(copy_level(b, from, *l)?),
        Expr::Const(r, ls) => Expr::Const(
            *r,
            ls.iter()
                .map(|l| copy_level(b, from, *l))
                .collect::<Result<_, _>>()?,
        ),
        Expr::App(f, a) => Expr::App(copy(b, from, n, *f, copied)?, copy(b, from, n, *a, copied)?),
        Expr::Lam(t, x) => Expr::Lam(copy(b, from, n, *t, copied)?, copy(b, from, n, *x, copied)?),
        Expr::Forall(t, x) => {
            Expr::Forall(copy(b, from, n, *t, copied)?, copy(b, from, n, *x, copied)?)
        }
        Expr::Let(t, v, x) => Expr::Let(
            copy(b, from, n, *t, copied)?,
            copy(b, from, n, *v, copied)?,
            copy(b, from, n, *x, copied)?,
        ),
        Expr::Nat(n, r) => Expr::Nat(n.clone(), *r),
        Expr::Str(s, rs) => Expr::Str(s.clone(), rs.clone()),
        Expr::Bytes(b, rs) => Expr::Bytes(b.clone(), rs.clone()),
        Expr::Proj(r, k, x) => Expr::Proj(*r, *k, copy(b, from, n, *x, copied)?),
    };
    let j = b.expr(e);
    copied.insert((n, i), j);
    Ok(j)
}

fn copy_level(b: &mut TableBuilder, from: &Table, l: usize) -> Result<usize, Error> {
    let missing = Error::Invalid("an index past the end of its table");
    let l = match from.levels.get(l).ok_or(missing)? {
        Level::Zero => Level::Zero,
        Level::Succ(a) => Level::Succ(copy_level(b, from, *a)?),
        Level::Max(x, y) => Level::Max(copy_level(b, from, *x)?, copy_level(b, from, *y)?),
        Level::IMax(x, y) => Level::IMax(copy_level(b, from, *x)?, copy_level(b, from, *y)?),
        Level::Param(p) => Level::Param(*p),
    };
    Ok(b.level(l))
}
