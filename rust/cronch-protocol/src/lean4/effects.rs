//! The `lean4` binding of `effects` (spec/languages/lean4.md, "Host of Effects"): the host goal
//! that an effects goal derives, and the host expression of each datum and action.

use super::kernel::{canonical, Expr, Item, Kernel, Level, Ref, Table, TableBuilder};
use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
use crate::object::Goal;
use crate::wire::{self, Fields};
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

/// The constants that the binding's expressions name, by their Lean names.
pub const NAMES: [&str; 25] = [
    "Goal",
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
];

/// A host language and the references that the binding's declarations translate to in it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Binding {
    pub language: Hash,
    refs: BTreeMap<&'static str, Ref>,
    string_of_list: Ref,
    char_of_nat: Ref,
}

impl Binding {
    /// The binding in `language`, given the reference of each name of `NAMES` and of the
    /// built-ins `String.ofList` and `Char.ofNat`, as translation gives them.
    pub fn new(language: Hash, reference: impl Fn(&str) -> Option<Ref>) -> Result<Binding, Error> {
        let missing = Error::Invalid("a binding without a reference for one of its constants");
        let mut refs = BTreeMap::new();
        for n in NAMES {
            refs.insert(n, reference(n).ok_or(missing)?);
        }
        Ok(Binding {
            language,
            refs,
            string_of_list: reference("String.ofList").ok_or(missing)?,
            char_of_nat: reference("Char.ofNat").ok_or(missing)?,
        })
    }

    fn c(&self, name: &str) -> T {
        T::Const(self.refs[name], vec![])
    }

    fn c0(&self, name: &str, levels: usize) -> T {
        T::Const(self.refs[name], vec![L::Zero; levels])
    }

    fn str(&self, s: String) -> T {
        T::Str(s, self.string_of_list, self.char_of_nat)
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

/// An action of a machine: a request of operation `operation` of the use at `use_index`, or a
/// halt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    Request {
        use_index: u64,
        operation: String,
        args: Value,
    },
    Halt(Value),
}

/// The host expression `⌜d⌝` of the datum `value`, as a `lean4/expr`.
pub fn datum(value: &Value, binding: &Binding) -> Result<Kernel, Error> {
    kernel(&binding.data(value)?, None)
}

/// The host expression `⌜a⌝` of the action `action`, as a `lean4/expr`.
pub fn action(action: &Action, binding: &Binding) -> Result<Kernel, Error> {
    kernel(&binding.action(action)?, None)
}

impl Binding {
    fn action(&self, action: &Action) -> Result<T, Error> {
        let binding = self;
        Ok(match action {
            Action::Request {
                use_index,
                operation,
                args,
            } => app(
                binding.c("Action.request"),
                vec![
                    binding.nat(*use_index),
                    binding.str(operation.clone()),
                    binding.data(args)?,
                ],
            ),
            Action::Halt(result) => app(binding.c("Action.halt"), vec![binding.data(result)?]),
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
    binding: &Binding,
) -> Result<Goal, Error> {
    if !matches!(machine.item, Item::Expr) || machine.table.uparams != 0 {
        return Err(Error::Invalid(
            "a machine that isn't a lean4/expr without universe parameters",
        ));
    }
    machine.check()?;
    let m = T::Copy(last(machine)?);
    let state = app(binding.c("Machine.State"), vec![m.clone()]);
    let fst_snd = |name: &str, p: T| {
        app(
            binding.c0(name, 2),
            vec![state.clone(), binding.c("Action"), p],
        )
    };
    let mut p = app(
        binding.c("Machine.start"),
        vec![m.clone(), binding.data(input)?],
    );
    for r in responses {
        p = app(
            binding.c("Machine.resume"),
            vec![m.clone(), fst_snd("Prod.fst", p), binding.data(r)?],
        );
    }
    let eq = app(
        T::Const(binding.refs["Eq"], vec![L::One]),
        vec![
            binding.c("Action"),
            fst_snd("Prod.snd", p),
            binding.action(action)?,
        ],
    );
    Ok(Goal {
        language: binding.language,
        spec: kernel(&eq, Some(&machine.table))?.to_value(),
    })
}

/// The host goal that the effects goal `goal` derives in the binding's language: the goal whose
/// `spec` is `Goal U E`, where `U` lists each use's operations and `E` is `ensures`.
pub fn host_goal(goal: &Goal, binding: &Binding) -> Result<Goal, Error> {
    let mut spec = Fields::of(wire::clone_value(&goal.spec), "effects/goal")?;
    if wire::to_link(&spec.required("host")?)? != binding.language {
        return Err(Error::Invalid(
            "an effects goal whose host isn't the binding's language",
        ));
    }
    let ensures = super::kernel_form(&spec.required("ensures")?)?;
    if !matches!(ensures.item, Item::Expr) || ensures.table.uparams != 0 {
        return Err(Error::Invalid(
            "an ensures that isn't a lean4/expr without universe parameters",
        ));
    }
    ensures.check()?;
    let mut uses = Vec::new();
    for u in wire::to_array(spec.required("uses")?)? {
        let mut u = Fields::untyped(match u {
            Value::Map(es) => es,
            _ => return Err(Error::Invalid("a use that isn't a map")),
        });
        let ops = wire::to_array(u.required("operations")?)?
            .into_iter()
            .map(|o| Ok(binding.str(wire::to_text(o)?)))
            .collect::<Result<Vec<_>, Error>>()?;
        uses.push(binding.list(binding.c("String"), ops));
    }
    let list_string = app(binding.c0("List", 1), vec![binding.c("String")]);
    let uses = binding.list(list_string, uses);
    let t = app(binding.c("Goal"), vec![uses, T::Copy(last(&ensures)?)]);
    Ok(Goal {
        language: binding.language,
        spec: kernel(&t, Some(&ensures.table))?.to_value(),
    })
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
}

#[derive(Clone)]
enum T {
    Const(Ref, Vec<L>),
    App(Box<T>, Box<T>),
    Nat(u64, Ref),
    Str(String, Ref, Ref),
    /// The expression at this index of the table that `kernel` is given.
    Copy(usize),
}

fn app(f: T, args: Vec<T>) -> T {
    args.into_iter()
        .fold(f, |f, a| T::App(Box::new(f), Box::new(a)))
}

/// The `lean4/expr` of `t`, whose `Copy` nodes are expressions of `from`, in a canonical table.
fn kernel(t: &T, from: Option<&Table>) -> Result<Kernel, Error> {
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
    })
}

fn add(
    b: &mut TableBuilder,
    t: &T,
    from: Option<&Table>,
    copied: &mut BTreeMap<usize, usize>,
) -> Result<usize, Error> {
    let e = match t {
        T::Const(r, ls) => {
            let ls = ls
                .iter()
                .map(|l| {
                    let zero = b.level(Level::Zero);
                    match l {
                        L::Zero => zero,
                        L::One => b.level(Level::Succ(zero)),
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
        T::Str(s, o, c) => Expr::Str(s.clone(), *o, *c),
        T::Copy(i) => {
            let from = from.ok_or(Error::Invalid("no table to copy an expression from"))?;
            return copy(b, from, *i, copied);
        }
    };
    Ok(b.expr(e))
}

/// Adds the expression `i` of `from`, with what it reaches, and returns its index in `b`.
fn copy(
    b: &mut TableBuilder,
    from: &Table,
    i: usize,
    copied: &mut BTreeMap<usize, usize>,
) -> Result<usize, Error> {
    if let Some(j) = copied.get(&i) {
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
        Expr::App(f, a) => Expr::App(copy(b, from, *f, copied)?, copy(b, from, *a, copied)?),
        Expr::Lam(t, x) => Expr::Lam(copy(b, from, *t, copied)?, copy(b, from, *x, copied)?),
        Expr::Forall(t, x) => Expr::Forall(copy(b, from, *t, copied)?, copy(b, from, *x, copied)?),
        Expr::Let(t, v, x) => Expr::Let(
            copy(b, from, *t, copied)?,
            copy(b, from, *v, copied)?,
            copy(b, from, *x, copied)?,
        ),
        Expr::Nat(n, r) => Expr::Nat(n.clone(), *r),
        Expr::Str(s, o, c) => Expr::Str(s.clone(), *o, *c),
        Expr::Proj(r, n, x) => Expr::Proj(*r, *n, copy(b, from, *x, copied)?),
    };
    let j = b.expr(e);
    copied.insert(i, j);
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
