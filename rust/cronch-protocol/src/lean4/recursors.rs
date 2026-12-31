//! A block's recursors as Lean's kernel derives them under the names that composition gives
//! (spec/languages/lean4.md, "Recursors"). Lean's kernel drops `optParam`, `autoParam`,
//! `outParam` and `semiOutParam` from the type of each variable it binds while deriving a
//! recursor. Composition names any definition with the same reference as one of them by that
//! name, so a block whose recursors Lean derived under another name, such as
//! `Lean.Order.FlatOrder.rel` over `FlatOrder`, has them dropped here.

use super::builtins::Builtin;
use super::kernel::{canonical_roots, Expr, Fact, Item, Kernel, Recursor, Ref, Rule, Table};
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

/// The block `k` with its recursors as Lean's kernel derives them, or `None` if that is `k`
/// itself because its table refers to none of the four.
pub fn as_derived(k: &Kernel, builtins: &[Builtin]) -> Option<Kernel> {
    let Item::Inductive {
        params,
        types,
        recs,
    } = &k.item
    else {
        return None;
    };
    let mut arity: BTreeMap<Ref, usize> = BTreeMap::new();
    for b in builtins {
        let n = match b.name.as_str() {
            "optParam" | "autoParam" => 2,
            "outParam" | "semiOutParam" => 1,
            _ => continue,
        };
        arity.entry(b.reference).or_insert(n);
    }
    if !k
        .table
        .exprs
        .iter()
        .any(|e| matches!(e, Expr::Const(r, _) if arity.contains_key(r)))
    {
        return None;
    }
    let mut d = Derive {
        arity: &arity,
        index: k
            .table
            .exprs
            .iter()
            .enumerate()
            .map(|(i, e)| (e.clone(), i))
            .collect(),
        exprs: k.table.exprs.clone(),
        params: *params,
    };
    let recs: Vec<Recursor> = recs.iter().map(|r| d.recursor(r)).collect();

    // The table made canonical again, with the same roots in the same order.
    let mut out = Kernel {
        table: Table {
            exprs: d.exprs,
            ..k.table.clone()
        },
        item: Item::Inductive {
            params: *params,
            types: types.clone(),
            recs,
        },
        facts: k.facts.clone(),
    };
    let roots: Vec<usize> = out.parts().into_iter().flat_map(|p| p.roots).collect();
    let (levels, exprs, at) = canonical_roots(&out.table, &roots);
    out.table.levels = levels;
    out.table.exprs = exprs;
    let mut at = at.into_iter();
    let mut next = || at.next().unwrap_or(usize::MAX);
    if let Item::Inductive { types, recs, .. } = &mut out.item {
        for t in types.iter_mut() {
            t.ty = next();
        }
        for c in types.iter_mut().flat_map(|t| &mut t.ctors) {
            c.ty = next();
        }
        for r in recs {
            r.ty = next();
            for rule in &mut r.rules {
                rule.rhs = next();
            }
        }
    }
    for f in out.facts.iter_mut().flatten().flat_map(|f| f.values_mut()) {
        move_roots(f, &mut next);
    }
    Some(out)
}

/// Gives each expression that `f` refers to its next index, in order.
fn move_roots(f: &mut Fact, next: &mut dyn FnMut() -> usize) {
    match f {
        Fact::Level(i) | Fact::Expr(i) => *i = next(),
        Fact::List(fs) => fs.iter_mut().for_each(|f| move_roots(f, next)),
        Fact::Map(fs) => fs.values_mut().for_each(|f| move_roots(f, next)),
        _ => {}
    }
}

struct Derive<'a> {
    arity: &'a BTreeMap<Ref, usize>,
    index: BTreeMap<Expr, usize>,
    exprs: Vec<Expr>,
    params: u64,
}

impl Derive<'_> {
    fn add(&mut self, e: Expr) -> usize {
        if let Some(i) = self.index.get(&e) {
            return *i;
        }
        self.exprs.push(e.clone());
        self.index.insert(e, self.exprs.len() - 1);
        self.exprs.len() - 1
    }

    /// The head of `e` and its arguments, first argument first.
    fn spine(&self, mut e: usize) -> (usize, Vec<usize>) {
        let mut args = Vec::new();
        while let Expr::App(f, a) = self.exprs[e] {
            args.push(a);
            e = f;
        }
        args.reverse();
        (e, args)
    }

    /// Lean's `consumeTypeAnnotations`: `optParam A d` and `autoParam A t` are `A`, and so are
    /// `outParam A` and `semiOutParam A`, repeatedly.
    fn consume(&self, mut e: usize) -> usize {
        loop {
            let (head, args) = self.spine(e);
            match &self.exprs[head] {
                Expr::Const(r, _) if self.arity.get(r) == Some(&args.len()) => e = args[0],
                _ => return e,
            }
        }
    }

    /// `e` with the domain of each of its first `n` binders (all if `None`; foralls, or lambdas
    /// if `lam`) replaced by `f(self, position, binders in scope, domain)`, and its body by
    /// `body(self, binders in scope, body)`. `depth` binders are in scope at `e`.
    fn binders(
        &mut self,
        e: usize,
        lam: bool,
        n: Option<u64>,
        depth: u64,
        f: &mut dyn FnMut(&mut Self, u64, u64, usize) -> usize,
        body: &mut dyn FnMut(&mut Self, u64, usize) -> usize,
    ) -> usize {
        let mut domains = Vec::new();
        let mut at = e;
        while n.is_none_or(|n| (domains.len() as u64) < n) {
            match (&self.exprs[at], lam) {
                (Expr::Forall(d, b), false) | (Expr::Lam(d, b), true) => {
                    domains.push(*d);
                    at = *b;
                }
                _ => break,
            }
        }
        let k = domains.len() as u64;
        let mut out = body(self, depth + k, at);
        let domains: Vec<usize> = domains
            .into_iter()
            .enumerate()
            .map(|(i, d)| f(self, i as u64, depth + i as u64, d))
            .collect();
        for d in domains.into_iter().rev() {
            out = self.add(if lam {
                Expr::Lam(d, out)
            } else {
                Expr::Forall(d, out)
            });
        }
        out
    }

    /// Every binder of `e` consumed.
    fn all(&mut self, e: usize, lam: bool, depth: u64) -> usize {
        self.binders(
            e,
            lam,
            None,
            depth,
            &mut |s, _, _, d| s.consume(d),
            &mut |_, _, b| b,
        )
    }

    /// A minor premise's type: each field's binder consumed, and each induction hypothesis's
    /// binder with every binder of its type. A hypothesis's type ends in an application of a
    /// motive, the binders at positions `motives` from the outside.
    fn minor(&mut self, e: usize, depth: u64, motives: (u64, u64)) -> usize {
        self.binders(
            e,
            false,
            None,
            depth,
            &mut |s, _, scope, d| {
                let d = s.consume(d);
                let mut end = d;
                let mut inner = 0;
                while let Expr::Forall(_, b) = s.exprs[end] {
                    end = b;
                    inner += 1;
                }
                let (head, _) = s.spine(end);
                let hypothesis = match s.exprs[head] {
                    Expr::BVar(i) => {
                        let scope = scope + inner;
                        i < scope && (motives.0..motives.1).contains(&(scope - 1 - i))
                    }
                    _ => false,
                };
                if hypothesis {
                    s.all(d, false, scope)
                } else {
                    d
                }
            },
            &mut |_, _, b| b,
        )
    }

    /// The outer binders of a recursor's type (foralls) or of a rule (lambdas): its parameters,
    /// motives and minor premises, then `rest` more.
    fn outer(
        &mut self,
        e: usize,
        lam: bool,
        r: &Recursor,
        rest: u64,
        body: &mut dyn FnMut(&mut Self, u64, usize) -> usize,
    ) -> usize {
        let p = self.params;
        let motives = (p, p + r.motives);
        let minors = p + r.motives + r.minors;
        self.binders(
            e,
            lam,
            Some(minors + rest),
            0,
            &mut |s, i, depth, d| {
                let d = s.consume(d);
                if i < motives.0 || i >= minors {
                    d
                } else if i < motives.1 {
                    s.all(d, false, depth)
                } else {
                    s.minor(d, depth, motives)
                }
            },
            body,
        )
    }

    fn recursor(&mut self, r: &Recursor) -> Recursor {
        let ty = self.outer(r.ty, false, r, r.indices + 1, &mut |_, _, b| b);
        let rules = r
            .rules
            .iter()
            .map(|rule| {
                // The body is a minor premise applied to the fields and to the induction
                // hypotheses, each a lambda over the binders of its type.
                let rhs = self.outer(rule.rhs, true, r, rule.fields, &mut |s, depth, b| {
                    let (head, args) = s.spine(b);
                    let mut out = head;
                    for a in args {
                        let a = if matches!(s.exprs[a], Expr::Lam(..)) {
                            s.all(a, true, depth)
                        } else {
                            a
                        };
                        out = s.add(Expr::App(out, a));
                    }
                    out
                });
                Rule {
                    rhs,
                    ..rule.clone()
                }
            })
            .collect();
        Recursor {
            ty,
            rules,
            ..r.clone()
        }
    }
}
