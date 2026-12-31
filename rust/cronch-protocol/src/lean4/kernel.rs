//! Kernel form: a declaration or expression of Lean's kernel as a table of levels and
//! expressions, each listed once, in which every constant is a reference.

use super::{Name, NamePart};
use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::wire::map;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Ref {
    /// `["def", d]`: the constant that the definition `d` declares.
    Def(Hash),
    /// `["member", d, i]`: the constant at position `i` of the definition `d`.
    Member(Hash, u64),
    /// `["self", i]`: a constant of the definition that holds the reference, by position.
    Own(u64),
    /// `["goal", g]`: the goal `g`, by its statement.
    Goal(Hash),
    /// `["value", c, g]`: the construction `c`, by its value, as a construction of `g`.
    Value(Hash, Hash),
}

impl Ref {
    /// The object whose constant the reference names: a definition, a cited goal, or a
    /// construction cited by value.
    pub fn hash(&self) -> Option<Hash> {
        match self {
            Ref::Def(h) | Ref::Member(h, _) | Ref::Goal(h) | Ref::Value(h, _) => Some(*h),
            Ref::Own(_) => None,
        }
    }

    /// The objects the reference links to.
    pub fn links(&self) -> Vec<Hash> {
        match self {
            Ref::Def(h) | Ref::Member(h, _) | Ref::Goal(h) => vec![*h],
            Ref::Value(c, g) => vec![*c, *g],
            Ref::Own(_) => Vec::new(),
        }
    }
}

/// A level. Each `usize` is the index of an earlier level of the same table.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    Zero,
    Succ(usize),
    Max(usize, usize),
    IMax(usize, usize),
    Param(u64),
}

/// An expression. Each `usize` is the index of an earlier expression of the same table, except
/// the levels of a sort or a constant, which index levels.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Expr {
    BVar(u64),
    Sort(usize),
    Const(Ref, Vec<usize>),
    App(usize, usize),
    Lam(usize, usize),
    Forall(usize, usize),
    Let(usize, usize, usize),
    /// A natural number literal, in decimal, and the reference of the built-in `Nat`.
    Nat(String, Ref),
    /// A string literal, and the references of the built-ins that Lean's kernel unfolds it to:
    /// `builtins::text_names`.
    Str(String, Vec<Ref>),
    /// A byte array literal, and those of `builtins::bytes_names`.
    Bytes(Vec<u8>, Vec<Ref>),
    Proj(Ref, u64, usize),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Table {
    pub uparams: u64,
    pub levels: Vec<Level>,
    pub exprs: Vec<Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Constructor {
    pub name: Name,
    pub ty: usize,
    pub fields: u64,
}

/// The two facts of a type that `lean4` has a place for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Flags {
    pub rec: bool,
    pub reflexive: bool,
}

/// The value of a field that Lean states of a declaration (spec/languages/lean4-facts.md).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fact {
    Bool(bool),
    Text(String),
    Nat(u64),
    Name(Ref),
    /// The index of the expression `["sort", l]`, where `l` is the level.
    Level(usize),
    Expr(usize),
    List(Vec<Fact>),
    Map(Facts),
}

/// The fields that Lean states of one constant and that a form has no other place for, by name.
pub type Facts = BTreeMap<String, Fact>;

/// The facts of `facts` that hold no others, in the ascending bytewise order of their fields.
pub fn leaves(facts: &Facts) -> Vec<&Fact> {
    let mut out = Vec::new();
    let mut stack: Vec<&Fact> = facts.values().rev().collect();
    while let Some(f) = stack.pop() {
        match f {
            Fact::List(fs) => stack.extend(fs.iter().rev()),
            Fact::Map(fs) => stack.extend(fs.values().rev()),
            _ => out.push(f),
        }
    }
    out
}

/// The expressions of the table that `facts` refer to, in order.
pub fn fact_roots(facts: &Facts) -> Vec<usize> {
    leaves(facts)
        .into_iter()
        .filter_map(|f| match f {
            Fact::Level(i) | Fact::Expr(i) => Some(*i),
            _ => None,
        })
        .collect()
}

/// The references that `facts` make, in order.
pub fn fact_refs(facts: &Facts) -> Vec<Ref> {
    leaves(facts)
        .into_iter()
        .filter_map(|f| match f {
            Fact::Name(r) => Some(*r),
            _ => None,
        })
        .collect()
}

/// The fields of each kind of record in an export that a form has a place for, or that every
/// form's declaration has the same value of: any other is a fact.
pub fn shape(record: &str) -> &'static [&'static str] {
    match record {
        "axiom" => &["isUnsafe", "levelParams", "name", "type"],
        "def" => &[
            "all",
            "hints",
            "levelParams",
            "name",
            "safety",
            "type",
            "value",
        ],
        "opaque" => &["all", "isUnsafe", "levelParams", "name", "type", "value"],
        "quot" => &["kind", "levelParams", "name", "type"],
        "types" => &[
            "all",
            "ctors",
            "isUnsafe",
            "levelParams",
            "name",
            "numIndices",
            "numNested",
            "numParams",
            "type",
        ],
        "ctors" => &[
            "cidx",
            "induct",
            "isUnsafe",
            "levelParams",
            "name",
            "numFields",
            "numParams",
            "type",
        ],
        "recs" => &[
            "all",
            "isUnsafe",
            "k",
            "levelParams",
            "name",
            "numIndices",
            "numMinors",
            "numMotives",
            "numParams",
            "rules",
            "type",
        ],
        _ => &[],
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductiveType {
    pub name: Name,
    pub ty: usize,
    pub indices: u64,
    /// Exactly when the form has no facts, among which they are otherwise.
    pub flags: Option<Flags>,
    pub nested: u64,
    pub ctors: Vec<Constructor>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    pub ctor: Ref,
    pub fields: u64,
    pub rhs: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Recursor {
    pub uparams: u64,
    pub ty: usize,
    pub indices: u64,
    pub motives: u64,
    pub minors: u64,
    pub k: bool,
    pub rules: Vec<Rule>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuotConstant {
    pub uparams: u64,
    pub ty: usize,
}

/// What a kernel form holds besides its table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    /// An expression, the last of the table.
    Expr,
    Def {
        ty: usize,
        value: usize,
        hints: Hints,
    },
    Opaque {
        name: Name,
        ty: usize,
        value: usize,
    },
    Axiom {
        name: Name,
        ty: usize,
    },
    Inductive {
        params: u64,
        types: Vec<InductiveType>,
        recs: Vec<Recursor>,
    },
    Quot {
        consts: Vec<QuotConstant>,
    },
}

/// The universe parameter counts of the four `Quot` constants.
pub const QUOT_UPARAMS: [u64; 4] = [1, 1, 2, 1];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Kernel {
    pub table: Table,
    pub item: Item,
    /// In a definition of the family with facts: those of each constant that it declares.
    pub facts: Option<Vec<Facts>>,
}

/// A part of a kernel form: roots that share universe parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    pub uparams: u64,
    pub roots: Vec<usize>,
}

impl Kernel {
    pub fn type_name(&self) -> &'static str {
        match self.item {
            Item::Expr => "lean4/expr",
            Item::Def { .. } => "lean4/def",
            Item::Opaque { .. } => "lean4/opaque",
            Item::Axiom { .. } => "lean4/axiom",
            Item::Inductive { .. } => "lean4/inductive",
            Item::Quot { .. } => "lean4/quot",
        }
    }

    /// The expression of a `lean4/expr`.
    pub fn root(&self) -> Option<usize> {
        match self.item {
            Item::Expr => self.table.exprs.len().checked_sub(1),
            _ => None,
        }
    }

    /// The parts, in the order that the table's canonical traversal and composition visit them:
    /// those of the item, then each constant's facts.
    pub fn parts(&self) -> Vec<Part> {
        let mut parts = self.item_parts();
        for (i, f) in self.facts.iter().flatten().enumerate() {
            parts.push(Part {
                uparams: self.member_uparams(i as u64).unwrap_or(self.table.uparams),
                roots: fact_roots(f),
            });
        }
        parts
    }

    /// The kind of record in an export that each constant it declares is.
    pub fn records(&self) -> Vec<&'static str> {
        match &self.item {
            Item::Expr => vec![],
            Item::Def { .. } => vec!["def"],
            Item::Opaque { .. } => vec!["opaque"],
            Item::Axiom { .. } => vec!["axiom"],
            Item::Quot { consts } => vec!["quot"; consts.len()],
            Item::Inductive { types, recs, .. } => {
                let mut out = vec!["types"; types.len()];
                out.extend(types.iter().flat_map(|t| &t.ctors).map(|_| "ctors"));
                out.extend(recs.iter().map(|_| "recs"));
                out
            }
        }
    }

    fn item_parts(&self) -> Vec<Part> {
        let block = self.table.uparams;
        let one = |roots: Vec<usize>| {
            vec![Part {
                uparams: block,
                roots,
            }]
        };
        match &self.item {
            Item::Expr => one(self.root().into_iter().collect()),
            Item::Def { ty, value, .. } | Item::Opaque { ty, value, .. } => one(vec![*ty, *value]),
            Item::Axiom { ty, .. } => one(vec![*ty]),
            Item::Inductive { types, recs, .. } => {
                let mut roots: Vec<usize> = types.iter().map(|t| t.ty).collect();
                roots.extend(types.iter().flat_map(|t| t.ctors.iter().map(|c| c.ty)));
                let mut parts = one(roots);
                parts.extend(recs.iter().map(|r| {
                    Part {
                        uparams: r.uparams,
                        roots: core::iter::once(r.ty)
                            .chain(r.rules.iter().map(|rule| rule.rhs))
                            .collect(),
                    }
                }));
                parts
            }
            Item::Quot { consts } => consts
                .iter()
                .map(|c| Part {
                    uparams: c.uparams,
                    roots: vec![c.ty],
                })
                .collect(),
        }
    }

    /// The number of constants it declares, which `Ref::Own` positions refer to.
    pub fn members(&self) -> u64 {
        match &self.item {
            Item::Inductive { types, recs, .. } => {
                (types.len() + types.iter().map(|t| t.ctors.len()).sum::<usize>() + recs.len())
                    as u64
            }
            Item::Quot { consts } => consts.len() as u64,
            _ => 0,
        }
    }

    /// The universe parameter count of the member at `position`.
    pub fn member_uparams(&self, position: u64) -> Option<u64> {
        match &self.item {
            Item::Inductive { types, recs, .. } => {
                let declared =
                    (types.len() + types.iter().map(|t| t.ctors.len()).sum::<usize>()) as u64;
                if position < declared {
                    Some(self.table.uparams)
                } else {
                    recs.get(usize::try_from(position - declared).ok()?)
                        .map(|r| r.uparams)
                }
            }
            Item::Quot { consts } => consts
                .get(usize::try_from(position).ok()?)
                .map(|c| c.uparams),
            _ => None,
        }
    }

    /// Every reference, in the order of the rules of its recursors, its facts, then its expressions.
    pub fn refs(&self) -> Vec<Ref> {
        let mut out = Vec::new();
        if let Item::Inductive { recs, .. } = &self.item {
            out.extend(
                recs.iter()
                    .flat_map(|r| r.rules.iter().map(|rule| rule.ctor)),
            );
        }
        out.extend(self.facts.iter().flatten().flat_map(fact_refs));
        for e in &self.table.exprs {
            match e {
                Expr::Const(r, _) | Expr::Proj(r, _, _) | Expr::Nat(_, r) => out.push(*r),
                Expr::Str(_, rs) | Expr::Bytes(_, rs) => out.extend(rs),
                _ => {}
            }
        }
        out
    }

    /// The content hashes of the objects it links to.
    pub fn hashes(&self) -> BTreeSet<Hash> {
        self.refs().iter().flat_map(Ref::links).collect()
    }

    pub fn to_value(&self) -> Value {
        let t = &self.table;
        let mut entries = vec![
            ("type", text(self.type_name())),
            ("uparams", Value::Uint(t.uparams)),
            (
                "levels",
                Value::Array(t.levels.iter().map(level_value).collect()),
            ),
            (
                "exprs",
                Value::Array(t.exprs.iter().map(expr_value).collect()),
            ),
        ];
        let index = |i: &usize| Value::Uint(*i as u64);
        match &self.item {
            Item::Expr => {}
            Item::Def { ty, value, hints } => {
                entries.push(("ty", index(ty)));
                entries.push(("value", index(value)));
                entries.push((
                    "hints",
                    match hints {
                        Hints::Opaque => text("opaque"),
                        Hints::Abbrev => text("abbrev"),
                        Hints::Regular(h) => Value::Uint(*h),
                    },
                ));
            }
            Item::Opaque { name, ty, value } => {
                entries.push(("name", name_value(name)));
                entries.push(("ty", index(ty)));
                entries.push(("value", index(value)));
            }
            Item::Axiom { name, ty } => {
                entries.push(("name", name_value(name)));
                entries.push(("ty", index(ty)));
            }
            Item::Inductive {
                params,
                types,
                recs,
            } => {
                entries.push(("params", Value::Uint(*params)));
                entries.push((
                    "types",
                    Value::Array(
                        types
                            .iter()
                            .map(|ty| {
                                let mut entries = vec![
                                    ("name", name_value(&ty.name)),
                                    ("ty", index(&ty.ty)),
                                    ("indices", Value::Uint(ty.indices)),
                                    ("nested", Value::Uint(ty.nested)),
                                    (
                                        "ctors",
                                        Value::Array(
                                            ty.ctors
                                                .iter()
                                                .map(|c| {
                                                    map(vec![
                                                        ("name", name_value(&c.name)),
                                                        ("ty", index(&c.ty)),
                                                        ("fields", Value::Uint(c.fields)),
                                                    ])
                                                })
                                                .collect(),
                                        ),
                                    ),
                                ];
                                if let Some(f) = ty.flags {
                                    entries.push(("rec", flag(f.rec)));
                                    entries.push(("reflexive", flag(f.reflexive)));
                                }
                                map(entries)
                            })
                            .collect(),
                    ),
                ));
                entries.push((
                    "recs",
                    Value::Array(
                        recs.iter()
                            .map(|r| {
                                map(vec![
                                    ("uparams", Value::Uint(r.uparams)),
                                    ("ty", index(&r.ty)),
                                    ("indices", Value::Uint(r.indices)),
                                    ("motives", Value::Uint(r.motives)),
                                    ("minors", Value::Uint(r.minors)),
                                    ("k", flag(r.k)),
                                    (
                                        "rules",
                                        Value::Array(
                                            r.rules
                                                .iter()
                                                .map(|rule| {
                                                    map(vec![
                                                        ("ctor", ref_value(&rule.ctor)),
                                                        ("fields", Value::Uint(rule.fields)),
                                                        ("rhs", index(&rule.rhs)),
                                                    ])
                                                })
                                                .collect(),
                                        ),
                                    ),
                                ])
                            })
                            .collect(),
                    ),
                ));
            }
            Item::Quot { consts } => entries.push((
                "consts",
                Value::Array(
                    consts
                        .iter()
                        .map(|c| {
                            map(vec![
                                ("uparams", Value::Uint(c.uparams)),
                                ("ty", index(&c.ty)),
                            ])
                        })
                        .collect(),
                ),
            )),
        }
        if let Some(facts) = &self.facts {
            entries.push((
                "facts",
                Value::Array(facts.iter().map(facts_value).collect()),
            ));
        }
        map(entries)
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    /// Reads a kernel form from a typed form's value, with exactly the keys its CDDL gives.
    pub fn from_value(value: &Value) -> Result<Kernel, Error> {
        let mut f = Fields::new(value)?;
        let name = f.text("type")?;
        let table = Table {
            uparams: f.uint("uparams")?,
            levels: f
                .array("levels")?
                .iter()
                .map(level_from)
                .collect::<Result<_, _>>()?,
            exprs: f
                .array("exprs")?
                .iter()
                .map(expr_from)
                .collect::<Result<_, _>>()?,
        };
        let facts: Option<Vec<Facts>> = if name != "lean4/expr" && f.has("facts") {
            Some(
                f.array("facts")?
                    .iter()
                    .map(facts_from)
                    .collect::<Result<_, _>>()?,
            )
        } else {
            None
        };
        let item = match name.as_str() {
            "lean4/expr" => Item::Expr,
            "lean4/def" => Item::Def {
                ty: f.index("ty")?,
                value: f.index("value")?,
                hints: match f.take("hints")? {
                    Value::Uint(h) => Hints::Regular(*h),
                    Value::Text(t) if t == b"opaque" => Hints::Opaque,
                    Value::Text(t) if t == b"abbrev" => Hints::Abbrev,
                    _ => return Err(Error::Invalid("a hint that is none of Lean's")),
                },
            },
            "lean4/opaque" => Item::Opaque {
                name: f.name()?,
                ty: f.index("ty")?,
                value: f.index("value")?,
            },
            "lean4/axiom" => Item::Axiom {
                name: f.name()?,
                ty: f.index("ty")?,
            },
            "lean4/inductive" => Item::Inductive {
                params: f.uint("params")?,
                types: f
                    .array("types")?
                    .iter()
                    .map(|v| {
                        let mut f = Fields::new(v)?;
                        let ty = InductiveType {
                            name: f.name()?,
                            ty: f.index("ty")?,
                            indices: f.uint("indices")?,
                            flags: match facts {
                                Some(_) => None,
                                None => Some(Flags {
                                    rec: f.flag("rec")?,
                                    reflexive: f.flag("reflexive")?,
                                }),
                            },
                            nested: f.uint("nested")?,
                            ctors: f
                                .array("ctors")?
                                .iter()
                                .map(|v| {
                                    let mut f = Fields::new(v)?;
                                    let c = Constructor {
                                        name: f.name()?,
                                        ty: f.index("ty")?,
                                        fields: f.uint("fields")?,
                                    };
                                    f.done().map(|_| c)
                                })
                                .collect::<Result<_, _>>()?,
                        };
                        f.done().map(|_| ty)
                    })
                    .collect::<Result<_, _>>()?,
                recs: f
                    .array("recs")?
                    .iter()
                    .map(|v| {
                        let mut f = Fields::new(v)?;
                        let r = Recursor {
                            uparams: f.uint("uparams")?,
                            ty: f.index("ty")?,
                            indices: f.uint("indices")?,
                            motives: f.uint("motives")?,
                            minors: f.uint("minors")?,
                            k: f.flag("k")?,
                            rules: f
                                .array("rules")?
                                .iter()
                                .map(|v| {
                                    let mut f = Fields::new(v)?;
                                    let rule = Rule {
                                        ctor: ref_from(f.take("ctor")?)?,
                                        fields: f.uint("fields")?,
                                        rhs: f.index("rhs")?,
                                    };
                                    f.done().map(|_| rule)
                                })
                                .collect::<Result<_, _>>()?,
                        };
                        f.done().map(|_| r)
                    })
                    .collect::<Result<_, _>>()?,
            },
            "lean4/quot" => Item::Quot {
                consts: f
                    .array("consts")?
                    .iter()
                    .map(|v| {
                        let mut f = Fields::new(v)?;
                        let c = QuotConstant {
                            uparams: f.uint("uparams")?,
                            ty: f.index("ty")?,
                        };
                        f.done().map(|_| c)
                    })
                    .collect::<Result<_, _>>()?,
            },
            _ => return Err(Error::Invalid("a typed form that isn't lean4's")),
        };
        f.done()?;
        Ok(Kernel { table, item, facts })
    }

    /// Checks everything that the form alone shows: the shape of each node, that each index
    /// refers to an earlier node, that the table is canonical, universe parameters, positions
    /// and the counts of levels passed to its own constants.
    pub fn check(&self) -> Result<(), Error> {
        let t = &self.table;
        for (i, l) in t.levels.iter().enumerate() {
            let ok = match l {
                Level::Zero | Level::Param(_) => true,
                Level::Succ(a) => *a < i,
                Level::Max(a, b) | Level::IMax(a, b) => *a < i && *b < i,
            };
            if !ok {
                return Err(Error::Invalid("a level that refers to a later level"));
            }
        }
        let members = self.members();
        let fixed = self.facts.is_none() && self.item != Item::Expr;
        for (i, e) in t.exprs.iter().enumerate() {
            let earlier = |j: &usize| *j < i;
            let level = |l: &usize| *l < t.levels.len();
            let ok = match e {
                Expr::BVar(_) => true,
                Expr::Sort(l) => level(l),
                Expr::Const(_, ls) => ls.iter().all(level),
                Expr::App(a, b) | Expr::Lam(a, b) | Expr::Forall(a, b) => earlier(a) && earlier(b),
                Expr::Let(a, b, c) => earlier(a) && earlier(b) && earlier(c),
                Expr::Nat(n, _) => is_decimal(n),
                // A definition without facts is in the family whose literals have these. An
                // expression doesn't say its family, and composition finds a wrong one.
                Expr::Str(_, rs) if fixed => rs.len() == 2,
                Expr::Bytes(..) if fixed => false,
                Expr::Str(_, rs) | Expr::Bytes(_, rs) => rs.len() >= 2,
                Expr::Proj(_, _, e) => earlier(e),
            };
            if !ok {
                return Err(Error::Invalid(
                    "an expression that refers to a later node or none",
                ));
            }
            if let Expr::Const(Ref::Own(p), ls) = e {
                if self.member_uparams(*p) != Some(ls.len() as u64) {
                    return Err(Error::Invalid(
                        "a constant of its own definition with the wrong levels",
                    ));
                }
            }
            if let Expr::Proj(Ref::Own(p), _, _) = e {
                if *p >= members {
                    return Err(Error::Invalid("a position its definition doesn't have"));
                }
            }
            let built_ins: &[Ref] = match e {
                Expr::Nat(_, r) => core::slice::from_ref(r),
                Expr::Str(_, rs) | Expr::Bytes(_, rs) => rs,
                _ => &[],
            };
            for r in built_ins {
                match r {
                    Ref::Goal(_) | Ref::Value(_, _) => {
                        return Err(Error::Invalid("a literal whose built-in isn't a constant"))
                    }
                    Ref::Own(p) if *p >= members => {
                        return Err(Error::Invalid("a position its definition doesn't have"))
                    }
                    _ => {}
                }
            }
        }
        self.check_facts()?;
        let parts = self.parts();
        for part in &parts {
            if part.roots.iter().any(|r| *r >= t.exprs.len()) {
                return Err(Error::Invalid("a root that isn't an expression"));
            }
            let (levels, _) = reach(t, &part.roots);
            for (l, live) in t.levels.iter().zip(levels) {
                if let (Level::Param(p), true) = (l, live) {
                    if *p >= part.uparams {
                        return Err(Error::Invalid("a universe parameter it doesn't have"));
                    }
                }
            }
        }
        match &self.item {
            Item::Expr if t.exprs.is_empty() => return Err(Error::Invalid("an empty expression")),
            Item::Inductive { types, recs, .. } => {
                if types.is_empty() {
                    return Err(Error::Invalid("an inductive block with no types"));
                }
                let mut names = BTreeSet::new();
                for n in types.iter().flat_map(|ty| {
                    core::iter::once(&ty.name).chain(ty.ctors.iter().map(|c| &c.name))
                }) {
                    if !names.insert(n) {
                        return Err(Error::Invalid(
                            "an inductive block that gives two constants one name",
                        ));
                    }
                }
                let ctors = types.iter().map(|ty| ty.ctors.len()).sum::<usize>() as u64;
                let types_n = types.len() as u64;
                for r in recs {
                    if r.uparams != t.uparams && r.uparams != t.uparams + 1 {
                        return Err(Error::Invalid(
                            "a recursor with neither its block's universe parameters nor one more",
                        ));
                    }
                    for rule in &r.rules {
                        if let Ref::Own(p) = rule.ctor {
                            if p < types_n || p >= types_n + ctors {
                                return Err(Error::Invalid(
                                    "a rule whose ctor isn't a constructor",
                                ));
                            }
                        }
                    }
                }
            }
            Item::Quot { consts }
                if t.uparams != 0
                    || consts
                        .iter()
                        .map(|c| c.uparams)
                        .ne(QUOT_UPARAMS.iter().copied()) =>
            {
                return Err(Error::Invalid("Quot constants that aren't Lean's"));
            }
            _ => {}
        }
        if !matches!(self.item, Item::Inductive { .. } | Item::Quot { .. })
            && self.refs().iter().any(|r| matches!(r, Ref::Own(_)))
        {
            return Err(Error::Invalid("a position its definition doesn't have"));
        }
        let all_roots: Vec<usize> = parts.iter().flat_map(|p| p.roots.iter().copied()).collect();
        if canonical(t, &all_roots) != (t.levels.clone(), t.exprs.clone()) {
            return Err(Error::Invalid("a table that isn't canonical"));
        }
        Ok(())
    }

    /// Checks that there are facts for each constant, that each is of a field with no other place,
    /// and that a level is one.
    fn check_facts(&self) -> Result<(), Error> {
        let flags = match &self.item {
            Item::Inductive { types, .. } => types.iter().any(|t| t.flags.is_none()),
            _ => false,
        };
        let Some(facts) = &self.facts else {
            return if flags {
                Err(Error::Invalid("a type with neither its flags nor facts"))
            } else {
                Ok(())
            };
        };
        let records = self.records();
        if records.is_empty() || records.len() != facts.len() {
            return Err(Error::Invalid(
                "facts that aren't one map for each constant",
            ));
        }
        for (record, facts) in records.into_iter().zip(facts) {
            if facts.keys().any(|k| shape(record).contains(&k.as_str())) {
                return Err(Error::Invalid("a fact that its form has another place for"));
            }
            for f in leaves(facts) {
                match f {
                    Fact::Level(i) if !matches!(self.table.exprs.get(*i), Some(Expr::Sort(_))) => {
                        return Err(Error::Invalid("a level that isn't a sort's"))
                    }
                    Fact::Name(Ref::Own(p)) if *p >= self.members() => {
                        return Err(Error::Invalid("a position its definition doesn't have"))
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }
}

fn facts_value(facts: &Facts) -> Value {
    map(facts
        .iter()
        .map(|(k, f)| (k.as_str(), fact_value(f)))
        .collect())
}

fn fact_value(f: &Fact) -> Value {
    let tagged = |tag: &str, v: Value| Value::Array(vec![text(tag), v]);
    match f {
        Fact::Bool(b) => flag(*b),
        Fact::Text(s) => text(s),
        Fact::Nat(n) => tagged("nat", Value::Uint(*n)),
        Fact::Name(r) => tagged("name", ref_value(r)),
        Fact::Level(i) => tagged("level", Value::Uint(*i as u64)),
        Fact::Expr(i) => tagged("expr", Value::Uint(*i as u64)),
        Fact::List(fs) => tagged("list", Value::Array(fs.iter().map(fact_value).collect())),
        Fact::Map(fs) => tagged("map", facts_value(fs)),
    }
}

fn facts_from(v: &Value) -> Result<Facts, Error> {
    let Value::Map(entries) = v else {
        return Err(Error::Invalid("facts that aren't a map"));
    };
    entries
        .iter()
        .map(|(k, v)| Ok((string(&Value::Text(k.clone()))?, fact_from(v)?)))
        .collect()
}

fn fact_from(v: &Value) -> Result<Fact, Error> {
    Ok(match v {
        Value::Uint(0) => Fact::Bool(false),
        Value::Uint(1) => Fact::Bool(true),
        Value::Text(_) => Fact::Text(string(v)?),
        Value::Array(items) => match items.as_slice() {
            [Value::Text(tag), v] => match (tag.as_slice(), v) {
                (b"nat", Value::Uint(n)) => Fact::Nat(*n),
                (b"name", r) => Fact::Name(ref_from(r)?),
                (b"level", i) => Fact::Level(index(i)?),
                (b"expr", i) => Fact::Expr(index(i)?),
                (b"list", Value::Array(fs)) => {
                    Fact::List(fs.iter().map(fact_from).collect::<Result<_, _>>()?)
                }
                (b"map", fs) => Fact::Map(facts_from(fs)?),
                _ => return Err(Error::Invalid("a fact of no kind")),
            },
            _ => return Err(Error::Invalid("a fact of no kind")),
        },
        _ => return Err(Error::Invalid("a fact of no kind")),
    })
}

fn flag(b: bool) -> Value {
    Value::Uint(u64::from(b))
}

pub(crate) fn text(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}

fn name_value(n: &Name) -> Value {
    Value::Array(
        n.iter()
            .map(|p| match p {
                NamePart::Str(s) => text(s),
                NamePart::Num(k) => Value::Uint(*k),
            })
            .collect(),
    )
}

fn name_from(v: &Value) -> Result<Name, Error> {
    match v {
        Value::Array(parts) if !parts.is_empty() => parts
            .iter()
            .map(|p| match p {
                Value::Uint(k) => Ok(NamePart::Num(*k)),
                _ => string(p).map(NamePart::Str),
            })
            .collect(),
        _ => Err(Error::Invalid("a name that isn't a list of components")),
    }
}

fn hash_value(h: &Hash) -> Value {
    h.to_link()
}

pub fn ref_value(r: &Ref) -> Value {
    Value::Array(match r {
        Ref::Def(h) => vec![text("def"), hash_value(h)],
        Ref::Member(h, i) => vec![text("member"), hash_value(h), Value::Uint(*i)],
        Ref::Own(i) => vec![text("self"), Value::Uint(*i)],
        Ref::Goal(g) => vec![text("goal"), hash_value(g)],
        Ref::Value(c, g) => vec![text("value"), hash_value(c), hash_value(g)],
    })
}

fn level_value(l: &Level) -> Value {
    let i = |i: &usize| Value::Uint(*i as u64);
    Value::Array(match l {
        Level::Zero => vec![text("zero")],
        Level::Succ(a) => vec![text("succ"), i(a)],
        Level::Max(a, b) => vec![text("max"), i(a), i(b)],
        Level::IMax(a, b) => vec![text("imax"), i(a), i(b)],
        Level::Param(p) => vec![text("param"), Value::Uint(*p)],
    })
}

fn expr_value(e: &Expr) -> Value {
    let i = |i: &usize| Value::Uint(*i as u64);
    Value::Array(match e {
        Expr::BVar(n) => vec![text("bvar"), Value::Uint(*n)],
        Expr::Sort(l) => vec![text("sort"), i(l)],
        Expr::Const(r, ls) => vec![
            text("const"),
            ref_value(r),
            Value::Array(ls.iter().map(i).collect()),
        ],
        Expr::App(f, a) => vec![text("app"), i(f), i(a)],
        Expr::Lam(t, b) => vec![text("lam"), i(t), i(b)],
        Expr::Forall(t, b) => vec![text("forall"), i(t), i(b)],
        Expr::Let(t, v, b) => vec![text("let"), i(t), i(v), i(b)],
        Expr::Nat(n, r) => vec![text("nat"), text(n), ref_value(r)],
        Expr::Str(s, rs) => literal("str", text(s), rs),
        Expr::Bytes(b, rs) => literal("bytes", Value::Bytes(b.clone()), rs),
        Expr::Proj(r, idx, e) => vec![text("proj"), ref_value(r), Value::Uint(*idx), i(e)],
    })
}

fn literal(kind: &str, value: Value, refs: &[Ref]) -> Vec<Value> {
    [text(kind), value]
        .into_iter()
        .chain(refs.iter().map(ref_value))
        .collect()
}

fn refs_from(vs: &[Value]) -> Result<Vec<Ref>, Error> {
    vs.iter().map(ref_from).collect()
}

fn bad() -> Error {
    Error::Invalid("a node that isn't one of lean4's")
}

fn node(v: &Value) -> Result<(&[u8], &[Value]), Error> {
    match v {
        Value::Array(items) => match items.split_first() {
            Some((Value::Text(kind), rest)) => Ok((kind, rest)),
            _ => Err(bad()),
        },
        _ => Err(bad()),
    }
}

fn uint(v: &Value) -> Result<u64, Error> {
    match v {
        Value::Uint(n) => Ok(*n),
        _ => Err(bad()),
    }
}

fn index(v: &Value) -> Result<usize, Error> {
    usize::try_from(uint(v)?).map_err(|_| bad())
}

fn string(v: &Value) -> Result<String, Error> {
    match v {
        Value::Text(t) => String::from_utf8(t.clone()).map_err(|_| Error::NotCanonical),
        _ => Err(bad()),
    }
}

fn hash_from(v: &Value) -> Result<Hash, Error> {
    match v {
        Value::Link(b) => Hash::from_link(b).ok_or(Error::Invalid("a link that isn't a hash")),
        _ => Err(bad()),
    }
}

pub fn ref_from(v: &Value) -> Result<Ref, Error> {
    Ok(match node(v)? {
        (b"def", [h]) => Ref::Def(hash_from(h)?),
        (b"member", [h, i]) => Ref::Member(hash_from(h)?, uint(i)?),
        (b"self", [i]) => Ref::Own(uint(i)?),
        (b"goal", [g]) => Ref::Goal(hash_from(g)?),
        (b"value", [c, g]) => Ref::Value(hash_from(c)?, hash_from(g)?),
        _ => return Err(Error::Invalid("a reference that isn't one of lean4's")),
    })
}

fn level_from(v: &Value) -> Result<Level, Error> {
    Ok(match node(v)? {
        (b"zero", []) => Level::Zero,
        (b"succ", [a]) => Level::Succ(index(a)?),
        (b"max", [a, b]) => Level::Max(index(a)?, index(b)?),
        (b"imax", [a, b]) => Level::IMax(index(a)?, index(b)?),
        (b"param", [p]) => Level::Param(uint(p)?),
        _ => return Err(bad()),
    })
}

fn expr_from(v: &Value) -> Result<Expr, Error> {
    Ok(match node(v)? {
        (b"bvar", [n]) => Expr::BVar(uint(n)?),
        (b"sort", [l]) => Expr::Sort(index(l)?),
        (b"const", [r, Value::Array(ls)]) => Expr::Const(
            ref_from(r)?,
            ls.iter().map(index).collect::<Result<_, _>>()?,
        ),
        (b"app", [f, a]) => Expr::App(index(f)?, index(a)?),
        (b"lam", [t, b]) => Expr::Lam(index(t)?, index(b)?),
        (b"forall", [t, b]) => Expr::Forall(index(t)?, index(b)?),
        (b"let", [t, x, b]) => Expr::Let(index(t)?, index(x)?, index(b)?),
        (b"nat", [n, r]) => Expr::Nat(string(n)?, ref_from(r)?),
        (b"str", [s, rs @ ..]) => Expr::Str(string(s)?, refs_from(rs)?),
        (b"bytes", [Value::Bytes(b), rs @ ..]) => Expr::Bytes(b.clone(), refs_from(rs)?),
        (b"proj", [r, i, e]) => Expr::Proj(ref_from(r)?, uint(i)?, index(e)?),
        _ => return Err(bad()),
    })
}

pub(crate) fn is_decimal(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && (s == "0" || !s.starts_with('0'))
}

/// A map's fields, each taken once; `done` refuses any left over.
struct Fields<'a> {
    entries: Vec<(&'a [u8], &'a Value)>,
}

impl<'a> Fields<'a> {
    fn new(v: &'a Value) -> Result<Self, Error> {
        match v {
            Value::Map(es) => Ok(Fields {
                entries: es.iter().map(|(k, v)| (k.as_slice(), v)).collect(),
            }),
            _ => Err(Error::Invalid("a kernel form that isn't a map")),
        }
    }

    fn take(&mut self, key: &'static str) -> Result<&'a Value, Error> {
        let at = self
            .entries
            .iter()
            .position(|(k, _)| *k == key.as_bytes())
            .ok_or(Error::Missing(key))?;
        Ok(self.entries.remove(at).1)
    }

    fn has(&self, key: &str) -> bool {
        self.entries.iter().any(|(k, _)| *k == key.as_bytes())
    }

    fn uint(&mut self, key: &'static str) -> Result<u64, Error> {
        uint(self.take(key)?)
    }

    fn index(&mut self, key: &'static str) -> Result<usize, Error> {
        index(self.take(key)?)
    }

    fn flag(&mut self, key: &'static str) -> Result<bool, Error> {
        match self.uint(key)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Error::Invalid("a flag that is neither 0 nor 1")),
        }
    }

    fn name(&mut self) -> Result<Name, Error> {
        name_from(self.take("name")?)
    }

    fn text(&mut self, key: &'static str) -> Result<String, Error> {
        string(self.take(key)?)
    }

    fn array(&mut self, key: &'static str) -> Result<&'a [Value], Error> {
        match self.take(key)? {
            Value::Array(items) => Ok(items),
            _ => Err(bad()),
        }
    }

    fn done(self) -> Result<(), Error> {
        if self.entries.is_empty() {
            Ok(())
        } else {
            Err(Error::Invalid(
                "a kernel form with a key its kind doesn't have",
            ))
        }
    }
}

/// The levels and expressions that `roots` reach, which must each be earlier than any node that
/// refers to them.
pub fn reach(t: &Table, roots: &[usize]) -> (Vec<bool>, Vec<bool>) {
    let mut exprs = vec![false; t.exprs.len()];
    let mut levels = vec![false; t.levels.len()];
    for r in roots {
        if let Some(x) = exprs.get_mut(*r) {
            *x = true;
        }
    }
    for i in (0..t.exprs.len()).rev() {
        if !exprs[i] {
            continue;
        }
        let mut mark_l = |l: usize| {
            if let Some(x) = levels.get_mut(l) {
                *x = true;
            }
        };
        let children: &[usize] = match &t.exprs[i] {
            Expr::Sort(l) => {
                mark_l(*l);
                &[]
            }
            Expr::Const(_, ls) => {
                ls.iter().for_each(|l| mark_l(*l));
                &[]
            }
            Expr::App(a, b) | Expr::Lam(a, b) | Expr::Forall(a, b) => &[*a, *b],
            Expr::Let(a, b, c) => &[*a, *b, *c],
            Expr::Proj(_, _, e) => core::slice::from_ref(e),
            Expr::BVar(_) | Expr::Nat(..) | Expr::Str(..) | Expr::Bytes(..) => &[],
        };
        for c in children.iter().copied() {
            if let Some(x) = exprs.get_mut(c) {
                *x = true;
            }
        }
    }
    for i in (0..t.levels.len()).rev() {
        if !levels[i] {
            continue;
        }
        let children: Vec<usize> = match &t.levels[i] {
            Level::Succ(a) => vec![*a],
            Level::Max(a, b) | Level::IMax(a, b) => vec![*a, *b],
            Level::Zero | Level::Param(_) => vec![],
        };
        for c in children {
            if let Some(x) = levels.get_mut(c) {
                *x = true;
            }
        }
    }
    (levels, exprs)
}

/// The canonical table of the nodes that `roots` reach: each listed once, in the order in which
/// a depth-first, post-order traversal first finishes it, visiting an expression's levels before
/// its subexpressions. Every index must refer to an earlier node, as `Kernel::check` ensures
/// first.
pub fn canonical(t: &Table, roots: &[usize]) -> (Vec<Level>, Vec<Expr>) {
    let (levels, exprs, _) = canonical_roots(t, roots);
    (levels, exprs)
}

/// `canonical`, with the index in the canonical table of each of `roots`.
pub fn canonical_roots(t: &Table, roots: &[usize]) -> (Vec<Level>, Vec<Expr>, Vec<usize>) {
    let mut b = Builder::default();
    let mut level_memo: BTreeMap<usize, usize> = BTreeMap::new();
    let mut expr_memo: BTreeMap<usize, usize> = BTreeMap::new();
    let at: Vec<usize> = roots
        .iter()
        .map(|root| b.expr(t, *root, &mut level_memo, &mut expr_memo))
        .collect();
    (b.levels, b.exprs, at)
}

#[derive(Default)]
struct Builder {
    levels: Vec<Level>,
    level_index: BTreeMap<Level, usize>,
    exprs: Vec<Expr>,
    expr_index: BTreeMap<Expr, usize>,
}

enum Visit {
    Enter(usize),
    Exit(usize),
}

impl Builder {
    fn add_level(&mut self, l: Level) -> usize {
        if let Some(i) = self.level_index.get(&l) {
            return *i;
        }
        let i = self.levels.len();
        self.levels.push(l.clone());
        self.level_index.insert(l, i);
        i
    }

    fn add_expr(&mut self, e: Expr) -> usize {
        if let Some(i) = self.expr_index.get(&e) {
            return *i;
        }
        let i = self.exprs.len();
        self.exprs.push(e.clone());
        self.expr_index.insert(e, i);
        i
    }

    fn level(&mut self, t: &Table, root: usize, memo: &mut BTreeMap<usize, usize>) -> usize {
        let mut stack = vec![Visit::Enter(root)];
        while let Some(v) = stack.pop() {
            match v {
                Visit::Enter(i) => {
                    if memo.contains_key(&i) {
                        continue;
                    }
                    stack.push(Visit::Exit(i));
                    let children: Vec<usize> = match t.levels.get(i) {
                        Some(Level::Succ(a)) => vec![*a],
                        Some(Level::Max(a, b) | Level::IMax(a, b)) => vec![*a, *b],
                        _ => vec![],
                    };
                    stack.extend(children.into_iter().rev().map(Visit::Enter));
                }
                Visit::Exit(i) => {
                    if memo.contains_key(&i) {
                        continue;
                    }
                    let at = |j: &usize| memo.get(j).copied().unwrap_or(usize::MAX);
                    let l = match t.levels.get(i) {
                        Some(Level::Zero) | None => Level::Zero,
                        Some(Level::Succ(a)) => Level::Succ(at(a)),
                        Some(Level::Max(a, b)) => Level::Max(at(a), at(b)),
                        Some(Level::IMax(a, b)) => Level::IMax(at(a), at(b)),
                        Some(Level::Param(p)) => Level::Param(*p),
                    };
                    let k = self.add_level(l);
                    memo.insert(i, k);
                }
            }
        }
        memo.get(&root).copied().unwrap_or(usize::MAX)
    }

    fn expr(
        &mut self,
        t: &Table,
        root: usize,
        level_memo: &mut BTreeMap<usize, usize>,
        memo: &mut BTreeMap<usize, usize>,
    ) -> usize {
        let mut stack = vec![Visit::Enter(root)];
        while let Some(v) = stack.pop() {
            match v {
                Visit::Enter(i) => {
                    if memo.contains_key(&i) {
                        continue;
                    }
                    stack.push(Visit::Exit(i));
                    let children: Vec<usize> = match t.exprs.get(i) {
                        Some(Expr::Sort(l)) => {
                            self.level(t, *l, level_memo);
                            vec![]
                        }
                        Some(Expr::Const(_, ls)) => {
                            for l in ls {
                                self.level(t, *l, level_memo);
                            }
                            vec![]
                        }
                        Some(Expr::App(a, b) | Expr::Lam(a, b) | Expr::Forall(a, b)) => {
                            vec![*a, *b]
                        }
                        Some(Expr::Let(a, b, c)) => vec![*a, *b, *c],
                        Some(Expr::Proj(_, _, e)) => vec![*e],
                        _ => vec![],
                    };
                    stack.extend(children.into_iter().rev().map(Visit::Enter));
                }
                Visit::Exit(i) => {
                    if memo.contains_key(&i) {
                        continue;
                    }
                    let at = |j: &usize| memo.get(j).copied().unwrap_or(usize::MAX);
                    let lv = |j: &usize| level_memo.get(j).copied().unwrap_or(usize::MAX);
                    let e = match t.exprs.get(i) {
                        None => Expr::BVar(u64::MAX),
                        Some(e) => match e {
                            Expr::BVar(n) => Expr::BVar(*n),
                            Expr::Sort(l) => Expr::Sort(lv(l)),
                            Expr::Const(r, ls) => Expr::Const(*r, ls.iter().map(lv).collect()),
                            Expr::App(a, b) => Expr::App(at(a), at(b)),
                            Expr::Lam(a, b) => Expr::Lam(at(a), at(b)),
                            Expr::Forall(a, b) => Expr::Forall(at(a), at(b)),
                            Expr::Let(a, b, c) => Expr::Let(at(a), at(b), at(c)),
                            Expr::Nat(n, r) => Expr::Nat(n.clone(), *r),
                            Expr::Str(..) | Expr::Bytes(..) => t.exprs[i].clone(),
                            Expr::Proj(r, idx, e) => Expr::Proj(*r, *idx, at(e)),
                        },
                    };
                    let k = self.add_expr(e);
                    memo.insert(i, k);
                }
            }
        }
        memo.get(&root).copied().unwrap_or(usize::MAX)
    }
}

/// Builds a canonical table from nodes given in any order, as translation does: `level` and
/// `expr` add a node whose children are already added and return its index.
#[derive(Default)]
pub struct TableBuilder {
    inner: Builder,
}

impl TableBuilder {
    pub fn level(&mut self, l: Level) -> usize {
        self.inner.add_level(l)
    }

    pub fn expr(&mut self, e: Expr) -> usize {
        self.inner.add_expr(e)
    }

    pub fn finish(self, uparams: u64) -> Table {
        Table {
            uparams,
            levels: self.inner.levels,
            exprs: self.inner.exprs,
        }
    }
}
