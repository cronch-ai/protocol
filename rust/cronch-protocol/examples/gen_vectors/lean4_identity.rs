//! The identity hashes of the Lean 4 language definition (spec/languages/lean4.md, Section 6).
//!
//! Each vector gives an elaborated type in the format of lean4export
//! (<https://github.com/leanprover/lean4export>). The first are exports that Lean 4.35.0 and
//! lean4export 3.1.0 wrote; the rest are written by hand in the same format.

use super::Json;
use cronch_protocol::lean4::{self, ElaboratedType, Expr, Level, Name, NamePart};
use serde_json::json;
use std::collections::BTreeMap;

const LEAN: &str = "lean4@4.35.0";

/// `∀ n : Nat, n + 0 = n`, as Lean 4.35.0 exported it.
const ADD_ZERO: &str = r#"
{"in": 1, "str": {"pre": 0, "str": "Nat"}}
{"il": 1, "succ": 0}
{"const": {"name": 1, "us": []}, "ie": 1}
{"in": 4, "str": {"pre": 0, "str": "n"}}
{"bvar": 0, "ie": 5}
{"in": 12, "str": {"pre": 0, "str": "Eq"}}
{"in": 24, "str": {"pre": 0, "str": "HAdd"}}
{"in": 33, "str": {"pre": 24, "str": "hAdd"}}
{"in": 40, "str": {"pre": 0, "str": "instHAdd"}}
{"in": 101, "str": {"pre": 0, "str": "instAddNat"}}
{"in": 102, "str": {"pre": 0, "str": "OfNat"}}
{"in": 110, "str": {"pre": 102, "str": "ofNat"}}
{"in": 111, "str": {"pre": 0, "str": "instOfNatNat"}}
{"const": {"name": 110, "us": [0]}, "ie": 823}
{"app": {"arg": 1, "fn": 823}, "ie": 824}
{"ie": 825, "natVal": "0"}
{"app": {"arg": 825, "fn": 824}, "ie": 826}
{"const": {"name": 111, "us": []}, "ie": 827}
{"app": {"arg": 825, "fn": 827}, "ie": 828}
{"app": {"arg": 828, "fn": 826}, "ie": 829}
{"const": {"name": 12, "us": [1]}, "ie": 2140}
{"app": {"arg": 1, "fn": 2140}, "ie": 2443}
{"const": {"name": 33, "us": [0, 0, 0]}, "ie": 3563}
{"app": {"arg": 1, "fn": 3563}, "ie": 3564}
{"app": {"arg": 1, "fn": 3564}, "ie": 3565}
{"app": {"arg": 1, "fn": 3565}, "ie": 3566}
{"const": {"name": 40, "us": [0]}, "ie": 3567}
{"app": {"arg": 1, "fn": 3567}, "ie": 3568}
{"const": {"name": 101, "us": []}, "ie": 3569}
{"app": {"arg": 3569, "fn": 3568}, "ie": 3570}
{"app": {"arg": 3570, "fn": 3566}, "ie": 3571}
{"app": {"arg": 5, "fn": 3571}, "ie": 5761}
{"app": {"arg": 829, "fn": 5761}, "ie": 7764}
{"app": {"arg": 7764, "fn": 2443}, "ie": 7765}
{"app": {"arg": 5, "fn": 7765}, "ie": 7766}
{"forallE": {"binderInfo": "default", "body": 7766, "name": 4, "type": 1}, "ie": 7767}
"#;

/// `1 + 1 = 2`, as Lean 4.35.0 exported it.
const ONE_PLUS_ONE: &str = r#"
{"in": 1, "str": {"pre": 0, "str": "Eq"}}
{"in": 15, "str": {"pre": 0, "str": "Nat"}}
{"il": 3, "succ": 0}
{"const": {"name": 15, "us": []}, "ie": 43}
{"in": 24, "str": {"pre": 0, "str": "HAdd"}}
{"in": 33, "str": {"pre": 24, "str": "hAdd"}}
{"in": 40, "str": {"pre": 0, "str": "instHAdd"}}
{"in": 101, "str": {"pre": 0, "str": "instAddNat"}}
{"in": 102, "str": {"pre": 0, "str": "OfNat"}}
{"in": 110, "str": {"pre": 102, "str": "ofNat"}}
{"in": 111, "str": {"pre": 0, "str": "instOfNatNat"}}
{"const": {"name": 110, "us": [0]}, "ie": 823}
{"app": {"arg": 43, "fn": 823}, "ie": 824}
{"const": {"name": 111, "us": []}, "ie": 827}
{"ie": 891, "natVal": "1"}
{"app": {"arg": 891, "fn": 824}, "ie": 892}
{"app": {"arg": 891, "fn": 827}, "ie": 893}
{"app": {"arg": 893, "fn": 892}, "ie": 894}
{"ie": 935, "natVal": "2"}
{"app": {"arg": 935, "fn": 824}, "ie": 936}
{"app": {"arg": 935, "fn": 827}, "ie": 937}
{"app": {"arg": 937, "fn": 936}, "ie": 938}
{"const": {"name": 1, "us": [3]}, "ie": 2140}
{"app": {"arg": 43, "fn": 2140}, "ie": 2443}
{"const": {"name": 33, "us": [0, 0, 0]}, "ie": 3563}
{"app": {"arg": 43, "fn": 3563}, "ie": 3564}
{"app": {"arg": 43, "fn": 3564}, "ie": 3565}
{"app": {"arg": 43, "fn": 3565}, "ie": 3566}
{"const": {"name": 40, "us": [0]}, "ie": 3567}
{"app": {"arg": 43, "fn": 3567}, "ie": 3568}
{"const": {"name": 101, "us": []}, "ie": 3569}
{"app": {"arg": 3569, "fn": 3568}, "ie": 3570}
{"app": {"arg": 3570, "fn": 3566}, "ie": 3571}
{"app": {"arg": 894, "fn": 3571}, "ie": 7764}
{"app": {"arg": 894, "fn": 7764}, "ie": 7765}
{"app": {"arg": 7765, "fn": 2443}, "ie": 7766}
{"app": {"arg": 938, "fn": 7766}, "ie": 7767}
"#;

/// `True`, as Lean 4.35.0 exported it.
const TRUE: &str = r#"
{"in": 1, "str": {"pre": 0, "str": "True"}}
{"const": {"name": 1, "us": []}, "ie": 1}
"#;

/// `let p := (1, 2); (fun x : Nat => x) p.1 = 1`, whose `p.1` Lean elaborates to `Prod.fst`.
const LET_FUN: &str = r#"
{"in": 1, "str": {"pre": 0, "str": "Prod"}}
{"in": 6, "str": {"pre": 1, "str": "mk"}}
{"bvar": 0, "ie": 16}
{"in": 14, "str": {"pre": 0, "str": "Nat"}}
{"il": 7, "succ": 0}
{"const": {"name": 14, "us": []}, "ie": 44}
{"in": 22, "str": {"pre": 0, "str": "OfNat"}}
{"in": 23, "str": {"pre": 0, "str": "x"}}
{"in": 34, "str": {"pre": 22, "str": "ofNat"}}
{"in": 36, "str": {"pre": 0, "str": "instOfNatNat"}}
{"in": 37, "str": {"pre": 0, "str": "Eq"}}
{"in": 46, "str": {"pre": 1, "str": "fst"}}
{"in": 48, "str": {"pre": 0, "str": "p"}}
{"const": {"name": 1, "us": [0, 0]}, "ie": 161}
{"app": {"arg": 44, "fn": 161}, "ie": 162}
{"app": {"arg": 44, "fn": 162}, "ie": 163}
{"const": {"name": 6, "us": [0, 0]}, "ie": 164}
{"app": {"arg": 44, "fn": 164}, "ie": 165}
{"app": {"arg": 44, "fn": 165}, "ie": 166}
{"const": {"name": 34, "us": [0]}, "ie": 167}
{"app": {"arg": 44, "fn": 167}, "ie": 168}
{"ie": 169, "natVal": "1"}
{"app": {"arg": 169, "fn": 168}, "ie": 170}
{"const": {"name": 36, "us": []}, "ie": 171}
{"app": {"arg": 169, "fn": 171}, "ie": 172}
{"app": {"arg": 172, "fn": 170}, "ie": 173}
{"app": {"arg": 173, "fn": 166}, "ie": 174}
{"ie": 175, "natVal": "2"}
{"app": {"arg": 175, "fn": 168}, "ie": 176}
{"app": {"arg": 175, "fn": 171}, "ie": 177}
{"app": {"arg": 177, "fn": 176}, "ie": 178}
{"app": {"arg": 178, "fn": 174}, "ie": 179}
{"const": {"name": 37, "us": [7]}, "ie": 180}
{"app": {"arg": 44, "fn": 180}, "ie": 181}
{"ie": 182, "lam": {"binderInfo": "default", "body": 16, "name": 23, "type": 44}}
{"const": {"name": 46, "us": [0, 0]}, "ie": 183}
{"app": {"arg": 44, "fn": 183}, "ie": 184}
{"app": {"arg": 44, "fn": 184}, "ie": 185}
{"app": {"arg": 16, "fn": 185}, "ie": 186}
{"app": {"arg": 186, "fn": 182}, "ie": 187}
{"app": {"arg": 187, "fn": 181}, "ie": 188}
{"app": {"arg": 173, "fn": 188}, "ie": 189}
{"ie": 190, "letE": {"body": 189, "name": 48, "nondep": false, "type": 163, "value": 179}}
"#;

fn lines(text: &str) -> Vec<Json> {
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

/// An export written by hand: each method adds an entry and returns its id.
#[derive(Default)]
struct Export {
    lines: Vec<Json>,
    names: BTreeMap<Vec<String>, u64>,
    levels: u64,
    exprs: u64,
}

impl Export {
    fn name(&mut self, dotted: &str) -> u64 {
        let mut pre = 0;
        let mut parts = Vec::new();
        for part in dotted.split('.') {
            parts.push(part.to_string());
            if let Some(id) = self.names.get(&parts) {
                pre = *id;
                continue;
            }
            let id = self.names.len() as u64 + 1;
            self.lines
                .push(json!({"in": id, "str": {"pre": pre, "str": part}}));
            self.names.insert(parts.clone(), id);
            pre = id;
        }
        pre
    }

    fn level(&mut self, entry: Json) -> u64 {
        self.levels += 1;
        let mut line = entry;
        line["il"] = json!(self.levels);
        self.lines.push(line);
        self.levels
    }

    fn expr(&mut self, entry: Json) -> u64 {
        let id = self.exprs;
        self.exprs += 1;
        let mut line = entry;
        line["ie"] = json!(id);
        self.lines.push(line);
        id
    }

    fn constant(&mut self, dotted: &str, us: &[u64]) -> u64 {
        let name = self.name(dotted);
        self.expr(json!({"const": {"name": name, "us": us}}))
    }

    fn app(&mut self, f: u64, args: &[u64]) -> u64 {
        args.iter()
            .fold(f, |f, a| self.expr(json!({"app": {"fn": f, "arg": a}})))
    }

    fn forall(&mut self, binder: &str, info: &str, ty: u64, body: u64) -> u64 {
        let name = self.name(binder);
        self.expr(json!({"forallE": {"name": name, "binderInfo": info, "type": ty, "body": body}}))
    }

    fn nat(&mut self) -> u64 {
        self.constant("Nat", &[])
    }

    /// The literal `n : Nat`, as Lean elaborates it: `@OfNat.ofNat Nat n (instOfNatNat n)`.
    fn numeral(&mut self, n: u64) -> u64 {
        let nat = self.nat();
        let raw = self.expr(json!({"natVal": n.to_string()}));
        let of_nat = self.constant("OfNat.ofNat", &[0]);
        let inst = self.constant("instOfNatNat", &[]);
        let inst = self.app(inst, &[raw]);
        self.app(of_nat, &[nat, raw, inst])
    }

    /// `@Eq.{1} Nat a b`.
    fn nat_eq(&mut self, a: u64, b: u64) -> u64 {
        let one = self.level(json!({"succ": 0}));
        let eq = self.constant("Eq", &[one]);
        let nat = self.nat();
        self.app(eq, &[nat, a, b])
    }

    /// `@f.{0} Nat inst a b`, for a relation `f` on `Nat` with its instance `inst`.
    fn nat_relation(&mut self, f: &str, inst: &str, a: u64, b: u64) -> u64 {
        let f = self.constant(f, &[0]);
        let nat = self.nat();
        let inst = self.constant(inst, &[]);
        self.app(f, &[nat, inst, a, b])
    }
}

/// An export by hand, and its root and universe parameters.
fn by_hand(build: impl FnOnce(&mut Export) -> u64, params: &[&str]) -> (Vec<Json>, u64, Vec<u64>) {
    let mut e = Export::default();
    let params: Vec<u64> = params.iter().map(|p| e.name(p)).collect();
    let root = build(&mut e);
    (e.lines, root, params)
}

/// The elaborated type that an export states, with `root` as its type.
pub fn read(lines: &[Json], root: u64, params: &[u64]) -> ElaboratedType {
    let mut names: BTreeMap<u64, Name> = BTreeMap::from([(0, Vec::new())]);
    let mut level_index: BTreeMap<u64, usize> = BTreeMap::from([(0, 0)]);
    let mut expr_index: BTreeMap<u64, usize> = BTreeMap::new();
    let mut t = ElaboratedType {
        level_params: Vec::new(),
        levels: vec![Level::Zero],
        exprs: Vec::new(),
    };
    let id = |v: &Json| v.as_u64().unwrap();
    for line in lines {
        if let Some(n) = line.get("in") {
            let (pre, part) = match (line.get("str"), line.get("num")) {
                (Some(s), _) => (
                    id(&s["pre"]),
                    NamePart::Str(s["str"].as_str().unwrap().into()),
                ),
                (_, Some(n)) => (id(&n["pre"]), NamePart::Num(id(&n["i"]))),
                _ => panic!("a name of neither kind"),
            };
            let mut name = names[&pre].clone();
            name.push(part);
            names.insert(id(n), name);
        } else if let Some(l) = line.get("il") {
            let at = |v: &Json| level_index[&id(v)];
            let level = if let Some(s) = line.get("succ") {
                Level::Succ(at(s))
            } else if let Some(m) = line.get("max") {
                Level::Max(at(&m[0]), at(&m[1]))
            } else if let Some(m) = line.get("imax") {
                Level::IMax(at(&m[0]), at(&m[1]))
            } else {
                Level::Param(names[&id(&line["param"])].clone())
            };
            level_index.insert(id(l), t.levels.len());
            t.levels.push(level);
        } else if let Some(e) = line.get("ie") {
            let at = |v: &Json| expr_index[&id(v)];
            let (kind, v) = line
                .as_object()
                .unwrap()
                .iter()
                .find(|(k, _)| *k != "ie")
                .unwrap();
            let expr = match kind.as_str() {
                "bvar" => Expr::BVar(id(v)),
                "sort" => Expr::Sort(level_index[&id(v)]),
                "const" => Expr::Const(
                    names[&id(&v["name"])].clone(),
                    v["us"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|u| level_index[&id(u)])
                        .collect(),
                ),
                "app" => Expr::App(at(&v["fn"]), at(&v["arg"])),
                "lam" => Expr::Lam(at(&v["type"]), at(&v["body"])),
                "forallE" => Expr::ForallE(at(&v["type"]), at(&v["body"])),
                "letE" => Expr::LetE(at(&v["type"]), at(&v["value"]), at(&v["body"])),
                "natVal" => Expr::Nat(v.as_str().unwrap().into()),
                "strVal" => Expr::Str(v.as_str().unwrap().into()),
                "mdata" => Expr::MData(at(&v["expr"])),
                "proj" => Expr::Proj(
                    names[&id(&v["typeName"])].clone(),
                    id(&v["idx"]),
                    at(&v["struct"]),
                ),
                other => panic!("an expression of kind {other}"),
            };
            expr_index.insert(id(e), t.exprs.len());
            t.exprs.push(expr);
        }
    }
    t.level_params = params.iter().map(|p| names[p].clone()).collect();
    // The type is the last expression: drop any after the root.
    t.exprs.truncate(expr_index[&root] + 1);
    t
}

fn renamed(lines: &[Json], from: &str, to: &str) -> Vec<Json> {
    lines
        .iter()
        .map(|l| {
            let mut l = l.clone();
            if l.get("in").is_some() && l["str"]["str"] == from {
                l["str"]["str"] = json!(to);
            }
            l
        })
        .collect()
}

fn implicit(lines: &[Json]) -> Vec<Json> {
    lines
        .iter()
        .map(|l| {
            let mut l = l.clone();
            if l.get("forallE").is_some() {
                l["forallE"]["binderInfo"] = json!("implicit");
            }
            l
        })
        .collect()
}

/// An export, the id of its type, and the ids of its universe parameters' names.
type Stated = (Vec<Json>, u64, Vec<u64>);

pub fn vectors() -> Json {
    let lean = |text: &str, root: u64| (lines(text), root, Vec::new());
    let one_eq_two = |e: &mut Export| {
        let (one, two) = (e.numeral(1), e.numeral(2));
        e.nat_eq(one, two)
    };
    let add_zero = lines(ADD_ZERO);
    // Entries that the type doesn't reach, as in an export of more than the goal, among them a
    // universe parameter that the type doesn't have.
    let unreached = [
        json!({"in": 100001, "str": {"pre": 0, "str": "w"}}),
        json!({"il": 100002, "param": 100001}),
        json!({"ie": 100003, "sort": 100002}),
    ];
    let with_unreached: Vec<Json> = unreached.iter().cloned().chain(add_zero.clone()).collect();
    let cases: Vec<(&str, &str, Option<&str>, Stated)> = vec![
        (
            "n + 0 = n",
            "lean",
            Some("∀ n : Nat, n + 0 = n"),
            lean(ADD_ZERO, 7767),
        ),
        (
            "n + 0 = n, with another bound variable",
            "lean, renamed",
            Some("∀ m : Nat, m + 0 = m"),
            (renamed(&add_zero, "n", "m"), 7767, Vec::new()),
        ),
        (
            "n + 0 = n, with an implicit binder",
            "lean, renamed",
            Some("∀ {n : Nat}, n + 0 = n"),
            (implicit(&add_zero), 7767, Vec::new()),
        ),
        (
            "1 + 1 = 2",
            "lean",
            Some("1 + 1 = 2"),
            lean(ONE_PLUS_ONE, 7767),
        ),
        ("True", "lean", Some("True"), lean(TRUE, 1)),
        (
            "1 = 2 → False",
            "hand",
            Some("1 = 2 → False"),
            by_hand(
                |e| {
                    let eq = one_eq_two(e);
                    let f = e.constant("False", &[]);
                    e.forall("a", "default", eq, f)
                },
                &[],
            ),
        ),
        (
            "¬ (1 = 2), unfolded",
            "hand",
            Some("¬ (1 = 2)"),
            by_hand(
                |e| {
                    let eq = one_eq_two(e);
                    let not = e.constant("Not", &[]);
                    e.app(not, &[eq])
                },
                &[],
            ),
        ),
        (
            "1 ≠ 2, unfolded",
            "hand",
            Some("1 ≠ 2"),
            by_hand(
                |e| {
                    let (one, two) = (e.numeral(1), e.numeral(2));
                    let level = e.level(json!({"succ": 0}));
                    let ne = e.constant("Ne", &[level]);
                    let nat = e.nat();
                    e.app(ne, &[nat, one, two])
                },
                &[],
            ),
        ),
        (
            "1 < 2",
            "hand",
            Some("1 < 2"),
            by_hand(
                |e| {
                    let (one, two) = (e.numeral(1), e.numeral(2));
                    e.nat_relation("LT.lt", "instLTNat", one, two)
                },
                &[],
            ),
        ),
        (
            "2 > 1, unfolded",
            "hand",
            Some("2 > 1"),
            by_hand(
                |e| {
                    let (one, two) = (e.numeral(1), e.numeral(2));
                    e.nat_relation("GT.gt", "instLTNat", two, one)
                },
                &[],
            ),
        ),
        (
            "1 ≤ 2",
            "hand",
            Some("1 ≤ 2"),
            by_hand(
                |e| {
                    let (one, two) = (e.numeral(1), e.numeral(2));
                    e.nat_relation("LE.le", "instLENat", one, two)
                },
                &[],
            ),
        ),
        (
            "2 ≥ 1, unfolded",
            "hand",
            Some("2 ≥ 1"),
            by_hand(
                |e| {
                    let (one, two) = (e.numeral(1), e.numeral(2));
                    e.nat_relation("GE.ge", "instLENat", two, one)
                },
                &[],
            ),
        ),
        (
            "2 < 1, which differs from 1 < 2",
            "hand",
            Some("2 < 1"),
            by_hand(
                |e| {
                    let (one, two) = (e.numeral(1), e.numeral(2));
                    e.nat_relation("LT.lt", "instLTNat", two, one)
                },
                &[],
            ),
        ),
        (
            "the identity on Sort u",
            "hand",
            Some("∀ (α : Sort u), α → α"),
            by_hand(
                |e| {
                    let u = e.name("u");
                    let level = e.level(json!({"param": u}));
                    let sort = e.expr(json!({"sort": level}));
                    let inner = e.expr(json!({"bvar": 0}));
                    let outer = e.expr(json!({"bvar": 1}));
                    let arrow = e.forall("a", "default", inner, outer);
                    e.forall("α", "default", sort, arrow)
                },
                &["u"],
            ),
        ),
        (
            "the identity on Sort v, which has another universe parameter",
            "hand",
            Some("∀ (β : Sort v), β → β"),
            by_hand(
                |e| {
                    let v = e.name("v");
                    let level = e.level(json!({"param": v}));
                    let sort = e.expr(json!({"sort": level}));
                    let inner = e.expr(json!({"bvar": 0}));
                    let outer = e.expr(json!({"bvar": 1}));
                    let arrow = e.forall("b", "default", inner, outer);
                    e.forall("β", "default", sort, arrow)
                },
                &["v"],
            ),
        ),
        (
            "a string literal",
            "hand",
            Some("\"a\" = \"a\""),
            by_hand(
                |e| {
                    let one = e.level(json!({"succ": 0}));
                    let eq = e.constant("Eq", &[one]);
                    let string = e.constant("String", &[]);
                    let a = e.expr(json!({"strVal": "a"}));
                    e.app(eq, &[string, a, a])
                },
                &[],
            ),
        ),
        (
            "1 = 2 → False, under metadata",
            "hand",
            Some("1 = 2 → False"),
            by_hand(
                |e| {
                    let eq = one_eq_two(e);
                    let f = e.constant("False", &[]);
                    let arrow = e.forall("a", "default", eq, f);
                    e.expr(json!({"mdata": {"expr": arrow, "data": {}}}))
                },
                &[],
            ),
        ),
        (
            "a let, a function and Prod.fst",
            "lean",
            Some("let p := (1, 2); (fun x : Nat => x) p.1 = 1"),
            lean(LET_FUN, 190),
        ),
        (
            "n + 0 = n, among entries the type doesn't reach",
            "lean, extended",
            Some("∀ n : Nat, n + 0 = n"),
            (with_unreached, 7767, Vec::new()),
        ),
        (
            "a projection, which no spec elaborates to",
            "hand",
            None,
            by_hand(
                |e| {
                    let one = e.level(json!({"succ": 0}));
                    let nat = e.nat();
                    let prod = e.constant("Prod", &[0, 0]);
                    let pair_type = e.app(prod, &[nat, nat]);
                    let mk = e.constant("Prod.mk", &[0, 0]);
                    let (n1, n2) = (e.numeral(1), e.numeral(2));
                    let pair = e.app(mk, &[nat, nat, n1, n2]);
                    let prod_name = e.name("Prod");
                    let p = e.expr(json!({"bvar": 0}));
                    let first =
                        e.expr(json!({"proj": {"typeName": prod_name, "idx": 0, "struct": p}}));
                    let x = e.expr(json!({"bvar": 0}));
                    let x_name = e.name("x");
                    let id = e.expr(json!({"lam": {"name": x_name, "binderInfo": "default", "type": nat, "body": x}}));
                    let applied = e.app(id, &[first]);
                    let eq = e.constant("Eq", &[one]);
                    let body = e.app(eq, &[nat, applied, n1]);
                    let p_name = e.name("p");
                    e.expr(json!({"letE": {"name": p_name, "type": pair_type, "value": pair, "body": body, "nondep": false}}))
                },
                &[],
            ),
        ),
    ];
    let mut out = Vec::new();
    for (name, source, spec, (export, root, params)) in cases {
        let t = read(&export, root, &params);
        let key = lean4::identity_key(LEAN, &t).unwrap();
        out.push(json!({
            "name": name,
            "source": source,
            "spec": spec,
            "spec_lang": LEAN,
            "export": export,
            "type": root,
            "level_params": params,
            "identity_key": super::hex(&key),
            "identity": lean4::identity(LEAN, &t).unwrap().to_string(),
        }));
    }
    // The same type in another release of Lean is another goal.
    let t = read(&lines(ADD_ZERO), 7767, &[]);
    out.push(json!({
        "name": "n + 0 = n, in another release of Lean",
        "source": "lean",
        "spec": "∀ n : Nat, n + 0 = n",
        "spec_lang": "lean4@4.36.0",
        "export": lines(ADD_ZERO),
        "type": 7767,
        "level_params": [],
        "identity_key": super::hex(&lean4::identity_key("lean4@4.36.0", &t).unwrap()),
        "identity": lean4::identity("lean4@4.36.0", &t).unwrap().to_string(),
    }));
    let identities: BTreeMap<&str, &str> = out
        .iter()
        .map(|v| (v["name"].as_str().unwrap(), v["identity"].as_str().unwrap()))
        .collect();
    let same = |a: &str, b: &str| identities[a] == identities[b];
    assert!(same("n + 0 = n", "n + 0 = n, with another bound variable"));
    assert!(same("n + 0 = n", "n + 0 = n, with an implicit binder"));
    assert!(same(
        "n + 0 = n",
        "n + 0 = n, among entries the type doesn't reach"
    ));
    assert!(same("1 = 2 → False", "¬ (1 = 2), unfolded"));
    assert!(same("1 = 2 → False", "1 ≠ 2, unfolded"));
    assert!(same("1 = 2 → False", "1 = 2 → False, under metadata"));
    assert!(same("1 < 2", "2 > 1, unfolded"));
    assert!(same("1 ≤ 2", "2 ≥ 1, unfolded"));
    assert!(!same("1 < 2", "2 < 1, which differs from 1 < 2"));
    assert!(same(
        "the identity on Sort u",
        "the identity on Sort v, which has another universe parameter"
    ));
    assert!(!same("n + 0 = n", "n + 0 = n, in another release of Lean"));
    json!({
        "description": "The identity function of the Lean 4 language definition (spec/languages/lean4.md, Section 6). Each vector gives a goal's elaborated type: `export` is a list of entries in the format of lean4export (https://github.com/leanprover/lean4export), `type` the id of the expression that is the type, and `level_params` the ids of the names of its universe parameters, in order. For a goal with that type and the `spec_lang` `spec_lang`, an implementation MUST compute the identity key `identity_key` (hex) and the identity hash `identity`. Only the entries that the type reaches enter its key, and an implementation MUST ignore the others. `spec`, if not null, is a statement that elaborates to the type. A vector whose `source` is `lean` is an export that Lean 4.35.0 and lean4export 3.1.0 wrote, cut down to the entries the type reaches; `lean, renamed` is the same with a binder's name or information changed, `lean, extended` the same with entries added that the type doesn't reach, and `hand` one written by hand. For each hand-written vector with a `spec`, Lean's own export of that `spec` has the same identity key.",
        "vectors": out,
    })
}
