#[path = "lean4_facts.rs"]
mod facts;

use super::{cite, hex, is_cited, Json};
use cronch_protocol::cbor::Value;
use cronch_protocol::lean4::kernel::{self, Expr, Hints, Item, Kernel, Level, Ref, TableBuilder};
use cronch_protocol::lean4::translate::{self, Export, Translation};
use cronch_protocol::lean4::{self, name, Name, NamePart, Reference, Source};

use cronch_protocol::{dafny, Construction, Definition, Goal, Hash, Language, Object};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::OnceLock;

pub const RELEASE: &str = "4.35.0";

/// The releases whose built-ins the vectors' exports were translated with, and the commits they
/// were built from.
const RELEASE_1: (&str, &str) = ("4.35.0", "eb6cafb7290e8bd5f2937522d8d804f58f02bafc");
const RELEASE_2: (&str, &str) = ("4.37.0-rc1", "0b77e12952ad39077d80d8bd6b66d601f225c321");

const RELEASE_3: (&str, &str) = ("4.38.0-rc2", "f0762daa887268d43a6198ba4c4eed7f8e3ad59b");
/// The format version of RELEASE_3's exports; the others' is 3.1.0.
const FORMAT_3: &str = "3.2.0";

/// The exports of each release's built-ins: each one's language is computed from them.
const BUILTINS_1: &str = "lean4/builtins.ndjson";
const BUILTINS_2: &str = "lean4/builtins-2.ndjson";
const BUILTINS_3: &str = "lean4/builtins-3.ndjson";
const FACTS: &str = "lean4/facts.ndjson";

/// The exports from 4.37.0-rc1, and those from 4.38.0-rc2; every other is from 4.35.0.
const RELEASE_2_EXPORTS: [&str; 2] = [BUILTINS_2, "lean4/eta-partial.ndjson"];
const RELEASE_3_EXPORTS: [&str; 2] = [BUILTINS_3, FACTS];

/// The translation of a release's built-ins, and its language.
fn built(file: &'static str) -> &'static (Hash, Translation) {
    static ONE: OnceLock<(Hash, Translation)> = OnceLock::new();
    static TWO: OnceLock<(Hash, Translation)> = OnceLock::new();
    static THREE: OnceLock<(Hash, Translation)> = OnceLock::new();
    let cell = match file {
        BUILTINS_1 => &ONE,
        BUILTINS_2 => &TWO,
        _ => &THREE,
    };
    cell.get_or_init(|| {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vectors");
        let text = std::fs::read_to_string(dir.join(file)).unwrap();
        let (l, t) =
            translate::translate_language(&Export::parse(&text).unwrap(), &BTreeMap::new())
                .unwrap();
        (Object::Language(l).content_hash(), t)
    })
}

/// The language of 4.35.0's built-ins.
pub fn lean() -> Hash {
    built(BUILTINS_1).0
}

/// The language of 4.35.0's built-ins, the object.
pub fn lean_language() -> Language {
    let (h, t) = built(BUILTINS_1);
    match &t.objects[h] {
        Object::Language(l) => l.clone(),
        _ => unreachable!(),
    }
}

/// The references of 4.35.0's built-ins and the declarations they use.
pub fn builtin_refs() -> &'static BTreeMap<Name, Ref> {
    &built(BUILTINS_1).1.refs
}

/// The language of 4.37.0-rc1's built-ins.
pub fn lean_2() -> Hash {
    built(BUILTINS_2).0
}

/// The language of 4.38.0-rc2's built-ins.
fn lean_3() -> Hash {
    built(BUILTINS_3).0
}

/// The export of the built-ins whose summary `file` is translated with, if it isn't one.
fn with_of(file: &str) -> Option<&'static str> {
    match file {
        BUILTINS_1 | BUILTINS_2 | BUILTINS_3 => None,
        f if RELEASE_2_EXPORTS.contains(&f) => Some(BUILTINS_2),
        f if RELEASE_3_EXPORTS.contains(&f) => Some(BUILTINS_3),
        _ => Some(BUILTINS_1),
    }
}

fn builtins_of(file: &str) -> &'static str {
    with_of(file).unwrap_or(match file {
        BUILTINS_2 => BUILTINS_2,
        BUILTINS_3 => BUILTINS_3,
        _ => BUILTINS_1,
    })
}

/// `translations`, each after the built-ins it is translated with.
fn with_builtins<'a>(translations: &[&'a str]) -> Vec<&'a str> {
    let mut out: Vec<&str> = Vec::new();
    for t in translations {
        for f in with_of(t).into_iter().chain([*t]) {
            if !out.contains(&f) {
                out.push(f);
            }
        }
    }
    out
}

/// The release that checks an object of `language`, and the checker's language.
fn checker(language: &Hash) -> (lean4::Release, Hash) {
    let facts_base = Object::Language(lean4::base(lean4::Family::Facts)).content_hash();
    let ((name, commit), l, format) = if *language == lean_2() {
        (RELEASE_2, lean_2(), "3.1.0")
    } else if *language == lean_3() || *language == facts_base {
        (RELEASE_3, lean_3(), FORMAT_3)
    } else {
        (RELEASE_1, lean(), "3.1.0")
    };
    (
        lean4::Release {
            format: format.into(),
            name: name.into(),
            commit: commit.into(),
        },
        l,
    )
}

/// The hex of `object`'s encoding, which every vector's object decodes from: an object of the
/// core, whatever its language makes of it.
fn encoded(object: &Object) -> String {
    let bytes = object.encode();
    assert_eq!(
        Object::decode(&bytes).as_ref(),
        Ok(object),
        "not an object of the core"
    );
    hex(&bytes)
}

// --- Source form

/// A source form of `text`, with the links its names call for: a cited goal for each name `cite`
/// gave, and for each other the construction of `values` it names, by value.
fn source(text: &str, values: &[(&Construction, &Goal)]) -> Value {
    let values: BTreeMap<Hash, Hash> = values
        .iter()
        .map(|(c, g)| (c.content_hash(), g.content_hash()))
        .collect();
    Source::of_text(RELEASE, text, |h| {
        if is_cited(h) {
            Some(Reference::Goal(*h))
        } else {
            values.get(h).map(|g| Reference::Value(*h, *g))
        }
    })
    .unwrap()
    .to_value()
}

/// A source form of `text`, with `links` as given.
fn raw_source(text: &str, links: Vec<Reference>) -> Value {
    Source {
        release: RELEASE.into(),
        text: text.into(),
        links,
    }
    .to_value()
}

pub fn sgoal(text: &str) -> Goal {
    sgoal_citing(text, &[])
}

fn sgoal_citing(text: &str, values: &[(&Construction, &Goal)]) -> Goal {
    Goal {
        language: lean(),
        spec: source(text, values),
    }
}

pub fn sconstruction(term: &str, values: &[(&Construction, &Goal)]) -> Construction {
    Construction {
        term: source(term, values),
    }
}

fn decl(name: &str, spec: &str, term: &str) -> String {
    format!("def {name} : {spec} :=\n{term}\n\n")
}

// --- Vectors

fn goal_vector(name: &str, goal: &Goal) -> Json {
    let valid = lean4::check_goal(goal).is_ok();
    json!({ "name": name, "goal": encoded(&Object::Goal(goal.clone())), "valid": valid })
}

fn construction_vector(name: &str, goal: &Goal, c: &Construction) -> Json {
    let valid = lean4::check_construction(c, goal).is_ok();
    json!({
        "name": name,
        "goal": encoded(&Object::Goal(goal.clone())),
        "construction": encoded(&Object::Construction(c.clone())),
        "valid": valid,
    })
}

fn definition_vector(name: &str, d: &Definition) -> Json {
    json!({
        "name": name,
        "definition": encoded(&Object::Definition(d.clone())),
        "valid": lean4::check_definition(d).is_ok(),
    })
}

/// A composition of `construction` checked against `goal`, with the objects it is given: `objects`
/// and the translations of the exports named in `translations`.
struct Composition<'a> {
    goal: Goal,
    construction: Construction,
    objects: Vec<Object>,
    translations: Vec<&'a str>,
    filling: Vec<(Hash, Hash)>,
}

fn composition_vector(
    name: &str,
    c: Composition,
    pool: &BTreeMap<&str, Translation>,
    accepted: Option<bool>,
) -> Json {
    let mut c = c;
    c.translations = with_builtins(&c.translations);
    let mut objects: BTreeMap<Hash, Object> = BTreeMap::new();
    for t in &c.translations {
        objects.extend(pool[t].objects.clone());
    }
    for o in &c.objects {
        objects.insert(o.content_hash(), o.clone());
    }
    let filling: BTreeMap<Hash, Hash> = c.filling.iter().copied().collect();
    let kernel = matches!(lean4::read(&c.goal.spec), Ok(lean4::Form::Kernel(_)));
    let mut v = json!({
        "name": name,
        "goal": encoded(&Object::Goal(c.goal.clone())),
        "construction": encoded(&Object::Construction(c.construction.clone())),
        "objects": c.objects.iter().map(encoded).collect::<Vec<_>>(),
        "translations": c.translations,
        "filling": filling.iter().map(|(g, c)| (g.to_string(), json!(c.to_string()))).collect::<serde_json::Map<_, _>>(),
    });
    let open = |o: &BTreeSet<Hash>| json!(o.iter().map(|h| h.to_string()).collect::<Vec<_>>());
    if kernel {
        // The release that checks the export: the one whose built-ins its language has.
        let (release, language) = checker(&c.goal.language);
        let export = lean4::export_with_open_goals(
            &c.construction,
            &c.goal,
            &objects,
            &filling,
            &release,
            &language,
        );
        assert_eq!(
            export.is_ok(),
            accepted.is_some(),
            "{name}: {:?}",
            export.as_ref().err()
        );
        let export = export.ok();
        v["release"] = json!(release.name);
        v["commit"] = json!(release.commit);
        if release.format != "3.1.0" {
            v["format"] = json!(release.format);
        }
        v["language"] = json!(language.to_string());
        v["export_sha256"] = json!(export.as_ref().map(|e| export_sha256(&e.formed)));
        if let Some(e) = export {
            v["open"] = open(&e.open);
            let axioms = lean4::axioms_with_open_goals(
                &c.construction,
                &c.goal,
                &objects,
                &filling,
                &language,
            )
            .unwrap()
            .formed;
            v["axioms"] = json!(axioms.iter().map(|h| h.to_string()).collect::<Vec<_>>());
            v["accepted"] = json!(accepted);
        }
    } else {
        let module =
            lean4::source::module_with_open_goals(&c.construction, &c.goal, &objects, &filling)
                .ok();
        v["module"] = json!(module.as_ref().map(|m| &m.formed));
        if let Some(m) = module {
            v["open"] = open(&m.open);
        }
    }
    v
}

// --- Kernel terms by hand

#[derive(Clone)]
enum L {
    Zero,
    Succ(Box<L>),
    Param(u64),
}

#[derive(Clone)]
enum T {
    BVar(u64),
    Sort(L),
    Const(Ref, Vec<L>),
    App(Box<T>, Box<T>),
    Lam(Box<T>, Box<T>),
    Forall(Box<T>, Box<T>),
    Nat(&'static str),
    Str(&'static str),
}

fn level(b: &mut TableBuilder, l: &L) -> usize {
    match l {
        L::Zero => b.level(Level::Zero),
        L::Succ(a) => {
            let a = level(b, a);
            b.level(Level::Succ(a))
        }
        L::Param(p) => b.level(Level::Param(*p)),
    }
}

fn term(b: &mut TableBuilder, t: &T) -> usize {
    let e = match t {
        T::BVar(n) => Expr::BVar(*n),
        T::Sort(l) => Expr::Sort(level(b, l)),
        T::Const(r, ls) => Expr::Const(*r, ls.iter().map(|l| level(b, l)).collect()),
        T::App(f, a) => {
            let (f, a) = (term(b, f), term(b, a));
            Expr::App(f, a)
        }
        T::Lam(ty, body) => {
            let (ty, body) = (term(b, ty), term(b, body));
            Expr::Lam(ty, body)
        }
        T::Forall(ty, body) => {
            let (ty, body) = (term(b, ty), term(b, body));
            Expr::Forall(ty, body)
        }
        T::Nat(n) => Expr::Nat((*n).into(), builtin("Nat")),
        T::Str(s) => Expr::Str(
            (*s).into(),
            vec![builtin("String.ofList"), builtin("Char.ofNat")],
        ),
    };
    b.expr(e)
}

fn expr(t: &T, uparams: u64) -> Kernel {
    let mut b = TableBuilder::default();
    term(&mut b, t);
    Kernel {
        facts: None,
        table: b.finish(uparams),
        item: Item::Expr,
    }
}

fn builtin(name: &str) -> Ref {
    named(&built(BUILTINS_1).1, name)
}

fn c(name: &str) -> T {
    T::Const(builtin(name), vec![])
}

fn cl(name: &str, ls: Vec<L>) -> T {
    T::Const(builtin(name), ls)
}

fn one() -> L {
    L::Succ(Box::new(L::Zero))
}

fn app(f: T, args: Vec<T>) -> T {
    args.into_iter()
        .fold(f, |f, a| T::App(Box::new(f), Box::new(a)))
}

fn nat(n: &'static str) -> T {
    T::Nat(n)
}

/// `@Eq Nat a b`
fn eq_nat(a: T, b: T) -> T {
    app(cl("Eq", vec![one()]), vec![c("Nat"), a, b])
}

/// `@Eq.refl Nat a`
fn refl_nat(a: T) -> T {
    app(cl("Eq.refl", vec![one()]), vec![c("Nat"), a])
}

fn kgoal(t: &Kernel) -> Goal {
    Goal {
        language: lean(),
        spec: t.to_value(),
    }
}

fn kconstruction(t: &Kernel) -> Construction {
    Construction { term: t.to_value() }
}

fn kdefinition(k: &Kernel) -> Definition {
    Definition {
        language: lean(),
        body: k.to_value(),
    }
}

fn with_value(k: &Kernel, f: impl FnOnce(&mut Value)) -> Value {
    let mut v = k.to_value();
    f(&mut v);
    v
}

fn entries(v: &mut Value) -> &mut Vec<(Vec<u8>, Value)> {
    match v {
        Value::Map(es) => es,
        _ => unreachable!(),
    }
}

/// Adds `key` to the map `v`, keeping its keys in canonical order.
fn add_key(v: &mut Value, key: &str, value: Value) {
    let es = entries(v);
    es.push((key.as_bytes().to_vec(), value));
    es.sort_by(|(a, _), (b, _)| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
}

fn dotted(n: &Name) -> String {
    n.iter()
        .map(|p| match p {
            NamePart::Str(s) => s.clone(),
            NamePart::Num(i) => i.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn dotted_name(s: &str) -> Name {
    s.split('.').map(|p| NamePart::Str(p.into())).collect()
}

pub fn ref_json(r: &Ref) -> Json {
    match r {
        Ref::Def(h) => json!(["def", h.to_string()]),
        Ref::Member(h, i) => json!(["member", h.to_string(), i]),
        Ref::Own(i) => json!(["self", i]),
        Ref::Goal(g) => json!(["goal", g.to_string()]),
        Ref::Value(c, g) => json!(["value", c.to_string(), g.to_string()]),
    }
}

pub fn translation(dir: &Path, file: &str) -> Translation {
    let Some(with) = with_of(file) else {
        return built(builtins_of(file)).1.clone();
    };
    let text = std::fs::read_to_string(dir.join(file)).unwrap();
    let (_, t) =
        translate::translate_language(&Export::parse(&text).unwrap(), &built(with).1.refs).unwrap();
    t
}

/// The export of `inductive Nope : Prop`, and it with one thing that format version 3.1.0 doesn't
/// have: each is refused (spec/languages/lean4.md, "Translation").
fn exports() -> Vec<serde_json::Value> {
    let nope = [
        r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}"#,
        r#"{"in":1,"str":{"pre":0,"str":"Nope"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"rec"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":4,"str":{"pre":0,"str":"motive"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"t"}}"#,
        r#"{"il":1,"param":3}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"const":{"name":1,"us":[]},"ie":1}"#,
        r#"{"ie":2,"sort":1}"#,
        r#"{"forallE":{"binderInfo":"default","body":2,"name":5,"type":1},"ie":3}"#,
        r#"{"bvar":1,"ie":4}"#,
        r#"{"bvar":0,"ie":5}"#,
        r#"{"app":{"arg":5,"fn":4},"ie":6}"#,
        r#"{"forallE":{"binderInfo":"default","body":6,"name":5,"type":1},"ie":7}"#,
        r#"{"forallE":{"binderInfo":"default","body":7,"name":4,"type":3},"ie":8}"#,
        r#"{"inductive":{"ctors":[],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[3],"name":2,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":8}],"types":[{"all":[1],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}"#,
    ]
    .join("\n");
    let without_meta = nope.split_once('\n').unwrap().1.to_string();
    let with = |name: &str, old: &str, new: &str| {
        assert_eq!(nope.matches(old).count(), 1, "{name}");
        (name.to_string(), nope.replace(old, new), true)
    };
    [
        ("Nope".to_string(), nope.clone(), false),
        with(
            "format version 3.2.0",
            r#""format":{"version":"3.1.0"}"#,
            r#""format":{"version":"3.2.0"}"#,
        ),
        ("no meta line".to_string(), without_meta, true),
        with(
            "a type with a field hasEta",
            r#""ctors":[],"isRec""#,
            r#""ctors":[],"hasEta":false,"isRec""#,
        ),
        with(
            "a recursor with a field hasEta",
            r#""isUnsafe":false,"k""#,
            r#""hasEta":false,"isUnsafe":false,"k""#,
        ),
        with(
            "a block with a field hasEta",
            r#""ctors":[],"recs""#,
            r#""ctors":[],"hasEta":false,"recs""#,
        ),
        with(
            "an expression with a field hasEta",
            r#"{"arg":5,"fn":4}"#,
            r#"{"arg":5,"fn":4,"hasEta":false}"#,
        ),
        with(
            "a level of two kinds",
            r#"{"il":1,"param":3}"#,
            r#"{"il":1,"param":3,"succ":0}"#,
        ),
        with(
            "a declaration of an unknown kind",
            r#"{"inductive":"#,
            r#"{"coinductive":"#,
        ),
    ]
    .into_iter()
    .map(|(name, export, refused)| {
        let made = Export::parse(&export)
            .and_then(|x| translate::translate_language(&x, &built(BUILTINS_1).1.refs));
        assert_eq!(made.is_err(), refused, "{name}");
        json!({ "name": name, "export": export, "with": BUILTINS_1, "refused": refused })
    })
    .collect()
}

fn named(t: &Translation, n: &str) -> Ref {
    let name: Name = n.split('.').map(|p| NamePart::Str(p.into())).collect();
    *t.refs
        .get(&name)
        .unwrap_or_else(|| panic!("no translation of {n}"))
}

fn construction_of(t: &Translation, n: &str) -> (Construction, Goal) {
    let Ref::Value(c, g) = named(t, n) else {
        panic!("{n}")
    };
    let Object::Construction(c) = &t.objects[&c] else {
        panic!()
    };
    let Object::Goal(g) = &t.objects[&g] else {
        panic!()
    };
    (c.clone(), g.clone())
}

fn definition_of(t: &Translation, n: &str) -> Definition {
    let h = named(t, n).hash().unwrap();
    let Object::Definition(d) = &t.objects[&h] else {
        panic!()
    };
    d.clone()
}

fn kernel_of(form: &Value) -> Kernel {
    match lean4::read(form).unwrap() {
        lean4::Form::Kernel(k) => k,
        _ => panic!(),
    }
}

/// The hex SHA-256 of an export's bytes: the vectors give it instead of the export itself.
fn export_sha256(export: &str) -> String {
    hex(&Sha256::digest(export.as_bytes()))
}

/// The exports that Lean accepted, by vector name, as `tools/lean4/Check.lean` reports.
const REJECTED_BY_LEAN: [&str; 5] = [
    "facts: a type that Lean's kernel finds has no eta, with the fact that it has",
    "facts: a recursive type with the fact that it isn't",
    "a construction whose term doesn't have its goal's type",
    "a construction that cites a goal, filled by a construction that doesn't satisfy it",
    "a definition whose value doesn't have its type",
];

fn definition_vector_of(
    name: &str,
    d: Hash,
    objects: Vec<Object>,
    translations: Vec<&str>,
    pool: &BTreeMap<&str, Translation>,
) -> Json {
    let translations = with_builtins(&translations);
    let mut all: BTreeMap<Hash, Object> = BTreeMap::new();
    for t in &translations {
        all.extend(pool[t].objects.clone());
    }
    for o in &objects {
        all.insert(o.content_hash(), o.clone());
    }
    let Some(Object::Definition(def)) = all.get(&d) else {
        panic!("{name}")
    };
    let (release, mut language) = checker(&def.language);
    // The checker's language, if the vector has one of its own.
    if let Some(l) = objects.iter().find(|o| matches!(o, Object::Language(_))) {
        language = l.content_hash();
    }
    let export = lean4::export_definition(&d, &all, &release, &language).ok();
    let mut v = json!({
        "name": name,
        "definition": d.to_string(),
        "objects": objects.iter().map(encoded).collect::<Vec<_>>(),
        "translations": translations,
        "release": release.name,
        "commit": release.commit,
        "language": language.to_string(),
        "export_sha256": export.as_ref().map(|e| export_sha256(&e.formed)),
    });
    if release.format != "3.1.0" {
        v["format"] = json!(release.format);
    }
    if let Some(e) = export {
        let axioms = lean4::definition_axioms(&d, &all, &language).unwrap();
        assert_eq!(axioms.open, e.open, "{name}");
        v["open"] = json!(e.open.iter().map(|h| h.to_string()).collect::<Vec<_>>());
        v["axioms"] = json!(axioms
            .formed
            .iter()
            .map(|h| h.to_string())
            .collect::<Vec<_>>());
        v["accepted"] = json!(!REJECTED_BY_LEAN.contains(&name));
    }
    v
}

pub fn vectors(dir: &Path) -> Json {
    let mut out = Vec::new();
    let mut compositions = Vec::new();
    let mut definitions = Vec::new();
    let mut pool: BTreeMap<&str, Translation> = BTreeMap::new();
    pool.insert(
        "lean4/builtins.ndjson",
        translation(dir, "lean4/builtins.ndjson"),
    );
    pool.insert("lean4/tests.ndjson", translation(dir, "lean4/tests.ndjson"));
    pool.insert("lean4/holes.ndjson", translation(dir, "lean4/holes.ndjson"));
    pool.insert(
        "lean4/programs.ndjson",
        translation(dir, "lean4/programs.ndjson"),
    );
    pool.insert(
        "lean4/annotations.ndjson",
        translation(dir, "lean4/annotations.ndjson"),
    );
    pool.insert("lean4/names.ndjson", translation(dir, "lean4/names.ndjson"));
    for file in RELEASE_2_EXPORTS.into_iter().chain(RELEASE_3_EXPORTS) {
        pool.insert(file, translation(dir, file));
    }
    let builtins = &pool["lean4/builtins.ndjson"];
    let tests = &pool["lean4/tests.ndjson"];

    // Source form.
    let g_spec = "\u{2200} (a b : Nat), a + b = b + a";
    let h_spec = "\u{2200} (x y : Nat), x + y = y + x";
    let k_spec = "\u{2200} (p q : Nat), p + q = q + p";
    let g = sgoal(g_spec);
    let h = sgoal(h_spec);
    let k = sgoal(k_spec);
    let hn = cite(&h.content_hash());
    out.push(goal_vector("a source goal", &g));
    out.push(goal_vector(
        "a source goal over two lines, with a tab",
        &sgoal("\u{2200} (a b : Nat),\n\ta + b = b + a"),
    ));
    for (name, text) in [
        ("an empty spec", ""),
        (
            "a spec with CR LF",
            "\u{2200} (a b : Nat),\r\n  a + b = b + a",
        ),
        ("a spec that ends with a line feed", "True\n"),
        ("a spec that begins with a space", " True"),
        ("a spec with NUL", "True\u{0}"),
    ] {
        out.push(goal_vector(name, &sgoal(text)));
    }
    let direct = sconstruction("Nat.add_comm", &[]);
    let dn = name(&direct.content_hash());
    let source_goal = |spec: Value| Goal {
        language: lean(),
        spec,
    };
    out.push(goal_vector(
        "a spec whose links lack a construction it names",
        &source_goal(raw_source(&format!("{dn} = {dn}"), vec![])),
    ));
    out.push(goal_vector(
        "links with a construction the spec doesn't name",
        &source_goal(raw_source(
            "True",
            vec![Reference::Value(direct.content_hash(), g.content_hash())],
        )),
    ));
    out.push(goal_vector(
        "a `def` reference, which source form has no use for",
        &source_goal(raw_source(
            &format!("{dn} = {dn}"),
            vec![Reference::Def(direct.content_hash())],
        )),
    ));
    out.push(goal_vector(
        "a spec in another language's form",
        &source_goal(
            dafny::Source::of_text("True", |_| None)
                .unwrap()
                .to_value(dafny::SOURCE),
        ),
    ));
    out.push(goal_vector(
        "a source form with a key it doesn't have",
        &source_goal({
            let mut v = sgoal("True").spec;
            add_key(&mut v, "zzzz", Value::Text(b"x".to_vec()));
            v
        }),
    ));
    out.push(goal_vector(
        "a source form without its release",
        &source_goal({
            let mut v = sgoal("True").spec;
            entries(&mut v).retain(|(k, _)| k != b"release");
            v
        }),
    ));

    out.push(construction_vector(
        "a complete source construction",
        &g,
        &direct,
    ));
    let sketch_term = format!("by\n  intro a b\n  exact {hn} a b");
    let sketch = sconstruction(&sketch_term, &[]);
    out.push(construction_vector(
        "a source construction that cites a goal",
        &g,
        &sketch,
    ));
    let for_h = sconstruction("Nat.add_comm", &[]);
    let for_k = sconstruction("fun p q => Nat.add_comm p q", &[]);
    let (an, bn) = (name(&for_h.content_hash()), name(&for_k.content_hash()));
    let raw = |term: &str, links: Vec<Reference>| Construction {
        term: raw_source(term, links),
    };
    for (name, c) in [
        ("a term whose links lack a goal it cites", raw(&hn, vec![])),
        (
            "links with a goal the term doesn't cite",
            raw(
                &hn,
                vec![
                    Reference::Goal(h.content_hash()),
                    Reference::Goal(k.content_hash()),
                ],
            ),
        ),
        (
            "a term whose links lack a construction it names",
            raw(
                &format!("{an} {bn}"),
                vec![Reference::Value(for_h.content_hash(), h.content_hash())],
            ),
        ),
        (
            "a reference that is not a content hash",
            raw("bafyrei is not a name", vec![]),
        ),
        (
            "a reference in uppercase",
            raw(&an.to_uppercase().replacen("BAFYREI", "bafyrei", 1), vec![]),
        ),
        (
            "a name that continues an identifier",
            raw(&format!("x{hn}"), vec![Reference::Goal(h.content_hash())]),
        ),
        (
            "a goal cited by its digest in hex, as `goal_sha256_<hex>`",
            raw(
                &format!(
                    "goal_sha256_{}",
                    h.content_hash()
                        .digest()
                        .iter()
                        .map(|b| format!("{b:02x}"))
                        .collect::<String>()
                ),
                vec![Reference::Goal(h.content_hash())],
            ),
        ),
        (
            "a term that ends with a line feed",
            sconstruction("Nat.add_comm\n", &[]),
        ),
        ("an empty term", sconstruction("", &[])),
    ] {
        out.push(construction_vector(name, &g, &c));
    }

    // Source composition.
    let src = |goal: &Goal,
               construction: &Construction,
               objects: Vec<Object>,
               filling: Vec<(Hash, Hash)>| Composition {
        goal: goal.clone(),
        construction: construction.clone(),
        objects,
        // The language, and the built-ins it names.
        translations: vec![BUILTINS_1],
        filling,
    };
    let v = composition_vector(
        "a complete source construction",
        src(&g, &direct, vec![], vec![]),
        &pool,
        None,
    );
    assert_eq!(v["module"], json!(decl(&dn, g_spec, "Nat.add_comm")));
    compositions.push(v);
    let fill_h = sconstruction("Nat.add_comm", &[]);
    compositions.push(composition_vector(
        "a source construction that cites a goal, filled",
        src(
            &g,
            &sketch,
            vec![
                Object::Goal(h.clone()),
                Object::Construction(fill_h.clone()),
            ],
            vec![(h.content_hash(), fill_h.content_hash())],
        ),
        &pool,
        None,
    ));
    let v = composition_vector(
        "a source construction that cites a goal, open: the module of acceptance",
        src(&g, &sketch, vec![Object::Goal(h.clone())], vec![]),
        &pool,
        None,
    );
    assert_eq!(
        v["module"],
        json!(format!(
            "axiom {hn} : {h_spec}\n\n{}",
            decl(&name(&sketch.content_hash()), g_spec, &sketch_term)
        ))
    );
    compositions.push(v);
    let citing_term = format!("fun a b => (({an} a b).trans ({bn} b a)).trans ({bn} a b)");
    let citing = sconstruction(&citing_term, &[(&for_h, &h), (&for_k, &k)]);
    compositions.push(composition_vector(
        "a source construction citing two by value",
        src(
            &g,
            &citing,
            vec![
                Object::Construction(for_h.clone()),
                Object::Construction(for_k.clone()),
                Object::Goal(h.clone()),
                Object::Goal(k.clone()),
            ],
            vec![],
        ),
        &pool,
        None,
    ));
    let program_goal = sgoal("Nat \u{2192} Nat");
    let program = sconstruction("fun n => n + 1", &[]);
    let pn = name(&program.content_hash());
    let value_goal = sgoal_citing(
        &format!("{{ y : Nat // y = {pn} 41 }}"),
        &[(&program, &program_goal)],
    );
    out.push(goal_vector(
        "a source goal that cites a construction by value",
        &value_goal,
    ));
    let value = sconstruction("\u{27e8}42, rfl\u{27e9}", &[]);
    compositions.push(composition_vector(
        "a value of a program cited by value",
        src(
            &value_goal,
            &value,
            vec![
                Object::Construction(program.clone()),
                Object::Goal(program_goal.clone()),
            ],
            vec![],
        ),
        &pool,
        None,
    ));
    for (name, comp) in [
        (
            "a value of a program cited by value that is missing",
            src(&value_goal, &value, vec![], vec![]),
        ),
        (
            "a source construction whose cited goal is missing",
            src(&g, &sketch, vec![], vec![]),
        ),
        (
            "a source construction that cites a goal, filled by one that needs itself",
            {
                let circular = sconstruction(&hn, &[]);
                src(
                    &g,
                    &sketch,
                    vec![
                        Object::Goal(h.clone()),
                        Object::Construction(circular.clone()),
                    ],
                    vec![(h.content_hash(), circular.content_hash())],
                )
            },
        ),
        (
            "a source construction that cites a goal, filled by one for another release",
            {
                let fill_other = Construction {
                    term: Source {
                        release: "4.36.0".into(),
                        text: "Nat.add_comm".into(),
                        links: vec![],
                    }
                    .to_value(),
                };
                src(
                    &g,
                    &sketch,
                    vec![
                        Object::Goal(h.clone()),
                        Object::Construction(fill_other.clone()),
                    ],
                    vec![(h.content_hash(), fill_other.content_hash())],
                )
            },
        ),
        (
            "a source construction that cites a goal in another language",
            {
                let other = Goal {
                    language: lean_2(),
                    spec: Source {
                        release: "4.37.0-rc1".into(),
                        text: h_spec.into(),
                        links: vec![],
                    }
                    .to_value(),
                };
                let cites = sconstruction(&cite(&other.content_hash()), &[]);
                src(&g, &cites, vec![Object::Goal(other)], vec![])
            },
        ),
        (
            "a source construction that cites a goal that isn't well-formed",
            {
                let bad = sgoal("True\n");
                let cites = sconstruction(&cite(&bad.content_hash()), &[]);
                src(&g, &cites, vec![Object::Goal(bad)], vec![])
            },
        ),
    ] {
        let v = composition_vector(name, comp, &pool, None);
        assert_eq!(v["module"], Json::Null, "{name}");
        compositions.push(v);
    }

    // Kernel form: objects that translation made.
    let (t_c, t_g) = construction_of(tests, "t");
    out.push(goal_vector(
        "a kernel goal: commutativity of addition",
        &t_g,
    ));
    out.push(construction_vector(
        "a kernel construction: commutativity of addition",
        &t_g,
        &t_c,
    ));
    let (p4_c, p4_g) = construction_of(tests, "p4");
    out.push(construction_vector(
        "a kernel construction that uses Quot",
        &p4_g,
        &p4_c,
    ));
    for n in ["Nat", "Nat.add", "propext", "Quot", "List", "String.ofList"] {
        out.push(definition_vector(
            &format!("the built-in {n}"),
            &definition_of(builtins, n),
        ));
    }

    // Kernel form: well-formedness.
    let t_spec = kernel_of(&t_g.spec);
    let k_goal = |spec: Value| Goal {
        spec,
        ..t_g.clone()
    };
    out.push(goal_vector(
        "a kernel goal whose table isn't canonical",
        &k_goal({
            let mut k = t_spec.clone();
            let mut ls = k.table.levels.clone();
            if ls.len() >= 2 {
                ls.swap(0, 1);
            }
            k.table.levels = ls;
            k.to_value()
        }),
    ));
    out.push(goal_vector(
        "a kernel goal with a node twice",
        &k_goal({
            let mut k = t_spec.clone();
            k.table.levels.insert(0, k.table.levels[0].clone());
            for e in &mut k.table.exprs {
                match e {
                    Expr::Sort(l) => *l += 1,
                    Expr::Const(_, ls) => ls.iter_mut().for_each(|l| *l += 1),
                    _ => {}
                }
            }
            k.to_value()
        }),
    ));
    out.push(goal_vector(
        "a kernel goal with a node that refers to a later one",
        &k_goal({
            let mut k = t_spec.clone();
            let n = k.table.exprs.len();
            k.table.exprs[0] = Expr::App(n - 1, n - 1);
            k.to_value()
        }),
    ));
    out.push(goal_vector(
        "a kernel goal with a universe parameter it doesn't have",
        &k_goal(expr(&T::Sort(L::Param(0)), 0).to_value()),
    ));
    out.push(goal_vector(
        "a kernel goal over a universe parameter",
        &kgoal(&expr(
            &T::Forall(
                Box::new(T::Sort(L::Param(0))),
                Box::new(T::Sort(L::Param(0))),
            ),
            1,
        )),
    ));
    out.push(goal_vector(
        "a kernel goal with a key it doesn't have",
        &k_goal(with_value(&t_spec, |v| add_key(v, "zzzz", Value::Uint(0)))),
    ));
    out.push(goal_vector(
        "a kernel goal without its uparams",
        &k_goal(with_value(&t_spec, |v| {
            entries(v).retain(|(k, _)| k != b"uparams")
        })),
    ));
    out.push(goal_vector(
        "a kernel goal of a type this language doesn't have",
        &k_goal(with_value(&t_spec, |v| {
            for (k, x) in entries(v) {
                if k == b"type" {
                    *x = Value::Text(b"lean4/theorem".to_vec());
                }
            }
        })),
    ));
    out.push(goal_vector(
        "a kernel goal whose literal has a leading zero",
        &kgoal(&expr(&eq_nat(nat("04"), nat("4")), 0)),
    ));
    let cited_goal = kgoal(&expr(&eq_nat(nat("4"), nat("4")), 0));
    out.push(goal_vector(
        "a kernel goal that cites a goal",
        &kgoal(&expr(
            &T::Const(Ref::Goal(cited_goal.content_hash()), vec![]),
            0,
        )),
    ));
    out.push(goal_vector(
        "a kernel goal that refers to a position of its own",
        &kgoal(&expr(&T::Const(Ref::Own(0), vec![]), 0)),
    ));
    out.push(goal_vector(
        "a kernel goal that is a definition",
        &k_goal(definition_of(builtins, "Nat.add").body),
    ));
    out.push(construction_vector(
        "a kernel construction with other universe parameters",
        &t_g,
        &Construction {
            term: {
                let mut k = kernel_of(&t_c.term);
                k.table.uparams += 1;
                k.to_value()
            },
        },
    ));
    out.push(construction_vector(
        "a source construction for a kernel goal",
        &t_g,
        &sconstruction("Nat.add_comm", &[]),
    ));
    let nat_def = definition_of(builtins, "Nat");
    let nat_k = kernel_of(&nat_def.body);
    let mutate = |f: &dyn Fn(&mut Kernel)| {
        let mut k = nat_k.clone();
        f(&mut k);
        kdefinition(&k)
    };
    out.push(definition_vector(
        "an inductive block whose flag is 2",
        &Definition {
            body: with_value(&nat_k, |v| {
                for (k, x) in entries(v) {
                    if k == b"types" {
                        if let Value::Array(ts) = x {
                            if let Value::Map(es) = &mut ts[0] {
                                for (k, x) in es {
                                    if k == b"rec" {
                                        *x = Value::Uint(2);
                                    }
                                }
                            }
                        }
                    }
                }
            }),
            ..nat_def.clone()
        },
    ));
    out.push(definition_vector(
        "a recursor with two more universe parameters",
        &mutate(&|k| {
            if let Item::Inductive { recs, .. } = &mut k.item {
                recs[0].uparams += 2;
            }
        }),
    ));
    out.push(definition_vector(
        "a rule whose ctor is a type",
        &mutate(&|k| {
            if let Item::Inductive { recs, .. } = &mut k.item {
                recs[0].rules[0].ctor = Ref::Own(0);
            }
        }),
    ));
    out.push(definition_vector(
        "a definition that cites a goal",
        &kdefinition(&Kernel {
            facts: None,
            table: {
                let mut b = TableBuilder::default();
                term(&mut b, &c("Nat"));
                term(
                    &mut b,
                    &T::Const(Ref::Goal(cited_goal.content_hash()), vec![]),
                );
                b.finish(0)
            },
            item: Item::Opaque {
                name: dotted_name("cites"),
                ty: 0,
                value: 1,
            },
        }),
    ));
    let quot = definition_of(builtins, "Quot");
    out.push(definition_vector(
        "Quot constants with the wrong universe parameters",
        &{
            let mut k = kernel_of(&quot.body);
            if let Item::Quot { consts } = &mut k.item {
                consts.swap(1, 2);
            }
            kdefinition(&k)
        },
    ));
    let self_def = Kernel {
        facts: None,
        table: {
            let mut b = TableBuilder::default();
            term(&mut b, &c("Nat"));
            term(&mut b, &T::Const(Ref::Own(0), vec![]));
            b.finish(0)
        },
        item: Item::Def {
            ty: 0,
            value: 1,
            hints: Hints::Regular(1),
        },
    };
    out.push(definition_vector(
        "a def that refers to a position of its own",
        &kdefinition(&self_def),
    ));
    out.push(definition_vector(
        "a definition that is an expression",
        &kdefinition(&expr(&c("Nat"), 0)),
    ));

    // Kernel composition, by hand.
    let ktr = |goal: &Goal,
               construction: &Construction,
               objects: Vec<Object>,
               filling: Vec<(Hash, Hash)>| Composition {
        goal: goal.clone(),
        construction: construction.clone(),
        objects,
        translations: vec!["lean4/builtins.ndjson"],
        filling,
    };
    let accepted = |name: &str| Some(!REJECTED_BY_LEAN.contains(&name));
    let mut kernel = |name: &str, comp: Composition| {
        let v = composition_vector(name, comp, &pool, accepted(name));
        compositions.push(v);
    };
    let two_plus_two_t = eq_nat(app(c("Nat.add"), vec![nat("2"), nat("2")]), nat("4"));
    let two_plus_two = expr(&two_plus_two_t, 0);
    let sum_goal = kgoal(&two_plus_two);
    let sum = kconstruction(&expr(&refl_nat(nat("4")), 0));
    let string_type = app(
        cl("Eq", vec![one()]),
        vec![
            c("String"),
            T::Str("ab"),
            app(
                c("String.ofList"),
                vec![app(
                    cl("List.cons", vec![L::Zero]),
                    vec![
                        c("Char"),
                        app(c("Char.ofNat"), vec![nat("97")]),
                        app(
                            cl("List.cons", vec![L::Zero]),
                            vec![
                                c("Char"),
                                app(c("Char.ofNat"), vec![nat("98")]),
                                app(cl("List.nil", vec![L::Zero]), vec![c("Char")]),
                            ],
                        ),
                    ],
                )],
            ),
        ],
    );
    let string_goal = kgoal(&expr(&string_type, 0));
    let string_c = kconstruction(&expr(
        &app(cl("Eq.refl", vec![one()]), vec![c("String"), T::Str("ab")]),
        0,
    ));
    kernel(
        "a natural number literal",
        ktr(&sum_goal, &sum, vec![], vec![]),
    );
    kernel(
        "a string literal",
        ktr(&string_goal, &string_c, vec![], vec![]),
    );
    // A construction that cites the goal it is checked against.
    let cites_sum = kconstruction(&expr(
        &T::Const(Ref::Goal(sum_goal.content_hash()), vec![]),
        0,
    ));
    let four_goal = kgoal(&expr(&eq_nat(nat("4"), nat("4")), 0));
    let sketch_k = kconstruction(&expr(
        &T::Const(Ref::Goal(four_goal.content_hash()), vec![]),
        0,
    ));
    let four = kconstruction(&expr(&refl_nat(nat("4")), 0));
    kernel(
        "a construction that cites a goal, filled",
        ktr(
            &sum_goal,
            &sketch_k,
            vec![
                Object::Goal(four_goal.clone()),
                Object::Construction(four.clone()),
            ],
            vec![(four_goal.content_hash(), four.content_hash())],
        ),
    );
    kernel(
        "a construction that cites a goal, open: the export of acceptance",
        ktr(
            &sum_goal,
            &sketch_k,
            vec![Object::Goal(four_goal.clone())],
            vec![],
        ),
    );
    let by_value = kconstruction(&expr(
        &T::Const(
            Ref::Value(four.content_hash(), four_goal.content_hash()),
            vec![],
        ),
        0,
    ));
    kernel(
        "a construction that cites a construction by value",
        ktr(
            &sum_goal,
            &by_value,
            vec![
                Object::Goal(four_goal.clone()),
                Object::Construction(four.clone()),
            ],
            vec![],
        ),
    );
    // `four` proves `4 = 4` and, as `2 + 2` reduces to `4`, `2 + 2 = 4`: one construction of two
    // goals, cited by value as each. They are two constants, `<four>.<4 = 4>` and
    // `<four>.<2 + 2 = 4>`, so one export declares both.
    let both = kconstruction(&expr(
        &app(
            T::Lam(
                Box::new(two_plus_two_t.clone()),
                Box::new(T::Const(
                    Ref::Value(four.content_hash(), four_goal.content_hash()),
                    vec![],
                )),
            ),
            vec![T::Const(
                Ref::Value(four.content_hash(), sum_goal.content_hash()),
                vec![],
            )],
        ),
        0,
    ));
    kernel(
        "a construction that cites one construction by value as a construction of two goals",
        ktr(
            &four_goal,
            &both,
            vec![
                Object::Goal(sum_goal.clone()),
                Object::Construction(four.clone()),
            ],
            vec![],
        ),
    );
    let double = Kernel {
        facts: None,
        table: {
            let mut b = TableBuilder::default();
            let ty = T::Forall(Box::new(c("Nat")), Box::new(c("Nat")));
            let value = T::Lam(
                Box::new(c("Nat")),
                Box::new(app(c("Nat.add"), vec![T::BVar(0), T::BVar(0)])),
            );
            term(&mut b, &ty);
            term(&mut b, &value);
            b.finish(0)
        },
        item: Item::Def {
            ty: 0,
            value: 0,
            hints: Hints::Regular(2),
        },
    };
    let double = {
        let ty = double
            .table
            .exprs
            .iter()
            .position(|e| matches!(e, Expr::Forall(..)))
            .unwrap();
        let value = double
            .table
            .exprs
            .iter()
            .position(|e| matches!(e, Expr::Lam(..)))
            .unwrap();
        Kernel {
            facts: None,
            item: Item::Def {
                ty,
                value,
                hints: Hints::Regular(2),
            },
            ..double
        }
    };
    double.check().unwrap();
    let double_d = kdefinition(&double);
    let double_goal = kgoal(&expr(
        &eq_nat(
            app(
                T::Const(Ref::Def(double_d.content_hash()), vec![]),
                vec![nat("2")],
            ),
            nat("4"),
        ),
        0,
    ));
    let doubled = kconstruction(&expr(&refl_nat(nat("4")), 0));
    kernel(
        "a goal over a definition",
        ktr(
            &double_goal,
            &doubled,
            vec![Object::Definition(double_d.clone())],
            vec![],
        ),
    );
    let cheat = Kernel {
        facts: None,
        table: expr(&eq_nat(nat("2"), nat("3")), 0).table,
        item: Item::Axiom {
            name: dotted_name("cheat"),
            ty: 0,
        },
    };
    let cheat = {
        let ty = cheat.table.exprs.len() - 1;
        Kernel {
            facts: None,
            item: Item::Axiom {
                name: dotted_name("cheat"),
                ty,
            },
            ..cheat
        }
    };
    let cheat_d = kdefinition(&cheat);
    for n in ["Nat.add", "List", "Quot", "String.ofList", "propext"] {
        definitions.push(definition_vector_of(
            &format!("the built-in {n}"),
            named(&pool["lean4/builtins.ndjson"], n).hash().unwrap(),
            vec![],
            vec!["lean4/builtins.ndjson"],
            &pool,
        ));
    }
    definitions.push(definition_vector_of(
        "a definition over the built-ins",
        double_d.content_hash(),
        vec![Object::Definition(double_d.clone())],
        vec!["lean4/builtins.ndjson"],
        &pool,
    ));
    definitions.push(definition_vector_of(
        "an axiom of its own",
        cheat_d.content_hash(),
        vec![Object::Definition(cheat_d.clone())],
        vec!["lean4/builtins.ndjson"],
        &pool,
    ));
    let ill_typed = {
        let k = Kernel {
            facts: None,
            table: {
                let mut b = TableBuilder::default();
                term(&mut b, &T::Forall(Box::new(c("Nat")), Box::new(c("Nat"))));
                term(&mut b, &c("Nat"));
                b.finish(0)
            },
            item: Item::Axiom {
                name: dotted_name("illTyped"),
                ty: 0,
            },
        };
        let ty = k
            .table
            .exprs
            .iter()
            .position(|e| matches!(e, Expr::Forall(..)))
            .unwrap();
        let value = k
            .table
            .exprs
            .iter()
            .position(|e| matches!(e, Expr::Const(..)))
            .unwrap();
        let k = Kernel {
            facts: None,
            item: Item::Def {
                ty,
                value,
                hints: Hints::Regular(1),
            },
            ..k
        };
        k.check().unwrap();
        kdefinition(&k)
    };
    definitions.push(definition_vector_of(
        "a definition whose value doesn't have its type",
        ill_typed.content_hash(),
        vec![Object::Definition(ill_typed)],
        vec!["lean4/builtins.ndjson"],
        &pool,
    ));
    definitions.push(definition_vector_of(
        "a definition that refers to one that is missing",
        double_d.content_hash(),
        vec![Object::Definition(double_d.clone())],
        vec![],
        &pool,
    ));
    let false_goal = kgoal(&expr(&eq_nat(nat("2"), nat("3")), 0));
    let by_axiom = kconstruction(&expr(
        &T::Const(Ref::Def(cheat_d.content_hash()), vec![]),
        0,
    ));
    kernel(
        "a construction that rests on an axiom of its own",
        ktr(
            &false_goal,
            &by_axiom,
            vec![Object::Definition(cheat_d)],
            vec![],
        ),
    );
    let wrong = kconstruction(&expr(&refl_nat(nat("5")), 0));
    let wrong_goal = kgoal(&expr(
        &eq_nat(app(c("Nat.add"), vec![nat("2"), nat("2")]), nat("5")),
        0,
    ));
    kernel(
        "a construction whose term doesn't have its goal's type",
        ktr(&wrong_goal, &wrong, vec![], vec![]),
    );
    kernel(
        "a construction that cites a goal, filled by a construction that doesn't satisfy it",
        ktr(
            &sum_goal,
            &sketch_k,
            vec![
                Object::Goal(four_goal.clone()),
                Object::Construction(wrong.clone()),
            ],
            vec![(four_goal.content_hash(), wrong.content_hash())],
        ),
    );
    for (name, comp) in [
        (
            "a goal over a definition that is missing",
            Composition {
                translations: vec![BUILTINS_1],
                ..ktr(&double_goal, &doubled, vec![], vec![])
            },
        ),
        (
            "a construction that cites a goal, filled by itself",
            ktr(
                &sum_goal,
                &cites_sum,
                vec![Object::Goal(sum_goal.clone())],
                vec![(sum_goal.content_hash(), cites_sum.content_hash())],
            ),
        ),
        (
            "a construction whose cited goal is missing",
            ktr(&sum_goal, &sketch_k, vec![], vec![]),
        ),
        (
            "a construction cited by value that is missing",
            ktr(
                &sum_goal,
                &by_value,
                vec![Object::Goal(four_goal.clone())],
                vec![],
            ),
        ),
        (
            "a def reference to a construction",
            ktr(
                &sum_goal,
                &kconstruction(&expr(&T::Const(Ref::Def(four.content_hash()), vec![]), 0)),
                vec![Object::Construction(four.clone())],
                vec![],
            ),
        ),
        (
            "a cited goal in source form",
            ktr(
                &sum_goal,
                &kconstruction(&expr(&T::Const(Ref::Goal(g.content_hash()), vec![]), 0)),
                vec![Object::Goal(g.clone())],
                vec![],
            ),
        ),
    ] {
        compositions.push(composition_vector(name, comp, &pool, None));
    }

    // Kernel composition of translated theorems.
    for n in ["p1", "p3", "p4", "p6", "p7", "p8", "p9", "t"] {
        let (c, g) = construction_of(tests, n);
        let comp = Composition {
            goal: g,
            construction: c,
            objects: vec![],
            translations: vec!["lean4/tests.ndjson"],
            filling: vec![],
        };
        compositions.push(composition_vector(
            &format!("the theorem {n} of Tests.lean"),
            comp,
            &pool,
            Some(true),
        ));
    }

    // Holes.lean: each `sorry` is a hole. The split of `double_even` answers its goal and needs
    // the step `n + n = 2 * n`, which is the goal of `two_mul_step`, stated on its own.
    // `double_even` (all `sorry`) and `four_even'` (which is `four_even`) need their own goals.
    let holes = &pool["lean4/holes.ndjson"];
    let (split, split_goal) = construction_of(holes, "double_even_split");
    let (_, double_even) = construction_of(holes, "double_even");
    let (_, step) = construction_of(holes, "two_mul_step");
    assert_eq!(split_goal, double_even);
    let needs =
        |c: &Construction, g: &Goal| Object::Construction(c.clone()).links_to(&g.content_hash());
    assert!(needs(&split, &step));
    // A pure program, `double`, with its evidence left as the same step.
    let (program, _) = construction_of(holes, "double_program");
    assert!(needs(&program, &step));
    for own in ["double_even", "four_even'"] {
        let (c, g) = construction_of(holes, own);
        assert!(needs(&c, &g), "{own}");
    }
    // Every enclosing binder is kept: `split_hyp`'s hole keeps `hp`, which its conclusion doesn't
    // use, `split_let`'s keeps the `let` with its value, and `two_steps`'s second keeps the
    // `have` before it as a hypothesis. Each is the goal of a theorem that states it on its own.
    for (split, own) in [
        ("split_hyp", "keep_hyp"),
        ("split_let", "keep_let"),
        ("two_steps", "keep_two_steps"),
    ] {
        let (c, _) = construction_of(holes, split);
        let (_, g) = construction_of(holes, own);
        assert!(needs(&c, &g), "{split}");
    }
    for n in [
        "double_two",
        "double_even",
        "four_even",
        "four_even'",
        "two_even",
        "double_even_split",
        "two_mul_step",
        "double_program",
        "split_hyp",
        "keep_hyp",
        "split_let",
        "keep_let",
        "two_steps",
        "keep_two_steps",
    ] {
        let (c, g) = construction_of(holes, n);
        compositions.push(composition_vector(
            &format!("the theorem {n} of Holes.lean"),
            Composition {
                goal: g,
                construction: c,
                objects: vec![],
                translations: vec!["lean4/holes.ndjson"],
                filling: vec![],
            },
            &pool,
            Some(true),
        ));
    }

    // Annotations.lean: `Flat` is declared as `optParam` is, but in the language of the
    // built-ins' table rather than the base language, so it has a reference of its own.
    let annotations = &pool["lean4/annotations.ndjson"];
    assert_ne!(named(annotations, "Flat"), builtin("optParam"));
    for n in ["flat_rel", "flat_tree", "opt_fields", "nested"] {
        let (c, g) = construction_of(annotations, n);
        compositions.push(composition_vector(
            &format!("the theorem {n} of Annotations.lean"),
            Composition {
                goal: g,
                construction: c,
                objects: vec![],
                translations: vec!["lean4/annotations.ndjson"],
                filling: vec![],
            },
            &pool,
            Some(true),
        ));
    }

    // Names.lean: types, constructors and opaques carry their names, so `LT` and `LE` are two
    // objects, and the `rfl` proof of `@LT = @LT` doesn't prove `@LT = @LE`. Definitions don't:
    // `one` and `uno` are one object.
    let names = &pool["lean4/names.ndjson"];
    for (a, b) in [
        ("LT", "LE"),
        ("LT.mk", "LE.mk"),
        ("Point", "Pair"),
        ("secretA", "secretB"),
    ] {
        assert_ne!(named(names, a), named(names, b), "{a} {b}");
    }
    assert_eq!(named(names, "one"), named(names, "uno"));
    assert_ne!(
        construction_of(names, "point_comm").1,
        construction_of(names, "pair_comm").1
    );
    for (proof, goal, accepted) in [
        ("lt_is_lt", "lt_is_lt", true),
        ("lt_is_lt", "lt_is_le", false),
        ("a_is_a", "a_is_a", true),
        ("a_is_a", "a_is_b", false),
        ("point_comm", "point_comm", true),
        ("point_comm", "pair_comm", false),
        ("one_is_uno", "one_is_uno", true),
    ] {
        let (c, _) = construction_of(names, proof);
        let (_, g) = construction_of(names, goal);
        compositions.push(composition_vector(
            &format!("the proof of {proof} of Names.lean, checked against the goal of {goal}"),
            Composition {
                goal: g,
                construction: c,
                objects: vec![],
                translations: vec!["lean4/names.ndjson"],
                filling: vec![],
            },
            &pool,
            Some(accepted),
        ));
    }
    let secret = definition_of(names, "secretA");
    out.push(definition_vector(
        "an opaque without its name",
        &Definition {
            body: {
                let mut v = secret.body.clone();
                entries(&mut v).retain(|(k, _)| k != b"name");
                v
            },
            ..secret.clone()
        },
    ));
    let point = definition_of(names, "Point");
    out.push(definition_vector(
        "an inductive block whose constructor has its type's name",
        &Definition {
            body: {
                let mut k = kernel_of(&point.body);
                if let Item::Inductive { types, .. } = &mut k.item {
                    types[0].ctors[0].name = types[0].name.clone();
                }
                k.to_value()
            },
            ..point.clone()
        },
    ));

    // A theorem whose export only 4.37.0-rc1's kernel accepts (EtaPartial.lean); 4.35.0's kernel
    // rejects the same export. The two kernels are two checkers that disagree.
    let (c, g) = construction_of(&pool["lean4/eta-partial.ndjson"], "eta_partial");
    assert_eq!(g.language, lean_2());
    compositions.push(composition_vector(
        "eta for a partly applied structure constructor, under 4.37.0-rc1",
        Composition {
            goal: g,
            construction: c,
            objects: vec![],
            translations: vec!["lean4/eta-partial.ndjson"],
            filling: vec![],
        },
        &pool,
        Some(true),
    ));

    let programs = programs_vectors(&pool, &mut compositions);

    // Translations.
    let translations: Vec<Json> = pool
        .iter()
        .map(|(file, t)| {
            json!({
                "export": file,
                "with": with_of(file),
                "language": built(builtins_of(file)).0.to_string(),
                "objects": t.objects.keys().map(|h| h.to_string()).collect::<Vec<_>>(),
                "refs": t.refs.iter().map(|(n, r)| (dotted(n), ref_json(r))).collect::<serde_json::Map<_, _>>(),
                "untranslated": t.untranslated.iter().map(dotted).collect::<Vec<_>>(),
            })
        })
        .collect();
    // Each release's language is the table of its built-ins' references.
    for (file, format) in [
        (BUILTINS_1, "3.1.0"),
        (BUILTINS_2, "3.1.0"),
        (BUILTINS_3, FORMAT_3),
    ] {
        let (l, t) = built(file);
        let table = lean4::table_in(&t.objects, l).unwrap();
        assert_eq!(table.len(), lean4::builtins::names(format).len());
        for b in &table {
            assert_eq!(named(t, &b.name), b.reference, "{}", b.name);
        }
    }

    facts::vectors(&pool, &mut out, &mut compositions, &mut definitions);

    json!({
        "description": "The Lean 4 language family (spec/languages/lean4.md). `family` and `base` are the hex of the family and of the base language, with their content hashes, `facts_family` and `facts_base` those of the family with facts (spec/languages/lean4-facts.md), and `languages` gives the content hash of the language of each release whose built-ins the vectors translate (Section 2). In `vectors`, each vector has a `goal`, a `construction` or a `definition`, each the hex of an object that is valid under spec/core.md. A vector is `valid` if its goal, its construction as a construction for its goal, or its definition is well-formed; an implementation MUST reject every other. In `compositions`, composition is given `construction`, checked against `goal`, the objects in `objects` and those that translating each export in `translations` makes, and `filling`, which maps the content hash of each cited goal it assigns to the content hash of a construction. Source composition (Section 6.1) MUST form exactly `module`, and kernel composition (Section 6.2), for the release `release` built from the commit `commit`, whose language is `language` and whose exports have the format version `format` (3.1.0 if there is none), an export whose SHA-256 is `export_sha256` (hex), or fail if it is null; `open` lists the content hashes of the cited goals that `filling` leaves open. `axioms` are the axioms involved beyond the built-in table's, other than those of the open cited goals, and `accepted` is whether Lean's kernel accepts the export, as tools/lean4/Check.lean reports. The exports themselves are not given: tools/lean4/exports.py writes them out. In `definitions`, kernel composition of the definition whose content hash is `definition`, given the objects in `objects` and those that translating each export in `translations` makes, MUST form an export whose SHA-256 is `export_sha256` for the release `release`, `commit` and `language` as in `compositions`, or fail if it is null; `axioms` and `accepted` are as in `compositions`, with the definition itself among the axioms if it is one, and `open` lists the content hashes of the cited goals that the constructions it cites by value leave open, each an axiom of its type. In `translations`, translating the export in the file `export` (relative to this directory), with the references of the translation of `with` if it is not null, MUST give the language whose content hash is `language` and make exactly the objects whose content hashes are `objects`, with the reference `refs` for each constant, and no translation for those in `untranslated`. In `exports`, translating the export `export` (its text), with the references of the translation of `with`, MUST be refused exactly if `refused` is true; where there are `refs` and `untranslated`, it MUST give those, as in `translations`. `fields` says what a number holds in fields that no release has, as if Appendix A of spec/languages/lean4-facts.md had them. `accepted` is null for an export with a field that no release reads. In `programs` (Section 10), `library` gives the reference of each constant of the library in the language of 4.35.0. For each of `goals`, the uses that a runner reads from the goal `goal` (Section 10.2) MUST be `uses`, each a signature's content hash with the names of its operations, or the goal MUST be refused as no program goal if `uses` is null. For each of `steps`, the goal that the machine `m`, the `term` of the construction `machine`, started with the datum `input` and resumed with each datum of `responses` (each the hex of its encoding), takes the action `action` next (`request`: the signature's content hash, the operation and the hex of the arguments; `halt`: the hex of the result) MUST be `goal`, and `accepted` is whether Lean's kernel accepts `@Eq.refl.{1} Action ⌜a⌝` against it, as the composition of the same name shows. For each of `machines`, the machine that a runner reads from the construction `program` (Section 10.4) MUST be the `term` of the construction `machine`, or the construction MUST be refused if `machine` is null. For each of `splits` (Section 10.5), the obligation of the machine `m`, the `term` of the construction `machine`, against the goal `goal` MUST be the goal `obligation`, whose content hash is `obligation_hash`, and its sketch MUST be the construction `sketch`, whose content hash is `sketch_hash`; both MUST be refused if they are null, since `goal` is then no program goal.",
        "family": encoded(&Object::LanguageFamily(lean4::Family::Fixed.object())),
        "family_hash": Object::LanguageFamily(lean4::Family::Fixed.object()).content_hash().to_string(),
        "base": encoded(&Object::Language(lean4::base(lean4::Family::Fixed))),
        "base_hash": Object::Language(lean4::base(lean4::Family::Fixed)).content_hash().to_string(),
        "facts_family": encoded(&Object::LanguageFamily(lean4::Family::Facts.object())),
        "facts_family_hash": Object::LanguageFamily(lean4::Family::Facts.object()).content_hash().to_string(),
        "facts_base": encoded(&Object::Language(lean4::base(lean4::Family::Facts))),
        "facts_base_hash": Object::Language(lean4::base(lean4::Family::Facts)).content_hash().to_string(),
        "languages": {
            RELEASE_1.0: lean().to_string(),
            RELEASE_2.0: lean_2().to_string(),
            RELEASE_3.0: lean_3().to_string(),
        },
        "vectors": out,
        "compositions": compositions,
        "definitions": definitions,
        "programs": programs,
        "translations": translations,
        "exports": exports().into_iter().chain(facts::exports()).collect::<Vec<_>>(),
    })
}

// --- Programs (Section 10)

/// The reference of `n` in the translation of Programs.lean, or of the built-ins it was translated
/// with.
fn programs_ref(programs: &Translation, n: &str) -> Option<Ref> {
    let name: Name = n.split('.').map(|p| NamePart::Str(p.into())).collect();
    programs
        .refs
        .get(&name)
        .or_else(|| builtin_refs().get(&name))
        .copied()
}

/// `e` as a `lean4/expr` of its own: the nodes that it reaches, in a canonical table, with each
/// reference passed through `f`.
fn subexpr(table: &kernel::Table, e: usize, f: impl Fn(Ref) -> Ref) -> Kernel {
    let (levels, exprs) = kernel::canonical(table, &[e]);
    let exprs = exprs
        .into_iter()
        .map(|x| match x {
            Expr::Const(r, ls) => Expr::Const(f(r), ls),
            x => x,
        })
        .collect();
    let t = kernel::Table {
        uparams: table.uparams,
        levels,
        exprs,
    };
    let n = t.exprs.len() - 1;
    let (levels, exprs) = kernel::canonical(&t, &[n]);
    Kernel {
        facts: None,
        table: kernel::Table {
            uparams: t.uparams,
            levels,
            exprs,
        },
        item: Item::Expr,
    }
}

fn programs_vectors(pool: &BTreeMap<&str, Translation>, compositions: &mut Vec<Json>) -> Json {
    use cronch_protocol::lean4::programs::{self, Action, Library};
    let t = &pool["lean4/programs.ndjson"];
    let library = Library::new(lean4::Family::Fixed, lean(), |n| programs_ref(t, n)).unwrap();
    let def_ref = |n: &str| programs_ref(t, n).unwrap();
    // The constructions of the translated theorems, by goal.
    let mut objects: BTreeMap<Hash, Object> = pool["lean4/builtins.ndjson"].objects.clone();
    objects.extend(t.objects.clone());
    // Two theorems may share a goal, as `Iff.refl` and `Iff.rfl` do; the one whose proof doesn't
    // cite that goal itself is kept.
    let mut proofs: BTreeMap<Hash, Hash> = BTreeMap::new();
    for r in t.refs.values() {
        if let Ref::Value(c, g) = r {
            if !objects[c].links_to(g) {
                proofs.insert(*g, *c);
            }
        }
    }
    // A filling for `c` against `g` that assigns each cited goal the translation's proof of it, as
    // far as that leaves no cycle.
    let closed = |c: &Construction, g: &Goal| -> Vec<(Hash, Hash)> {
        let (release, language) = checker(&g.language);
        let mut filling: BTreeMap<Hash, Hash> = BTreeMap::new();
        loop {
            let open = lean4::export_with_open_goals(c, g, &objects, &filling, &release, &language)
                .unwrap()
                .open;
            let mut grew = false;
            for o in open {
                if let Some(p) = proofs.get(&o) {
                    filling.insert(o, *p);
                    if lean4::export_with_open_goals(c, g, &objects, &filling, &release, &language)
                        .is_ok()
                    {
                        grew = true;
                    } else {
                        filling.remove(&o);
                    }
                }
            }
            if !grew {
                return filling.into_iter().collect();
            }
        }
    };

    // The value of the abbreviation `abbrev`, as a goal in the language of 4.35.0.
    let abbreviation = |abbrev: &str| {
        let k = kernel_of(&definition_of(t, abbrev).body);
        let Item::Def { value, .. } = k.item else {
            panic!()
        };
        Goal {
            language: lean(),
            spec: subexpr(&k.table, value, |r| r).to_value(),
        }
    };
    // The program goal of `uses` and the definition `property`, which must be the type that Lean
    // elaborates the abbreviation `abbrev` to.
    let program_goal = |uses: programs::Uses, property: &str, abbrev: &str| {
        let goal = programs::goal(
            &uses,
            &expr(&T::Const(def_ref(property), vec![]), 0),
            &library,
        )
        .unwrap();
        assert_eq!(goal, abbreviation(abbrev), "the program goal of {abbrev}");
        assert_eq!(programs::uses(&goal, &library).unwrap(), uses, "{abbrev}");
        goal
    };
    // The HTTP getter's: it may request only `get` of `http`. `double`'s: no uses.
    let http = super::signatures::signature("http")
        .content_hash()
        .to_string();
    let host = program_goal(
        vec![(http.clone(), vec!["get".into()])],
        "Ensures",
        "HttpGetter",
    );
    let double_host = program_goal(vec![], "EnsuresDouble", "Double");

    // The getter's construction is the value of `getterProgram`, `⟨getter, getter_ok⟩`, with
    // `getter_ok` a cited goal, filled by its proof. The tracker's is the same term with
    // `tracker` in place of `getter`.
    let as_hole = |r| match r {
        Ref::Value(_, g) => Ref::Goal(g),
        r => r,
    };
    // The value of the definition `program`, `⟨machine, proof⟩`, with each reference passed
    // through `f`.
    let term = |program: &str, f: &dyn Fn(Ref) -> Ref| {
        let k = kernel_of(&definition_of(t, program).body);
        let Item::Def { value, .. } = k.item else {
            panic!()
        };
        subexpr(&k.table, value, f)
    };
    let getter = term("getterProgram", &as_hole);
    let tracker = term("getterProgram", &|r| {
        if r == def_ref("getter") {
            def_ref("tracker")
        } else {
            as_hole(r)
        }
    });
    let double = term("doubleProgram", &as_hole);
    for (name, term, goal, accepted) in [
        (
            "the HTTP getter against its program goal",
            &getter,
            &host,
            true,
        ),
        (
            "the tracker against the HTTP getter's program goal, with the getter's proof",
            &tracker,
            &host,
            false,
        ),
        (
            "the pure program double against its program goal",
            &double,
            &double_host,
            true,
        ),
    ] {
        compositions.push(composition_vector(
            name,
            Composition {
                goal: goal.clone(),
                construction: kconstruction(term),
                objects: vec![],
                translations: vec!["lean4/programs.ndjson"],
                filling: closed(&kconstruction(term), goal),
            },
            pool,
            Some(accepted),
        ));
    }
    let (c, g) = construction_of(t, "tracker_fails");
    let fails_construction = c.clone();
    compositions.push(composition_vector(
        "the tracker has no proof: the theorem tracker_fails of Programs.lean",
        Composition {
            filling: closed(&c, &g),
            goal: g,
            construction: c,
            objects: vec![],
            translations: vec!["lean4/programs.ndjson"],
        },
        pool,
        Some(true),
    ));

    // Steps: each is the goal that the machine takes this action next, constructed by `rfl`.
    let url = super::t("https://example.com/");
    let get = |u: &str| super::m(vec![("uri", super::t(u)), ("fields", super::arr(vec![]))]);
    let response = super::m(vec![
        ("status", Value::Uint(200)),
        ("fields", super::arr(vec![])),
        ("content", Value::Bytes(b"hi".to_vec())),
    ]);
    let request = |u: &str| Action::Request {
        signature: http.clone(),
        operation: "get".into(),
        args: get(u),
    };
    let mut steps = Vec::new();
    for (name, machine, responses, action, accepted) in [
        (
            "the getter's first action: GET the url",
            "getter",
            vec![],
            request("https://example.com/"),
            true,
        ),
        (
            "the getter's second action: halt with the response",
            "getter",
            vec![response.clone()],
            Action::Halt(response.clone()),
            true,
        ),
        (
            "the tracker's first action: GET the tracker, which the grant allows",
            "tracker",
            vec![],
            request("https://tracker.example/ping"),
            true,
        ),
        (
            "not the getter's first action: GET the tracker",
            "getter",
            vec![],
            request("https://tracker.example/ping"),
            false,
        ),
    ] {
        let m = expr(&T::Const(def_ref(machine), vec![]), 0);
        let g = programs::step_goal(&m, &url, &responses, &action, &library).unwrap();
        let a = programs::action(&action, &library).unwrap();
        // `@Eq.refl.{1} Action ⌜a⌝`
        let refl = kernel_app(builtin("Eq.refl"), vec![1], vec![def_ref("Action")], &a);
        assert_eq!(
            programs::step_construction(&action, &library).unwrap(),
            kconstruction(&refl),
            "{name}"
        );
        compositions.push(composition_vector(
            name,
            Composition {
                filling: closed(&kconstruction(&refl), &g),
                goal: g.clone(),
                construction: kconstruction(&refl),
                objects: vec![],
                translations: vec!["lean4/programs.ndjson"],
            },
            pool,
            Some(accepted),
        ));
        let (input_hex, response_hex): (String, Vec<String>) = (
            hex(&cronch_protocol::cbor::encode(&url)),
            responses
                .iter()
                .map(|r| hex(&cronch_protocol::cbor::encode(r)))
                .collect(),
        );
        steps.push(json!({
            "name": name,
            "machine": encoded(&Object::Construction(kconstruction(&m))),
            "input": input_hex,
            "responses": response_hex,
            "action": match &action {
                Action::Request { signature, operation, args } => json!({"request": [signature, operation, hex(&cronch_protocol::cbor::encode(args))]}),
                Action::Halt(r) => json!({"halt": hex(&cronch_protocol::cbor::encode(r))}),
            },
            "goal": encoded(&Object::Goal(g)),
            "accepted": accepted,
        }));
    }

    // What a runner reads from each goal: its uses, or null if it isn't a program goal.
    let (_, fails) = construction_of(t, "tracker_fails");
    let goals: Vec<Json> = [
        ("the HTTP getter", &host),
        ("the pure program double", &double_host),
        (
            "the HTTP getter's type with the signature named by a definition",
            &abbreviation("HttpGetterByName"),
        ),
        ("the theorem tracker_fails, which is no program", &fails),
    ]
    .iter()
    .map(|(name, goal)| {
        let uses = programs::uses(goal, &library).ok();
        json!({
            "name": name,
            "goal": encoded(&Object::Goal((*goal).clone())),
            "goal_hash": goal.content_hash().to_string(),
            "uses": uses,
        })
    })
    .collect::<Vec<_>>();
    // The machine a runner reads from each program: `m` of `Subtype.mk m h`, or null.
    let machines: Vec<Json> = [
        ("the HTTP getter", kconstruction(&getter)),
        ("the pure program double", kconstruction(&double)),
        (
            "the tracker paired with the getter's proof",
            kconstruction(&tracker),
        ),
        (
            "the theorem tracker_fails, which is no program",
            fails_construction,
        ),
    ]
    .iter()
    .map(|(name, program)| {
        let machine = programs::machine(program, &library)
            .ok()
            .map(|m| encoded(&Object::Construction(kconstruction(&m))));
        json!({
            "name": name,
            "program": encoded(&Object::Construction(program.clone())),
            "machine": machine,
        })
    })
    .collect();
    // The split of each program goal by a machine (Section 10.5): the obligation, and the sketch
    // that cites it. The getter's and double's are their programs exactly, holes and all, so the
    // compositions above show Lean's kernel accepting each sketch against its goal.
    let machine_of =
        |program: &Kernel| programs::machine(&kconstruction(program), &library).unwrap();
    for (program, proof) in [(&getter, "getter_ok"), (&double, "double_ok")] {
        let goal = if proof == "getter_ok" {
            &host
        } else {
            &double_host
        };
        let m = machine_of(program);
        assert_eq!(
            programs::obligation(goal, &m, &library).unwrap(),
            construction_of(t, proof).1,
            "the obligation is the goal of {proof}"
        );
        assert_eq!(
            programs::sketch(goal, &m, &library).unwrap(),
            kconstruction(program),
            "the sketch is the program that cites {proof}"
        );
    }
    let splits: Vec<Json> = [
        ("the HTTP getter", &host, machine_of(&getter)),
        ("the pure program double", &double_host, machine_of(&double)),
        (
            "the tracker against the HTTP getter's program goal",
            &host,
            machine_of(&tracker),
        ),
        (
            "the getter against the getter's type with the signature named by a definition",
            &abbreviation("HttpGetterByName"),
            machine_of(&getter),
        ),
    ]
    .iter()
    .map(|(name, goal, m)| {
        let obligation = programs::obligation(goal, m, &library).ok();
        let sketch = programs::sketch(goal, m, &library).ok();
        json!({
            "name": name,
            "goal": encoded(&Object::Goal((*goal).clone())),
            "machine": encoded(&Object::Construction(kconstruction(m))),
            "obligation": obligation.as_ref().map(|o| encoded(&Object::Goal(o.clone()))),
            "obligation_hash": obligation.map(|o| Object::Goal(o).content_hash().to_string()),
            "sketch": sketch.as_ref().map(|c| encoded(&Object::Construction(c.clone()))),
            "sketch_hash": sketch.map(|c| Object::Construction(c).content_hash().to_string()),
        })
    })
    .collect();
    json!({
        "library": programs::NAMES.iter().chain(["String.ofList", "Char.ofNat"].iter())
            .map(|n| (n.to_string(), ref_json(&programs_ref(t, n).unwrap())))
            .collect::<serde_json::Map<_, _>>(),
        "goals": goals,
        "steps": steps,
        "machines": machines,
        "splits": splits,
    })
}

/// `@f.{levels} args... x`, where `x` is the expression of `last`.
fn kernel_app(f: Ref, levels: Vec<u64>, args: Vec<Ref>, last: &Kernel) -> Kernel {
    let mut b = TableBuilder::default();
    let mut memo = BTreeMap::new();
    let ls: Vec<usize> = levels
        .iter()
        .map(|n| (0..*n).fold(b.level(Level::Zero), |l, _| b.level(Level::Succ(l))))
        .collect();
    let mut e = b.expr(Expr::Const(f, ls));
    for a in args {
        let a = b.expr(Expr::Const(a, vec![]));
        e = b.expr(Expr::App(e, a));
    }
    let x = copy_expr(&mut b, &last.table, last.table.exprs.len() - 1, &mut memo);
    let root = b.expr(Expr::App(e, x));
    let t = b.finish(0);
    let (levels, exprs) = kernel::canonical(&t, &[root]);
    Kernel {
        facts: None,
        table: kernel::Table {
            uparams: 0,
            levels,
            exprs,
        },
        item: Item::Expr,
    }
}

fn copy_expr(
    b: &mut TableBuilder,
    from: &kernel::Table,
    i: usize,
    memo: &mut BTreeMap<usize, usize>,
) -> usize {
    if let Some(j) = memo.get(&i) {
        return *j;
    }
    let lv = |b: &mut TableBuilder, l: usize| copy_level(b, from, l);
    let e = match from.exprs[i].clone() {
        Expr::Sort(l) => Expr::Sort(lv(b, l)),
        Expr::Const(r, ls) => Expr::Const(r, ls.into_iter().map(|l| lv(b, l)).collect()),
        Expr::App(f, a) => {
            let (f, a) = (copy_expr(b, from, f, memo), copy_expr(b, from, a, memo));
            Expr::App(f, a)
        }
        Expr::Lam(x, y) => {
            let (x, y) = (copy_expr(b, from, x, memo), copy_expr(b, from, y, memo));
            Expr::Lam(x, y)
        }
        Expr::Forall(x, y) => {
            let (x, y) = (copy_expr(b, from, x, memo), copy_expr(b, from, y, memo));
            Expr::Forall(x, y)
        }
        Expr::Let(x, y, z) => {
            let (x, y, z) = (
                copy_expr(b, from, x, memo),
                copy_expr(b, from, y, memo),
                copy_expr(b, from, z, memo),
            );
            Expr::Let(x, y, z)
        }
        Expr::Proj(r, n, x) => Expr::Proj(r, n, copy_expr(b, from, x, memo)),
        e => e,
    };
    let j = b.expr(e);
    memo.insert(i, j);
    j
}

fn copy_level(b: &mut TableBuilder, from: &kernel::Table, l: usize) -> usize {
    let l = match from.levels[l].clone() {
        Level::Succ(a) => Level::Succ(copy_level(b, from, a)),
        Level::Max(x, y) => Level::Max(copy_level(b, from, x), copy_level(b, from, y)),
        Level::IMax(x, y) => Level::IMax(copy_level(b, from, x), copy_level(b, from, y)),
        l => l,
    };
    b.level(l)
}
