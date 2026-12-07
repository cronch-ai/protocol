use super::{hex, Json};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::lean4::builtins::{VERSION_1, VERSION_2};
use cronch_protocol::lean4::kernel::{Expr, Hints, Item, Kernel, Level, Ref, TableBuilder};
use cronch_protocol::lean4::translate::{self, Export, Translation};
use cronch_protocol::lean4::{self, citation_name, hole_name, Name, NamePart, Source};
use cronch_protocol::{Construction, Definition, Goal, Hash, Holes, Object};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const LEAN: &str = "lean4@1";
pub const RELEASE: &str = "4.35.0";

/// Version 2, and its one release.
pub const LEAN_2: &str = "lean4@2";

/// The `lean4` version each export in the pool is translated under: version 1, unless listed.
const VERSION_2_EXPORTS: [&str; 2] = ["lean4/builtins-2.ndjson", "lean4/eta-partial.ndjson"];

fn spec_lang_of(file: &str) -> &'static str {
    if VERSION_2_EXPORTS.contains(&file) {
        LEAN_2
    } else {
        LEAN
    }
}

fn encoded(object: &Object) -> String {
    hex(&object.encode())
}

// --- Source form

fn source(text: &str) -> Vec<u8> {
    Source {
        release: RELEASE.into(),
        text: text.into(),
    }
    .encode()
}

fn sgoal(text: &str) -> Goal {
    Goal {
        spec_lang: LEAN.into(),
        spec: source(text),
        context: BTreeSet::new(),
    }
}

fn sconstruction(goal: &Goal, term: &str, holes: Vec<Goal>, deps: Vec<Hash>) -> Construction {
    Construction {
        goal: goal.content_hash(),
        term: source(term),
        holes: holes.into_iter().collect::<Holes>(),
        deps: deps.into_iter().collect(),
    }
}

fn decl(name: &str, spec: &str, term: &str) -> String {
    format!("def {name} : {spec} :=\n{term}\n\n")
}

// --- Vectors

fn goal_vector(name: &str, goal: &Goal) -> Json {
    let valid = lean4::check_goal(goal).is_ok();
    let mut v =
        json!({ "name": name, "goal": encoded(&Object::Goal(goal.clone())), "valid": valid });
    if valid {
        v["hole_name"] = json!(hole_name(&goal.content_hash()));
    }
    v
}

fn construction_vector(name: &str, goal: &Goal, c: &Construction) -> Json {
    let valid = lean4::check_construction(c, goal).is_ok();
    let mut v = json!({
        "name": name,
        "goal": encoded(&Object::Goal(goal.clone())),
        "construction": encoded(&Object::Construction(c.clone())),
        "valid": valid,
    });
    if valid {
        v["citation_name"] = json!(citation_name(&c.content_hash()));
    }
    v
}

fn definition_vector(name: &str, d: &Definition) -> Json {
    json!({
        "name": name,
        "definition": encoded(&Object::Definition(d.clone())),
        "valid": lean4::check_definition(d).is_ok(),
    })
}

/// A composition, with the objects it is given: `objects` and the translations of the exports
/// named in `translations`.
struct Composition<'a> {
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
    let mut objects: BTreeMap<Hash, Object> = BTreeMap::new();
    for t in &c.translations {
        objects.extend(pool[t].objects.clone());
    }
    for o in &c.objects {
        objects.insert(o.content_hash(), o.clone());
    }
    let filling: BTreeMap<Hash, Hash> = c.filling.iter().copied().collect();
    let kernel = matches!(
        objects.get(&c.construction.goal).map(|g| match g {
            Object::Goal(g) => lean4::read(&g.spec).map(|f| matches!(f, lean4::Form::Kernel(_))),
            _ => Ok(false),
        }),
        Some(Ok(true))
    );
    let mut v = json!({
        "name": name,
        "construction": encoded(&Object::Construction(c.construction.clone())),
        "objects": c.objects.iter().map(encoded).collect::<Vec<_>>(),
        "translations": c.translations,
        "filling": filling.iter().map(|(g, c)| (g.to_string(), json!(c.to_string()))).collect::<serde_json::Map<_, _>>(),
    });
    let open = |o: &BTreeSet<Hash>| json!(o.iter().map(|h| h.to_string()).collect::<Vec<_>>());
    if kernel {
        // The release that checks the export: its version's first.
        let release = match objects.get(&c.construction.goal) {
            Some(Object::Goal(g)) => lean4::version(&g.spec_lang).unwrap().releases[0].name,
            _ => RELEASE,
        };
        let export =
            lean4::export_with_open_holes(&c.construction, &objects, &filling, release).ok();
        assert_eq!(export.is_some(), accepted.is_some(), "{name}");
        v["release"] = json!(release);
        v["export"] = json!(export.as_ref().map(|e| &e.formed));
        if let Some(e) = export {
            v["open"] = open(&e.open);
            let axioms = lean4::axioms_with_open_holes(&c.construction, &objects, &filling)
                .unwrap()
                .formed;
            v["axioms"] = json!(axioms.iter().map(|h| h.to_string()).collect::<Vec<_>>());
            v["accepted"] = json!(accepted);
        }
    } else {
        let module =
            lean4::source::module_with_open_holes(&c.construction, &objects, &filling).ok();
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
        T::Nat(n) => Expr::Nat((*n).into()),
        T::Str(s) => Expr::Str((*s).into()),
    };
    b.expr(e)
}

fn expr(t: &T, uparams: u64) -> Kernel {
    let mut b = TableBuilder::default();
    term(&mut b, t);
    Kernel {
        table: b.finish(uparams),
        item: Item::Expr,
    }
}

fn builtin(name: &str) -> Ref {
    VERSION_1.iter().find(|b| b.name == name).unwrap().reference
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
        spec_lang: LEAN.into(),
        spec: t.encode(),
        context: t.hashes(),
    }
}

fn kconstruction(goal: &Goal, t: &Kernel, holes: Vec<Goal>) -> Construction {
    let hole_hashes: BTreeSet<Hash> = holes.iter().map(|h| h.content_hash()).collect();
    Construction {
        goal: goal.content_hash(),
        term: t.encode(),
        holes: holes.into_iter().collect::<Holes>(),
        deps: t.hashes().difference(&hole_hashes).copied().collect(),
    }
}

fn kdefinition(k: &Kernel) -> Definition {
    Definition {
        spec_lang: LEAN.into(),
        body: k.encode(),
        context: k.hashes(),
    }
}

fn with_value(k: &Kernel, f: impl FnOnce(&mut Value)) -> Vec<u8> {
    let mut v = k.to_value();
    f(&mut v);
    cbor::encode(&v)
}

fn entries(v: &mut Value) -> &mut Vec<(Vec<u8>, Value)> {
    match v {
        Value::Map(es) => es,
        _ => unreachable!(),
    }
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

pub fn ref_json(r: &Ref) -> Json {
    match r {
        Ref::Def(h) => json!(["def", h.to_string()]),
        Ref::Member(h, i) => json!(["member", h.to_string(), i]),
        Ref::Own(i) => json!(["self", i]),
        Ref::Lemma(h) => json!(["lemma", h.to_string()]),
        Ref::Value(h) => json!(["value", h.to_string()]),
        Ref::Hole(h) => json!(["hole", h.to_string()]),
    }
}

pub fn translation(dir: &Path, file: &str) -> Translation {
    let text = std::fs::read_to_string(dir.join(file)).unwrap();
    let spec_lang = spec_lang_of(file);
    let builtins = lean4::version(spec_lang).unwrap().builtins;
    translate::translate(&Export::parse(&text).unwrap(), spec_lang, builtins).unwrap()
}

fn named(t: &Translation, n: &str) -> Ref {
    let name: Name = n.split('.').map(|p| NamePart::Str(p.into())).collect();
    t.refs[&name]
}

fn construction_of(t: &Translation, n: &str) -> (Construction, Goal) {
    let Ref::Lemma(h) = named(t, n) else {
        panic!("{n}")
    };
    let Object::Construction(c) = &t.objects[&h] else {
        panic!()
    };
    let Object::Goal(g) = &t.objects[&c.goal] else {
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

fn kernel_of(bytes: &[u8]) -> Kernel {
    match lean4::read(bytes).unwrap() {
        lean4::Form::Kernel(k) => k,
        _ => panic!(),
    }
}

/// The exports that Lean accepted, by vector name, as `tools/lean4/Check.lean` reports.
const REJECTED_BY_LEAN: [&str; 2] = [
    "a construction whose term doesn't have its goal's type",
    "a definition whose value doesn't have its type",
];

fn definition_vector_of(
    name: &str,
    d: Hash,
    objects: Vec<Object>,
    translations: Vec<&str>,
    pool: &BTreeMap<&str, Translation>,
) -> Json {
    let mut all: BTreeMap<Hash, Object> = BTreeMap::new();
    for t in &translations {
        all.extend(pool[t].objects.clone());
    }
    for o in &objects {
        all.insert(o.content_hash(), o.clone());
    }
    let export = lean4::export_definition(&d, &all, RELEASE).ok();
    let mut v = json!({
        "name": name,
        "definition": d.to_string(),
        "objects": objects.iter().map(encoded).collect::<Vec<_>>(),
        "translations": translations,
        "release": RELEASE,
        "export": export,
    });
    if export.is_some() {
        let axioms = lean4::definition_axioms(&d, &all).unwrap();
        v["axioms"] = json!(axioms.iter().map(|h| h.to_string()).collect::<Vec<_>>());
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
    for file in VERSION_2_EXPORTS {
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
    let hn = hole_name(&h.content_hash());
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
    out.push(goal_vector(
        "a spec that cites a construction not in its context",
        &sgoal(&format!(
            "{} = {}",
            citation_name(&g.content_hash()),
            citation_name(&g.content_hash())
        )),
    ));
    out.push(goal_vector(
        "a context with a construction the spec doesn't cite",
        &Goal {
            context: [g.content_hash()].into_iter().collect(),
            ..sgoal("True")
        },
    ));
    out.push(goal_vector(
        "a spec that refers to a hole",
        &sgoal(&format!("{} = 0", hole_name(&g.content_hash()))),
    ));
    out.push(goal_vector(
        "a spec_lang with no version",
        &Goal {
            spec_lang: "lean4@".into(),
            ..sgoal("True")
        },
    ));
    out.push(goal_vector(
        "a spec_lang that names a release",
        &Goal {
            spec_lang: "lean4@4.35.0".into(),
            ..sgoal("True")
        },
    ));
    out.push(goal_vector(
        "a spec_lang with a version this document doesn't define",
        &Goal {
            spec_lang: "lean4@2".into(),
            ..sgoal("True")
        },
    ));
    out.push(goal_vector(
        "a spec_lang with a leading zero",
        &Goal {
            spec_lang: "lean4@01".into(),
            ..sgoal("True")
        },
    ));
    out.push(goal_vector(
        "a release the version doesn't list",
        &Goal {
            spec: Source {
                release: "4.34.0".into(),
                text: "True".into(),
            }
            .encode(),
            ..sgoal("True")
        },
    ));
    out.push(goal_vector(
        "a spec that is plain text",
        &Goal {
            spec: b"True".to_vec(),
            ..sgoal("True")
        },
    ));
    out.push(goal_vector(
        "a source form with a key it doesn't have",
        &Goal {
            spec: {
                let mut v = Source {
                    release: RELEASE.into(),
                    text: "True".into(),
                }
                .to_value();
                entries(&mut v).push((b"zzzz".to_vec(), Value::Text(b"x".to_vec())));
                cbor::encode(&v)
            },
            ..sgoal("True")
        },
    ));
    out.push(goal_vector(
        "a source form without its release",
        &Goal {
            spec: {
                let mut v = Source {
                    release: RELEASE.into(),
                    text: "True".into(),
                }
                .to_value();
                entries(&mut v).retain(|(k, _)| k != b"release");
                cbor::encode(&v)
            },
            ..sgoal("True")
        },
    ));

    let direct = sconstruction(&g, "Nat.add_comm", vec![], vec![]);
    out.push(construction_vector(
        "a complete source construction",
        &g,
        &direct,
    ));
    let sketch_term = format!("by\n  intro a b\n  exact {hn} a b");
    let sketch = sconstruction(&g, &sketch_term, vec![h.clone()], vec![]);
    out.push(construction_vector(
        "a partial source construction",
        &g,
        &sketch,
    ));
    let for_h = sconstruction(&h, "Nat.add_comm", vec![], vec![]);
    let for_k = sconstruction(&k, "fun p q => Nat.add_comm p q", vec![], vec![]);
    let (an, bn) = (
        citation_name(&for_h.content_hash()),
        citation_name(&for_k.content_hash()),
    );
    let other_lang = Goal {
        spec_lang: "lean4@2".into(),
        ..sgoal(h_spec)
    };
    let kn = hole_name(&k.content_hash());
    for (name, c) in [
        (
            "a term that refers to a hole not in holes",
            sconstruction(&g, &format!("{kn} {hn}"), vec![h.clone()], vec![]),
        ),
        (
            "holes with a goal the term doesn't refer to",
            sconstruction(&g, &hn, vec![h.clone(), k.clone()], vec![]),
        ),
        (
            "a term that cites a construction not in deps",
            sconstruction(
                &g,
                &format!("{an} {bn}"),
                vec![],
                vec![for_h.content_hash()],
            ),
        ),
        (
            "deps with a construction the term doesn't cite",
            sconstruction(
                &g,
                &an,
                vec![],
                vec![for_h.content_hash(), for_k.content_hash()],
            ),
        ),
        (
            "a reference without its digest",
            sconstruction(&g, "sha256_ is not a name", vec![], vec![]),
        ),
        (
            "a reference with an uppercase digest",
            sconstruction(
                &g,
                &an.to_uppercase().replacen("SHA256_", "sha256_", 1),
                vec![],
                vec![],
            ),
        ),
        (
            "a hole in another language",
            sconstruction(
                &g,
                &hole_name(&other_lang.content_hash()),
                vec![other_lang.clone()],
                vec![],
            ),
        ),
        (
            "a hole that isn't well-formed",
            sconstruction(
                &g,
                &hole_name(&sgoal("True\n").content_hash()),
                vec![sgoal("True\n")],
                vec![],
            ),
        ),
        (
            "a term that ends with a line feed",
            sconstruction(&g, "Nat.add_comm\n", vec![], vec![]),
        ),
        ("an empty term", sconstruction(&g, "", vec![], vec![])),
        (
            "a construction for another goal",
            sconstruction(&h, "Nat.add_comm", vec![], vec![]),
        ),
    ] {
        out.push(construction_vector(name, &g, &c));
    }

    // Source composition.
    let src = |construction: Construction, objects: Vec<Object>, filling: Vec<(Hash, Hash)>| {
        Composition {
            construction,
            objects,
            translations: vec![],
            filling,
        }
    };
    let with_goal = |mut objects: Vec<Object>, goals: &[&Goal]| {
        objects.extend(goals.iter().map(|g| Object::Goal((*g).clone())));
        objects
    };
    let v = composition_vector(
        "a complete source construction",
        src(direct.clone(), with_goal(vec![], &[&g]), vec![]),
        &pool,
        None,
    );
    assert_eq!(
        v["module"],
        json!(decl(
            &citation_name(&direct.content_hash()),
            g_spec,
            "Nat.add_comm"
        ))
    );
    compositions.push(v);
    let fill_h = sconstruction(&h, "Nat.add_comm", vec![], vec![]);
    compositions.push(composition_vector(
        "a partial source construction, filled",
        src(
            sketch.clone(),
            with_goal(vec![Object::Construction(fill_h.clone())], &[&g]),
            vec![(h.content_hash(), fill_h.content_hash())],
        ),
        &pool,
        None,
    ));
    let citing_term = format!("fun a b => (({an} a b).trans ({bn} b a)).trans ({bn} a b)");
    let citing = sconstruction(
        &g,
        &citing_term,
        vec![],
        vec![for_h.content_hash(), for_k.content_hash()],
    );
    compositions.push(composition_vector(
        "a source construction citing two",
        src(
            citing,
            with_goal(
                vec![
                    Object::Construction(for_h.clone()),
                    Object::Construction(for_k.clone()),
                ],
                &[&g, &h, &k],
            ),
            vec![],
        ),
        &pool,
        None,
    ));
    let program_goal = sgoal("Nat \u{2192} Nat");
    let program = sconstruction(&program_goal, "fun n => n + 1", vec![], vec![]);
    let pn = citation_name(&program.content_hash());
    let value_goal = Goal {
        context: [program.content_hash()].into_iter().collect(),
        ..sgoal(&format!("{{ y : Nat // y = {pn} 41 }}"))
    };
    out.push(goal_vector(
        "a source goal that cites a construction",
        &value_goal,
    ));
    let value = sconstruction(&value_goal, "\u{27e8}42, rfl\u{27e9}", vec![], vec![]);
    compositions.push(composition_vector(
        "a value of a cited program",
        src(
            value.clone(),
            with_goal(
                vec![Object::Construction(program.clone())],
                &[&value_goal, &program_goal],
            ),
            vec![],
        ),
        &pool,
        None,
    ));
    compositions.push(composition_vector(
        "a value of a cited program that is missing",
        src(value, with_goal(vec![], &[&value_goal]), vec![]),
        &pool,
        None,
    ));
    compositions.push(composition_vector(
        "a partial source construction, with no filling",
        src(sketch.clone(), with_goal(vec![], &[&g]), vec![]),
        &pool,
        None,
    ));
    let for_g = sconstruction(&g, "Nat.add_comm", vec![], vec![]);
    compositions.push(composition_vector(
        "a partial source construction, filled by a construction for another goal",
        src(
            sketch.clone(),
            with_goal(vec![Object::Construction(for_g.clone())], &[&g]),
            vec![(h.content_hash(), for_g.content_hash())],
        ),
        &pool,
        None,
    ));
    let circular = sconstruction(&h, &hn, vec![h.clone()], vec![]);
    compositions.push(composition_vector(
        "a partial source construction, filled by one that needs itself",
        src(
            sketch.clone(),
            with_goal(vec![Object::Construction(circular.clone())], &[&g]),
            vec![(h.content_hash(), circular.content_hash())],
        ),
        &pool,
        None,
    ));
    let other_release = Goal {
        spec: Source {
            release: "4.36.0".into(),
            text: h_spec.into(),
        }
        .encode(),
        ..h.clone()
    };
    let fill_other = Construction {
        goal: h.content_hash(),
        term: Source {
            release: "4.36.0".into(),
            text: "Nat.add_comm".into(),
        }
        .encode(),
        ..fill_h.clone()
    };
    let _ = other_release;
    compositions.push(composition_vector(
        "a partial source construction, filled by one for another release",
        src(
            sketch.clone(),
            with_goal(vec![Object::Construction(fill_other.clone())], &[&g]),
            vec![(h.content_hash(), fill_other.content_hash())],
        ),
        &pool,
        None,
    ));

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
    let k_goal = |spec: Vec<u8>| Goal {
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
            k.encode()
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
            k.encode()
        }),
    ));
    out.push(goal_vector(
        "a kernel goal with a node that refers to a later one",
        &k_goal({
            let mut k = t_spec.clone();
            let n = k.table.exprs.len();
            k.table.exprs[0] = Expr::App(n - 1, n - 1);
            k.encode()
        }),
    ));
    out.push(goal_vector(
        "a kernel goal with a universe parameter it doesn't have",
        &k_goal(expr(&T::Sort(L::Param(0)), 0).encode()),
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
        &k_goal(with_value(&t_spec, |v| {
            entries(v).push((b"zzzz".to_vec(), Value::Uint(0)))
        })),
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
    out.push(goal_vector(
        "a kernel goal whose context misses a reference",
        &Goal {
            context: BTreeSet::new(),
            ..t_g.clone()
        },
    ));
    let hole_goal = kgoal(&expr(&eq_nat(nat("4"), nat("4")), 0));
    out.push(goal_vector(
        "a kernel goal that refers to a hole",
        &kgoal(&expr(
            &T::Const(Ref::Hole(hole_goal.content_hash()), vec![]),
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
        "a kernel construction whose deps miss a reference",
        &t_g,
        &Construction {
            deps: BTreeSet::new(),
            ..t_c.clone()
        },
    ));
    out.push(construction_vector(
        "a kernel construction with other universe parameters",
        &t_g,
        &Construction {
            term: {
                let mut k = kernel_of(&t_c.term);
                k.table.uparams += 1;
                k.encode()
            },
            ..t_c.clone()
        },
    ));
    out.push(construction_vector(
        "a source construction for a kernel goal",
        &t_g,
        &Construction {
            term: source("Nat.add_comm"),
            deps: BTreeSet::new(),
            ..t_c.clone()
        },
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
        "a definition whose context misses a reference",
        &Definition {
            context: BTreeSet::new(),
            ..definition_of(builtins, "Nat.add")
        },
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
    let ktr = |construction: Construction, objects: Vec<Object>, filling: Vec<(Hash, Hash)>| {
        Composition {
            construction,
            objects,
            translations: vec!["lean4/builtins.ndjson"],
            filling,
        }
    };
    let accepted = |name: &str| Some(!REJECTED_BY_LEAN.contains(&name));
    let mut kernel = |name: &str, comp: Composition| {
        let v = composition_vector(name, comp, &pool, accepted(name));
        compositions.push(v);
    };
    let two_plus_two = expr(
        &eq_nat(app(c("Nat.add"), vec![nat("2"), nat("2")]), nat("4")),
        0,
    );
    let sum_goal = kgoal(&two_plus_two);
    let sum = kconstruction(&sum_goal, &expr(&refl_nat(nat("4")), 0), vec![]);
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
    let string_c = kconstruction(
        &string_goal,
        &expr(
            &app(cl("Eq.refl", vec![one()]), vec![c("String"), T::Str("ab")]),
            0,
        ),
        vec![],
    );
    kernel(
        "a natural number literal",
        ktr(sum.clone(), vec![Object::Goal(sum_goal.clone())], vec![]),
    );
    kernel(
        "a string literal",
        ktr(string_c, vec![Object::Goal(string_goal.clone())], vec![]),
    );
    let hole_term = expr(&T::Const(Ref::Hole(sum_goal.content_hash()), vec![]), 0);
    let sketch_k = kconstruction(&sum_goal, &hole_term, vec![sum_goal.clone()]);
    kernel(
        "a partial kernel construction, filled",
        ktr(
            sketch_k.clone(),
            vec![
                Object::Goal(sum_goal.clone()),
                Object::Construction(sum.clone()),
            ],
            vec![(sum_goal.content_hash(), sum.content_hash())],
        ),
    );
    kernel(
        "a partial kernel construction, with its hole open",
        ktr(
            sketch_k.clone(),
            vec![Object::Goal(sum_goal.clone())],
            vec![],
        ),
    );
    let by_lemma = kconstruction(
        &sum_goal,
        &expr(&T::Const(Ref::Lemma(sum.content_hash()), vec![]), 0),
        vec![],
    );
    kernel(
        "a construction that cites a lemma",
        ktr(
            by_lemma.clone(),
            vec![
                Object::Goal(sum_goal.clone()),
                Object::Construction(sum.clone()),
            ],
            vec![],
        ),
    );
    let by_value = kconstruction(
        &sum_goal,
        &expr(&T::Const(Ref::Value(sum.content_hash()), vec![]), 0),
        vec![],
    );
    kernel(
        "a construction that cites a construction by value",
        ktr(
            by_value,
            vec![
                Object::Goal(sum_goal.clone()),
                Object::Construction(sum.clone()),
            ],
            vec![],
        ),
    );
    let double = Kernel {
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
    let doubled = kconstruction(&double_goal, &expr(&refl_nat(nat("4")), 0), vec![]);
    kernel(
        "a goal over a definition",
        ktr(
            doubled.clone(),
            vec![
                Object::Goal(double_goal.clone()),
                Object::Definition(double_d.clone()),
            ],
            vec![],
        ),
    );
    let cheat = Kernel {
        table: expr(&eq_nat(nat("2"), nat("3")), 0).table,
        item: Item::Axiom { ty: 0 },
    };
    let cheat = {
        let ty = cheat.table.exprs.len() - 1;
        Kernel {
            item: Item::Axiom { ty },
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
            table: {
                let mut b = TableBuilder::default();
                term(&mut b, &T::Forall(Box::new(c("Nat")), Box::new(c("Nat"))));
                term(&mut b, &c("Nat"));
                b.finish(0)
            },
            item: Item::Axiom { ty: 0 },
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
    let by_axiom = kconstruction(
        &false_goal,
        &expr(&T::Const(Ref::Def(cheat_d.content_hash()), vec![]), 0),
        vec![],
    );
    kernel(
        "a construction that rests on an axiom of its own",
        ktr(
            by_axiom,
            vec![
                Object::Goal(false_goal.clone()),
                Object::Definition(cheat_d),
            ],
            vec![],
        ),
    );
    let wrong = kconstruction(
        &kgoal(&expr(
            &eq_nat(app(c("Nat.add"), vec![nat("2"), nat("2")]), nat("5")),
            0,
        )),
        &expr(&refl_nat(nat("5")), 0),
        vec![],
    );
    let wrong_goal = kgoal(&expr(
        &eq_nat(app(c("Nat.add"), vec![nat("2"), nat("2")]), nat("5")),
        0,
    ));
    kernel(
        "a construction whose term doesn't have its goal's type",
        ktr(wrong, vec![Object::Goal(wrong_goal)], vec![]),
    );
    for (name, comp) in [
        (
            "a goal over a definition that is missing",
            ktr(doubled, vec![Object::Goal(double_goal)], vec![]),
        ),
        (
            "a partial kernel construction, filled by a construction for another goal",
            ktr(
                sketch_k.clone(),
                vec![
                    Object::Goal(sum_goal.clone()),
                    Object::Goal(string_goal.clone()),
                    Object::Construction(kconstruction(
                        &string_goal,
                        &expr(
                            &app(cl("Eq.refl", vec![one()]), vec![c("String"), T::Str("ab")]),
                            0,
                        ),
                        vec![],
                    )),
                ],
                vec![(
                    sum_goal.content_hash(),
                    kconstruction(
                        &string_goal,
                        &expr(
                            &app(cl("Eq.refl", vec![one()]), vec![c("String"), T::Str("ab")]),
                            0,
                        ),
                        vec![],
                    )
                    .content_hash(),
                )],
            ),
        ),
        (
            "a partial kernel construction, filled by itself",
            ktr(
                sketch_k.clone(),
                vec![Object::Goal(sum_goal.clone())],
                vec![(sum_goal.content_hash(), sketch_k.content_hash())],
            ),
        ),
        (
            "a lemma that is missing",
            ktr(
                by_lemma.clone(),
                vec![Object::Goal(sum_goal.clone())],
                vec![],
            ),
        ),
        (
            "a def reference to a construction",
            ktr(
                kconstruction(
                    &sum_goal,
                    &expr(&T::Const(Ref::Def(sum.content_hash()), vec![]), 0),
                    vec![],
                ),
                vec![
                    Object::Goal(sum_goal.clone()),
                    Object::Construction(sum.clone()),
                ],
                vec![],
            ),
        ),
    ] {
        compositions.push(composition_vector(name, comp, &pool, None));
    }

    // Kernel composition of translated theorems.
    for n in ["p1", "p3", "p4", "p6", "p7", "p8", "p9", "t"] {
        let (c, _) = construction_of(tests, n);
        let comp = Composition {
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

    // Version 2: a theorem whose export only 4.37.0-rc1's kernel accepts (EtaPartial.lean). 4.35.0's
    // kernel rejects the same export, which is why 4.37.0-rc1 is a version of its own.
    let (c, g) = construction_of(&pool["lean4/eta-partial.ndjson"], "eta_partial");
    assert_eq!(g.spec_lang, LEAN_2);
    compositions.push(composition_vector(
        "eta for a partly applied structure constructor, under version 2",
        Composition {
            construction: c,
            objects: vec![],
            translations: vec!["lean4/eta-partial.ndjson"],
            filling: vec![],
        },
        &pool,
        Some(true),
    ));

    // Translations.
    let translations: Vec<Json> = pool
        .iter()
        .map(|(file, t)| {
            json!({
                "export": file,
                "spec_lang": spec_lang_of(file),
                "objects": t.objects.keys().map(|h| h.to_string()).collect::<Vec<_>>(),
                "refs": t.refs.iter().map(|(n, r)| (dotted(n), ref_json(r))).collect::<serde_json::Map<_, _>>(),
                "untranslated": t.untranslated.iter().map(dotted).collect::<Vec<_>>(),
            })
        })
        .collect();
    for b in VERSION_1.iter() {
        assert_eq!(named(builtins, b.name), b.reference, "{}", b.name);
    }
    for b in VERSION_2.iter() {
        let made = named(&pool["lean4/builtins-2.ndjson"], b.name);
        assert_eq!(made, b.reference, "{}", b.name);
    }

    json!({
        "description": "The Lean 4 language definition (spec/languages/lean4.md). In `vectors`, each vector has a `goal`, a `construction` or a `definition`, each the hex of an object that is valid under spec/core.md. A vector is `valid` if its goal, its construction as a construction for its goal, or its definition is well-formed; an implementation MUST reject every other. For a valid goal, `hole_name` is the name by which a source-form term refers to it as a hole; for a valid construction, `citation_name` is the name by which a source-form term cites it. In `compositions`, composition is given `construction`, the objects in `objects` and those that translating each export in `translations` makes, and `filling`, which maps each hole's content hash to the content hash of the construction that fills it. Source composition with open holes (Section 6.1) MUST form exactly `module`, and kernel composition with open holes (Section 6.2), for the release `release`, exactly `export`, or fail if it is null; `open` lists the content hashes of the goals of the holes that `filling` leaves open. Composition without open holes MUST form the same if `open` is empty, and fail otherwise. `axioms` are the axioms involved beyond the built-in table's, other than those of the open holes, and `accepted` is whether Lean's kernel accepts the export, as tools/lean4/Check.lean reports. In `definitions`, kernel composition of the definition whose content hash is `definition`, given the objects in `objects` and those that translating each export in `translations` makes, MUST form exactly `export` for the release `release`, or fail if it is null; `axioms` and `accepted` are as in `compositions`, with the definition itself among the axioms if it is one. In `translations`, translating the export in the file `export` (relative to this directory) MUST make exactly the objects whose content hashes are `objects`, with the reference `refs` for each constant, and no translation for those in `untranslated`.",
        "vectors": out,
        "compositions": compositions,
        "definitions": definitions,
        "translations": translations,
    })
}
