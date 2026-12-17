use super::{arr, cite, hex, m, t, Json};
use cronch_protocol::cbor::Value;
use cronch_protocol::rocq::{self, name, File, Reference, Source};
use cronch_protocol::{dafny, Construction, Definition, Goal, Hash, Object};
use serde_json::json;
use std::collections::BTreeMap;

/// A `rocq/source` form: `text`, the library files it imports, and its references.
fn source(imports: &[&Definition], text: &str, links: &[Reference]) -> Value {
    Source {
        imports: imports.iter().map(|d| d.content_hash()).collect(),
        text: text.into(),
        links: links.to_vec(),
    }
    .to_value()
}

/// A `rocq/source` form with `links` as given, in the order given.
fn source_with(text: &str, links: &[Reference]) -> Value {
    m(vec![
        ("type", t(rocq::SOURCE)),
        ("imports", arr(vec![])),
        ("text", t(text)),
        (
            "links",
            arr(links.iter().map(Reference::to_value).collect()),
        ),
    ])
}

/// A goal whose spec imports nothing and cites nothing.
fn goal(spec: &str) -> Goal {
    goal_of(source(&[], spec, &[]))
}

fn goal_of(spec: Value) -> Goal {
    Goal {
        language: rocq::language_hash(),
        spec,
    }
}

fn file(path: &str, text: &str, requires: &[&Definition]) -> Definition {
    let mut requires: Vec<Hash> = requires.iter().map(|d| d.content_hash()).collect();
    requires.sort();
    def_of(
        File {
            path: path.into(),
            text: text.into(),
            requires,
        }
        .to_value(),
    )
}

fn def_of(body: Value) -> Definition {
    Definition {
        language: rocq::language_hash(),
        body,
    }
}

/// A construction whose term imports nothing and cites nothing.
fn construction(term: &str) -> Construction {
    Construction {
        term: source(&[], term, &[]),
    }
}

fn encoded(object: Object) -> String {
    hex(&object.encode())
}

fn files_json(files: &[(String, String)]) -> Json {
    json!(files
        .iter()
        .map(|(path, contents)| json!({"path": path, "contents": contents}))
        .collect::<Vec<_>>())
}

/// What a construction vector needs to compose, and whether Rocq accepts what it forms: its goal,
/// assuming the cited goals that the filling leaves open.
struct Composition {
    objects: Vec<Object>,
    filling: Vec<(Hash, Hash)>,
    accepted: Option<bool>,
}

fn none() -> Composition {
    Composition {
        objects: vec![],
        filling: vec![],
        accepted: None,
    }
}

fn goal_vector(name: &str, goal: &Goal) -> Json {
    let valid = rocq::check_goal(goal).is_ok();
    json!({
        "name": name,
        "goal": encoded(Object::Goal(goal.clone())),
        "valid": valid,
    })
}

fn definition_vector(name: &str, d: &Definition) -> Json {
    let valid = rocq::check_definition(d).is_ok();
    json!({
        "name": name,
        "definition": encoded(Object::Definition(d.clone())),
        "valid": valid,
    })
}

/// A vector of a valid definition, with the definitions it requires, its own files, or null where
/// composition fails, and whether Rocq accepts it.
fn definition_files_vector(
    name: &str,
    d: &Definition,
    required: &[&Definition],
    accepted: Option<bool>,
) -> Json {
    let mut v = definition_vector(name, d);
    assert_eq!(v["valid"], json!(true), "{name}");
    let objects: Vec<Object> = required
        .iter()
        .map(|d| Object::Definition((*d).clone()))
        .collect();
    let by_hash: BTreeMap<Hash, Object> = objects
        .iter()
        .map(|o| (o.content_hash(), o.clone()))
        .collect();
    let formed = rocq::definition_files(d, &by_hash).ok();
    assert_eq!(formed.is_some(), accepted.is_some(), "{name}");
    v["objects"] = json!(objects.into_iter().map(encoded).collect::<Vec<_>>());
    v["files"] = formed.as_deref().map_or(Json::Null, files_json);
    if let Some(a) = accepted {
        v["accepted"] = json!(a);
    }
    v
}

fn construction_vector(
    name: &str,
    goal: &Goal,
    c: &Construction,
    composition: Composition,
) -> (Json, Option<Vec<(String, String)>>) {
    let valid = rocq::check_construction(c).is_ok();
    let mut v = json!({
        "name": name,
        "goal": encoded(Object::Goal(goal.clone())),
        "construction": encoded(Object::Construction(c.clone())),
        "valid": valid,
    });
    if !valid {
        assert!(composition.accepted.is_none() && composition.objects.is_empty());
        return (v, None);
    }
    let objects: BTreeMap<Hash, Object> = composition
        .objects
        .iter()
        .map(|o| (o.content_hash(), o.clone()))
        .collect();
    let filling: BTreeMap<Hash, Hash> = composition.filling.iter().copied().collect();
    let composed = rocq::files_with_open_goals(c, goal, &objects, &filling).ok();
    assert_eq!(composed.is_some(), composition.accepted.is_some(), "{name}");
    v["objects"] = json!(composition
        .objects
        .into_iter()
        .map(encoded)
        .collect::<Vec<_>>());
    v["filling"] = json!(filling
        .iter()
        .map(|(g, c)| (g.to_string(), json!(c.to_string())))
        .collect::<serde_json::Map<_, _>>());
    v["files"] = composed
        .as_ref()
        .map_or(Json::Null, |m| files_json(&m.formed));
    if let Some(m) = &composed {
        v["open"] = json!(m.open.iter().map(|h| h.to_string()).collect::<Vec<_>>());
        v["accepted"] = json!(composition.accepted);
    }
    (v, composed.map(|m| m.formed))
}

fn cv(name: &str, goal: &Goal, c: &Construction, composition: Composition) -> Json {
    construction_vector(name, goal, c, composition).0
}

fn with(objects: Vec<Object>, accepted: bool) -> Composition {
    Composition {
        objects,
        filling: vec![],
        accepted: Some(accepted),
    }
}

pub fn vectors() -> Json {
    let language = rocq::language();
    assert_eq!(
        Object::Language(language.clone()).content_hash(),
        rocq::language_hash()
    );
    let mut out = vec![];

    // The example of the spec: a proof that cites a goal, open and filled.
    let plus_spec = "forall n : nat, n + 0 = n";
    let plus_goal = goal(plus_spec);
    let step_spec = "forall k : nat, k + 0 = k -> S k + 0 = S k";
    let step_goal = goal(step_spec);
    let (g, h) = (plus_goal.content_hash(), step_goal.content_hash());
    let hn = cite(&h);
    let induction_term = format!("fun n => nat_ind (fun k => k + 0 = k) eq_refl {hn} n");
    let induction = Construction {
        term: source(&[], &induction_term, &[Reference::Goal(h)]),
    };
    let step = construction("fun k h => f_equal S h");
    let (open_vector, open_files) = construction_vector(
        "a construction that cites a goal, open: the files of acceptance",
        &plus_goal,
        &induction,
        with(vec![Object::Goal(step_goal.clone())], true),
    );
    let (gn, hg, cn) = (
        rocq::type_name(&g),
        rocq::type_name(&h),
        name(&induction.content_hash()),
    );
    let expected = vec![
        (format!("{gn}.v"), format!("Definition {gn} :=\n{plus_spec}.\n")),
        (format!("{hg}.v"), format!("Definition {hg} :=\n{step_spec}.\n")),
        (
            format!("{hn}.v"),
            format!("Require Import {hg}.\nAxiom {hn} : {hg}.\n"),
        ),
        (
            format!("{cn}.v"),
            format!("Require Import {gn}.\nRequire Import {hn}.\nDefinition {cn} : {gn} :=\n{induction_term}.\n"),
        ),
    ];
    let mut sorted_expected = expected.clone();
    sorted_expected.sort_by(|a, b| a.0.cmp(&b.0));
    let mut sorted_open = open_files.clone().unwrap();
    sorted_open.sort_by(|a, b| a.0.cmp(&b.0));
    assert_eq!(sorted_open, sorted_expected);
    assert_eq!(open_files.unwrap().last(), expected.last());
    out.push(open_vector);
    out.push(cv(
        "a construction that cites a goal, filled",
        &plus_goal,
        &induction,
        Composition {
            objects: vec![
                Object::Goal(step_goal.clone()),
                Object::Construction(step.clone()),
            ],
            filling: vec![(h, step.content_hash())],
            accepted: Some(true),
        },
    ));
    let tactics = construction(
        "ltac:(intro n; induction n as [|k h]; [reflexivity | simpl; rewrite h; reflexivity])",
    );
    out.push(cv(
        "a proof by tactics",
        &plus_goal,
        &tactics,
        with(vec![], true),
    ));
    let pow_goal = goal("Nat.pow 2 10 = 1024");
    out.push(cv(
        "a proof by `native_compute`, which rocqchk checks by reduction",
        &pow_goal,
        &construction("ltac:(native_compute; reflexivity)"),
        with(vec![], true),
    ));
    out.push(cv(
        "a term of the wrong type",
        &plus_goal,
        &construction("fun n => eq_refl"),
        with(vec![], false),
    ));

    // A program, and the goal of its value at an input, which cites it by value.
    let fn_goal = goal("nat -> nat");
    let inc = construction("fun n => n + 1");
    let inc_name = name(&inc.content_hash());
    let inc_value = Reference::Value(inc.content_hash(), fn_goal.content_hash());
    let value_goal = goal_of(source(
        &[],
        &format!("{{ y : nat | y = {inc_name} 41 }}"),
        &[inc_value],
    ));
    let inc_objects = || {
        vec![
            Object::Construction(inc.clone()),
            Object::Goal(fn_goal.clone()),
        ]
    };
    out.push(cv("a program", &fn_goal, &inc, with(vec![], true)));
    out.push(cv(
        "the value of a program",
        &value_goal,
        &construction("exist _ 42 eq_refl"),
        with(inc_objects(), true),
    ));
    out.push(cv(
        "a wrong value of a program",
        &value_goal,
        &construction("exist _ 41 eq_refl"),
        with(inc_objects(), false),
    ));
    let tactics_name = name(&tactics.content_hash());
    let twice_goal = goal("forall m : nat, (m + 0) + 0 = m");
    out.push(cv(
        "a lemma that cites a construction by value",
        &twice_goal,
        &Construction {
            term: source(
                &[],
                &format!("fun m => eq_trans ({tactics_name} (m + 0)) ({tactics_name} m)"),
                &[Reference::Value(tactics.content_hash(), g)],
            ),
        },
        with(
            vec![
                Object::Construction(tactics.clone()),
                Object::Goal(plus_goal.clone()),
            ],
            true,
        ),
    ));

    // Library files.
    let double = file(
        "mylib.Double",
        "Definition double (n : nat) : nat := n + n.\n",
        &[],
    );
    let quad_text =
        "From mylib Require Import Double.\nDefinition quad (n : nat) : nat := double (double n).\n";
    let quad = file("mylib.Quad", quad_text, &[&double]);
    let classical = file(
        "mylib.Classical",
        "Axiom classic : forall P : Prop, P \\/ ~ P.\n",
        &[],
    );
    let evil = file(
        "mylib.Evil",
        "Notation \"x = y\" := (@eq nat x x) : type_scope.\n",
        &[],
    );
    let other_double = file(
        "mylib.Double",
        "Definition double (n : nat) : nat := 2 * n.\n",
        &[],
    );
    out.push(definition_files_vector(
        "a library file",
        &double,
        &[],
        Some(true),
    ));
    out.push(definition_files_vector(
        "a library file that requires another",
        &quad,
        &[&double],
        Some(true),
    ));
    out.push(definition_files_vector(
        "a library file whose required file is missing",
        &quad,
        &[],
        None,
    ));
    out.push(definition_files_vector(
        "a library file that declares an axiom",
        &classical,
        &[],
        Some(false),
    ));
    out.push(definition_files_vector(
        "a library file that imports a file it doesn't require",
        &file("mylib.Quad", quad_text, &[]),
        &[],
        Some(false),
    ));

    let double_goal = goal_of(source(&[&double], "forall n : nat, double n = n + n", &[]));
    out.push(cv(
        "a goal that imports a library file",
        &double_goal,
        &construction("fun n => eq_refl"),
        with(vec![Object::Definition(double.clone())], true),
    ));
    let quad_goal = goal_of(source(&[&quad], "quad 1 = 4", &[]));
    out.push(cv(
        "a goal that imports a library file that requires another",
        &quad_goal,
        &construction("eq_refl"),
        with(
            vec![
                Object::Definition(double.clone()),
                Object::Definition(quad.clone()),
            ],
            true,
        ),
    ));
    let excluded_goal = goal("forall P : Prop, P \\/ ~ P");
    out.push(cv(
        "a term that imports a file that declares an axiom",
        &excluded_goal,
        &Construction {
            term: source(&[&classical], "classic", &[]),
        },
        with(vec![Object::Definition(classical.clone())], false),
    ));
    let premise_goal = goal("(forall P : Prop, P \\/ ~ P) -> forall P : Prop, ~ ~ P -> P");
    out.push(cv(
        "a premise as a hypothesis",
        &premise_goal,
        &construction(
            "fun em P nnp => match em P with or_introl p => p | or_intror np => False_ind P (nnp np) end",
        ),
        with(vec![], true),
    ));
    let false_goal = goal("2 + 2 = 5");
    out.push(cv(
        "a term whose import redefines `=` cannot change its goal",
        &false_goal,
        &Construction {
            term: source(&[&evil], "eq_refl", &[]),
        },
        with(vec![Object::Definition(evil.clone())], false),
    ));
    out.push(cv(
        "two library files with the same path",
        &double_goal,
        &Construction {
            term: source(&[&other_double], "fun n => eq_refl", &[]),
        },
        Composition {
            objects: vec![
                Object::Definition(double.clone()),
                Object::Definition(other_double.clone()),
            ],
            filling: vec![],
            accepted: None,
        },
    ));
    out.push(cv(
        "a construction cited by value that is missing",
        &value_goal,
        &construction("exist _ 42 eq_refl"),
        none(),
    ));
    out.push(cv(
        "a cited goal that is missing",
        &plus_goal,
        &induction,
        none(),
    ));
    let foreign_goal = Goal {
        language: dafny::language_hash(),
        spec: step_goal.spec.clone(),
    };
    let foreign_hn = cite(&foreign_goal.content_hash());
    out.push(cv(
        "a cited goal in another language",
        &plus_goal,
        &Construction {
            term: source(
                &[],
                &format!("fun n => nat_ind (fun k => k + 0 = k) eq_refl {foreign_hn} n"),
                &[Reference::Goal(foreign_goal.content_hash())],
            ),
        },
        Composition {
            objects: vec![Object::Goal(foreign_goal.clone())],
            filling: vec![],
            accepted: None,
        },
    ));

    // Constructions that aren't well-formed.
    let raw = |text: &str, links: &[Reference]| Construction {
        term: source_with(text, links),
    };
    for (name, g, c) in [
        (
            "a term with a full stop",
            &plus_goal,
            construction("ltac:(admit). Axiom cheat : False. Definition x : True := I"),
        ),
        (
            "a term that ends with `.`",
            &plus_goal,
            construction("fun n => eq_refl."),
        ),
        (
            "a term whose links lack a goal it cites",
            &plus_goal,
            raw(&induction_term, &[]),
        ),
        (
            "links with a goal the term doesn't cite",
            &plus_goal,
            raw("fun n => eq_refl", &[Reference::Goal(h)]),
        ),
        (
            "a term that names a goal's type, `goal_` and the goal's name",
            &plus_goal,
            raw(
                &format!(
                    "fun n => (nat_ind (fun k => k + 0 = k) eq_refl {hn} n : {})",
                    rocq::type_name(&g)
                ),
                &[Reference::Goal(h), Reference::Goal(g)],
            ),
        ),
        (
            "a term whose links lack a construction it names",
            &fn_goal,
            raw(&format!("fun n => {inc_name} n"), &[]),
        ),
        (
            "a `def` reference, which rocq has no use for",
            &fn_goal,
            raw(
                &format!("fun n => {inc_name} n"),
                &[Reference::Def(inc.content_hash())],
            ),
        ),
    ] {
        out.push(cv(name, g, &c, none()));
    }

    // Goals.
    let repeated = m(vec![
        ("type", t(rocq::SOURCE)),
        (
            "imports",
            arr(vec![
                double.content_hash().to_link(),
                double.content_hash().to_link(),
            ]),
        ),
        ("text", t("True")),
        ("links", arr(vec![])),
    ]);
    for (name, g) in [
        ("a proposition", plus_goal.clone()),
        ("a type of data", fn_goal.clone()),
        ("a goal for the value of a program", value_goal.clone()),
        ("a goal that imports a library file", double_goal.clone()),
        (
            "a qualified name, which has no full stop",
            goal("Nat.add 1 1 = 2"),
        ),
        ("a spec with a full stop", goal("True. Axiom cheat : False")),
        (
            "a spec with a full stop before a line feed",
            goal("True.\nAxiom cheat : False"),
        ),
        ("a spec that ends with `.`", goal("True.")),
        ("a spec that ends with a line feed", goal("True\n")),
        ("a spec that begins with a space", goal(" True")),
        ("a spec with CR LF", goal("forall n : nat,\r\n n = n")),
        ("an empty spec", goal("")),
        (
            "a spec that cites a goal",
            goal_of(source(&[], &format!("{hn} = {hn}"), &[Reference::Goal(h)])),
        ),
        (
            "a spec whose links lack a construction it names",
            goal_of(source_with(
                &format!("{{ y : nat | y = {inc_name} 41 }}"),
                &[],
            )),
        ),
        ("a source form that repeats an import", goal_of(repeated)),
        ("a spec in the form of a file", goal_of(double.body.clone())),
        (
            "a goal in another language",
            Goal {
                language: dafny::language_hash(),
                spec: plus_goal.spec.clone(),
            },
        ),
    ] {
        out.push(goal_vector(name, &g));
    }

    // Definitions that aren't well-formed.
    let descending = {
        let mut requires = [double.content_hash(), classical.content_hash()];
        requires.sort();
        requires.reverse();
        def_of(m(vec![
            ("type", t(rocq::FILE)),
            ("path", t("mylib.Both")),
            ("text", t("Definition both := 0.\n")),
            (
                "requires",
                arr(requires.iter().map(Hash::to_link).collect()),
            ),
        ]))
    };
    for (name, d) in [
        (
            "a path of one identifier",
            file(
                "Double",
                "Definition double (n : nat) : nat := n + n.\n",
                &[],
            ),
        ),
        (
            "a path in Corelib",
            file(
                "Corelib.Init.Double",
                "Definition double (n : nat) : nat := n + n.\n",
                &[],
            ),
        ),
        (
            "a path with a hyphen",
            file(
                "my-lib.Double",
                "Definition double (n : nat) : nat := n + n.\n",
                &[],
            ),
        ),
        (
            "a path whose identifier begins with a digit",
            file(
                "mylib.2Double",
                "Definition double (n : nat) : nat := n + n.\n",
                &[],
            ),
        ),
        (
            "a file whose text holds `bafyrei`",
            file("mylib.Cite", "Definition bafyrei := 0.\n", &[]),
        ),
        ("an empty file", file("mylib.Empty", "", &[])),
        ("requires in descending order", descending),
        (
            "a body in the source form",
            def_of(source(&[&double], "True", &[])),
        ),
        (
            "a definition in another language",
            Definition {
                language: dafny::language_hash(),
                body: double.body.clone(),
            },
        ),
    ] {
        out.push(definition_vector(name, &d));
    }

    json!({
        "description": "The Rocq language family (spec/languages/rocq.md). `language` is the encoding of the language of the vectors (Section 2), and `language_hash` its content hash; `family` and `family_hash` are those of the `rocq` family. A vector with `definition` is checked as a definition, and for one with `files`, `objects` holds the definitions it requires and `files` are its own files (Section 4), or null where composition fails; one with `construction` as a construction checked against `goal`; and otherwise `goal` is checked as a goal. For a valid construction, `objects` holds the objects that composition needs, other than the construction and `goal`, `filling` maps the content hash of each cited goal it fills to the content hash of the construction that fills it, and `files` are the files that composition forms (Section 4), in order, or null where composition fails; `open` lists the content hashes of the cited goals that `filling` leaves open. Composition with a closed filling MUST form the same files if `open` is empty, and fail otherwise. `accepted` is the verdict of the check of Section 5 on the last file, with the axioms of the open cited goals allowed, by Rocq 9.3.0 (tools/rocq/check_vectors.py).",
        "language": encoded(Object::Language(language)),
        "language_hash": rocq::language_hash().to_string(),
        "family": encoded(Object::LanguageFamily(cronch_protocol::language::rocq())),
        "family_hash": Object::LanguageFamily(cronch_protocol::language::rocq()).content_hash().to_string(),
        "vectors": out,
    })
}
