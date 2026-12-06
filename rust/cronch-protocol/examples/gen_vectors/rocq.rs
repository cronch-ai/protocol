use super::{hex, Json};
use cronch_protocol::rocq::{self, citation_name, goal_name, hole_name, File, Source};
use cronch_protocol::{Construction, Definition, Goal, Hash, Holes, Object};
use serde_json::json;
use std::collections::BTreeMap;

pub const ROCQ: &str = "rocq@9.3.0";

fn goal(spec: &str, context: &[Hash]) -> Goal {
    goal_in(ROCQ, spec.as_bytes(), context)
}

fn goal_in(spec_lang: &str, spec: &[u8], context: &[Hash]) -> Goal {
    Goal {
        spec_lang: spec_lang.into(),
        spec: spec.to_vec(),
        context: context.iter().copied().collect(),
    }
}

fn source(imports: &[&Definition], text: &str) -> Vec<u8> {
    Source {
        imports: imports.iter().map(|d| d.content_hash()).collect(),
        text: text.into(),
    }
    .encode()
}

fn file(path: &str, text: &str, context: &[&Definition]) -> Definition {
    let body = File {
        path: path.into(),
        text: text.into(),
    }
    .encode();
    def_in(ROCQ, &body, context)
}

fn def_in(spec_lang: &str, body: &[u8], context: &[&Definition]) -> Definition {
    Definition {
        spec_lang: spec_lang.into(),
        body: body.to_vec(),
        context: context.iter().map(|d| d.content_hash()).collect(),
    }
}

fn construction(goal: &Goal, term: &[u8], holes: Vec<Goal>, deps: Vec<Hash>) -> Construction {
    Construction {
        goal: goal.content_hash(),
        term: term.to_vec(),
        holes: holes.into_iter().collect::<Holes>(),
        deps: deps.into_iter().collect(),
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
/// or relative to its holes if the filling leaves any open.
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
    let mut v = json!({
        "name": name,
        "goal": encoded(Object::Goal(goal.clone())),
        "valid": valid,
    });
    if valid {
        v["goal_name"] = json!(goal_name(&goal.content_hash()));
        v["hole_name"] = json!(hole_name(&goal.content_hash()));
    }
    v
}

fn definition_vector(name: &str, d: &Definition) -> Json {
    let valid = rocq::check_definition(d).is_ok();
    json!({
        "name": name,
        "definition": encoded(Object::Definition(d.clone())),
        "valid": valid,
    })
}

/// A vector of a valid definition, with the definitions it cites, its own files, or null where
/// composition fails, and whether Rocq accepts it.
fn definition_files_vector(
    name: &str,
    d: &Definition,
    cited: &[&Definition],
    accepted: Option<bool>,
) -> Json {
    let mut v = definition_vector(name, d);
    assert_eq!(v["valid"], json!(true), "{name}");
    let objects: Vec<Object> = cited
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
    let valid = rocq::check_construction(c, goal).is_ok();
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
    v["citation_name"] = json!(citation_name(&c.content_hash()));
    let mut objects: BTreeMap<Hash, Object> = composition
        .objects
        .iter()
        .map(|o| (o.content_hash(), o.clone()))
        .collect();
    objects.insert(goal.content_hash(), Object::Goal(goal.clone()));
    let filling: BTreeMap<Hash, Hash> = composition.filling.iter().copied().collect();
    let composed = rocq::files_with_open_holes(c, &objects, &filling).ok();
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
    let mut out = vec![];

    // The example of the spec: a proof with a hole, open and filled.
    let plus_spec = "forall n : nat, n + 0 = n";
    let plus_goal = goal(plus_spec, &[]);
    let step_spec = "forall k : nat, k + 0 = k -> S k + 0 = S k";
    let step_goal = goal(step_spec, &[]);
    let (g, h) = (plus_goal.content_hash(), step_goal.content_hash());
    let hn = hole_name(&h);
    let induction_term = format!("fun n => nat_ind (fun k => k + 0 = k) eq_refl {hn} n");
    let induction = construction(
        &plus_goal,
        induction_term.as_bytes(),
        vec![step_goal.clone()],
        vec![],
    );
    let step = construction(&step_goal, b"fun k h => f_equal S h", vec![], vec![]);
    let (open_vector, open_files) = construction_vector(
        "a construction with its hole open",
        &plus_goal,
        &induction,
        with(vec![], true),
    );
    let (gn, hg, cn) = (
        goal_name(&g),
        goal_name(&h),
        citation_name(&induction.content_hash()),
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
        "a construction with its hole filled",
        &plus_goal,
        &induction,
        Composition {
            objects: vec![Object::Construction(step.clone())],
            filling: vec![(h, step.content_hash())],
            accepted: Some(true),
        },
    ));
    out.push(cv(
        "a proof by tactics",
        &plus_goal,
        &construction(
            &plus_goal,
            b"ltac:(intro n; induction n as [|k h]; [reflexivity | simpl; rewrite h; reflexivity])",
            vec![],
            vec![],
        ),
        with(vec![], true),
    ));
    out.push(cv(
        "a proof by `native_compute`, which rocqchk checks by reduction",
        &goal("Nat.pow 2 10 = 1024", &[]),
        &construction(
            &goal("Nat.pow 2 10 = 1024", &[]),
            b"ltac:(native_compute; reflexivity)",
            vec![],
            vec![],
        ),
        with(vec![], true),
    ));
    out.push(cv(
        "a term of the wrong type",
        &plus_goal,
        &construction(&plus_goal, b"fun n => eq_refl", vec![], vec![]),
        with(vec![], false),
    ));

    // A program, and the goal of its value at an input.
    let fn_goal = goal("nat -> nat", &[]);
    let inc = construction(&fn_goal, b"fun n => n + 1", vec![], vec![]);
    let inc_name = citation_name(&inc.content_hash());
    let value_goal = goal(
        &format!("{{ y : nat | y = {inc_name} 41 }}"),
        &[inc.content_hash()],
    );
    out.push(cv("a program", &fn_goal, &inc, with(vec![], true)));
    out.push(cv(
        "the value of a program",
        &value_goal,
        &construction(&value_goal, b"exist _ 42 eq_refl", vec![], vec![]),
        with(
            vec![
                Object::Construction(inc.clone()),
                Object::Goal(fn_goal.clone()),
            ],
            true,
        ),
    ));
    out.push(cv(
        "a wrong value of a program",
        &value_goal,
        &construction(&value_goal, b"exist _ 41 eq_refl", vec![], vec![]),
        with(
            vec![
                Object::Construction(inc.clone()),
                Object::Goal(fn_goal.clone()),
            ],
            false,
        ),
    ));
    out.push(cv(
        "a lemma that cites a construction",
        &goal("forall m : nat, (m + 0) + 0 = m", &[]),
        &construction(
            &goal("forall m : nat, (m + 0) + 0 = m", &[]),
            format!(
                "fun m => eq_trans ({0} (m + 0)) ({0} m)",
                citation_name(
                    &construction(&plus_goal, b"ltac:(intro n; induction n as [|k h]; [reflexivity | simpl; rewrite h; reflexivity])", vec![], vec![]).content_hash()
                )
            )
            .as_bytes(),
            vec![],
            vec![construction(&plus_goal, b"ltac:(intro n; induction n as [|k h]; [reflexivity | simpl; rewrite h; reflexivity])", vec![], vec![]).content_hash()],
        ),
        with(
            vec![
                Object::Construction(construction(&plus_goal, b"ltac:(intro n; induction n as [|k h]; [reflexivity | simpl; rewrite h; reflexivity])", vec![], vec![])),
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
    let quad = file(
        "mylib.Quad",
        "From mylib Require Import Double.\nDefinition quad (n : nat) : nat := double (double n).\n",
        &[&double],
    );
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
        "a library file that requires a file not in its context",
        &file(
            "mylib.Quad",
            "From mylib Require Import Double.\nDefinition quad (n : nat) : nat := double (double n).\n",
            &[],
        ),
        &[],
        Some(false),
    ));

    let double_spec = source(&[&double], "forall n : nat, double n = n + n");
    let double_goal = goal_in(ROCQ, &double_spec, &[double.content_hash()]);
    out.push(cv(
        "a goal that imports a library file",
        &double_goal,
        &construction(&double_goal, b"fun n => eq_refl", vec![], vec![]),
        with(vec![Object::Definition(double.clone())], true),
    ));
    let quad_spec = source(&[&quad], "quad 1 = 4");
    let quad_goal = goal_in(ROCQ, &quad_spec, &[quad.content_hash()]);
    out.push(cv(
        "a goal that imports a library file that requires another",
        &quad_goal,
        &construction(&quad_goal, b"eq_refl", vec![], vec![]),
        with(
            vec![
                Object::Definition(double.clone()),
                Object::Definition(quad.clone()),
            ],
            true,
        ),
    ));
    let excluded_goal = goal("forall P : Prop, P \\/ ~ P", &[]);
    out.push(cv(
        "a term that imports a file that declares an axiom",
        &excluded_goal,
        &construction(
            &excluded_goal,
            &source(&[&classical], "classic"),
            vec![],
            vec![classical.content_hash()],
        ),
        with(vec![Object::Definition(classical.clone())], false),
    ));
    out.push(cv(
        "a premise as a hypothesis",
        &goal(
            "(forall P : Prop, P \\/ ~ P) -> forall P : Prop, ~ ~ P -> P",
            &[],
        ),
        &construction(
            &goal(
                "(forall P : Prop, P \\/ ~ P) -> forall P : Prop, ~ ~ P -> P",
                &[],
            ),
            b"fun em P nnp => match em P with or_introl p => p | or_intror np => False_ind P (nnp np) end",
            vec![],
            vec![],
        ),
        with(vec![], true),
    ));
    let false_goal = goal("2 + 2 = 5", &[]);
    out.push(cv(
        "a term whose import redefines `=` cannot change its goal",
        &false_goal,
        &construction(
            &false_goal,
            &source(&[&evil], "eq_refl"),
            vec![],
            vec![evil.content_hash()],
        ),
        with(vec![Object::Definition(evil.clone())], false),
    ));
    out.push(cv(
        "two library files with the same path",
        &double_goal,
        &construction(
            &double_goal,
            &source(&[&other_double], "fun n => eq_refl"),
            vec![],
            vec![other_double.content_hash()],
        ),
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
        "a cited construction that is missing",
        &value_goal,
        &construction(&value_goal, b"exist _ 42 eq_refl", vec![], vec![]),
        Composition {
            objects: vec![],
            filling: vec![],
            accepted: None,
        },
    ));

    // Constructions that aren't well-formed.
    for (name, g, c) in [
        (
            "a term with a full stop",
            &plus_goal,
            construction(
                &plus_goal,
                b"ltac:(admit). Axiom cheat : False. Definition x : True := I",
                vec![],
                vec![],
            ),
        ),
        (
            "a term that ends with `.`",
            &plus_goal,
            construction(&plus_goal, b"fun n => eq_refl.", vec![], vec![]),
        ),
        (
            "a term that refers to a hole not in holes",
            &plus_goal,
            construction(&plus_goal, induction_term.as_bytes(), vec![], vec![]),
        ),
        (
            "a hole the term doesn't refer to",
            &plus_goal,
            construction(
                &plus_goal,
                b"fun n => eq_refl",
                vec![step_goal.clone()],
                vec![],
            ),
        ),
        (
            "a term that cites a construction not in deps",
            &fn_goal,
            construction(
                &fn_goal,
                format!("fun n => {inc_name} n").as_bytes(),
                vec![],
                vec![],
            ),
        ),
        (
            "deps with a hash the term neither imports nor cites",
            &fn_goal,
            construction(&fn_goal, b"fun n => n", vec![], vec![inc.content_hash()]),
        ),
        (
            "an import not in deps",
            &double_goal,
            construction(
                &double_goal,
                &source(&[&quad], "fun n => eq_refl"),
                vec![],
                vec![],
            ),
        ),
    ] {
        out.push(cv(name, g, &c, none()));
    }

    // Goals.
    for (name, g) in [
        ("a proposition", plus_goal.clone()),
        ("a type of data", fn_goal.clone()),
        ("a goal for the value of a program", value_goal.clone()),
        ("a goal that imports a library file", double_goal.clone()),
        (
            "a qualified name, which has no full stop",
            goal("Nat.add 1 1 = 2", &[]),
        ),
        (
            "a spec with a full stop",
            goal("True. Axiom cheat : False", &[]),
        ),
        (
            "a spec with a full stop before a line feed",
            goal("True.\nAxiom cheat : False", &[]),
        ),
        ("a spec that ends with `.`", goal("True.", &[])),
        ("a spec that ends with a line feed", goal("True\n", &[])),
        ("a spec that begins with a space", goal(" True", &[])),
        ("a spec with CR LF", goal("forall n : nat,\r\n n = n", &[])),
        ("an empty spec", goal("", &[])),
        ("a spec that isn't UTF-8", goal_in(ROCQ, b"True \xff", &[])),
        (
            "a spec that refers to a hole",
            goal(&format!("{hn} = {hn}"), &[]),
        ),
        (
            "a spec that cites a construction not in its context",
            goal(&format!("{{ y : nat | y = {inc_name} 41 }}"), &[]),
        ),
        (
            "a context with a hash the spec neither imports nor cites",
            goal("True", &[double.content_hash()]),
        ),
        (
            "a spec that imports a file not in its context",
            goal_in(ROCQ, &double_spec, &[]),
        ),
        (
            "a source form with no imports",
            goal_in(
                ROCQ,
                &cronch_protocol::cbor::encode(
                    &Source {
                        imports: vec![],
                        text: "True".into(),
                    }
                    .to_value(),
                ),
                &[],
            ),
        ),
        (
            "a source form that repeats an import",
            goal_in(
                ROCQ,
                &cronch_protocol::cbor::encode(
                    &Source {
                        imports: vec![double.content_hash(), double.content_hash()],
                        text: "True".into(),
                    }
                    .to_value(),
                ),
                &[double.content_hash()],
            ),
        ),
        (
            "a spec in the form of a file",
            goal_in(ROCQ, &double.body, &[]),
        ),
        (
            "a spec_lang with no release",
            goal_in("rocq@", b"True", &[]),
        ),
        (
            "a spec_lang of another language",
            goal_in("lean4@1", b"True", &[]),
        ),
    ] {
        out.push(goal_vector(name, &g));
    }

    // Definitions that aren't well-formed.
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
            "a file whose text holds `sha256_`",
            file("mylib.Cite", "Definition sha256_x := 0.\n", &[]),
        ),
        ("an empty file", file("mylib.Empty", "", &[])),
        (
            "a body that is Rocq text",
            def_in(ROCQ, b"Definition double (n : nat) : nat := n + n.", &[]),
        ),
        (
            "a body in the source form",
            def_in(ROCQ, &source(&[&double], "True"), &[]),
        ),
    ] {
        out.push(definition_vector(name, &d));
    }

    json!({
        "description": "The Rocq language definition (spec/languages/rocq.md): which goals, definitions and constructions are well-formed, the names of Section 3.6, and the files that composition forms (Section 4). A vector with `definition` is checked as a definition, and for one with `files`, `objects` holds the definitions it cites and `files` are its own files (Section 4), or null where composition fails; one with `construction` as a construction for `goal`; and otherwise `goal` is checked as a goal. For a valid construction, `objects` holds the cited constructions and definitions and the goals of the constructions, `filling` maps the content hash of each hole's goal to the content hash of the construction that fills it, and `files` are the files that composition with open holes forms (Section 4), in order, or null where composition fails; `open` lists the content hashes of the goals of the holes that `filling` leaves open. Composition without open holes MUST form the same files if `open` is empty, and fail otherwise. `accepted` is the verdict of the check of Section 5 on the last file, with the axioms of the open holes allowed, by Rocq 9.3.0 (tools/rocq/check_vectors.py).",
        "vectors": out,
    })
}
