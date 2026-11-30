use super::{hex, hole, lean_goal, Json, LEAN};
use cronch_protocol::lean4::{self, citation_name, hole_name};
use cronch_protocol::{Construction, Goal, Hash, Holes, Object};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

fn goal_in(spec_lang: &str, spec: &[u8]) -> Goal {
    Goal {
        spec_lang: spec_lang.into(),
        spec: spec.to_vec(),
        context: BTreeSet::new(),
    }
}

fn construction(goal: &Goal, term: &str, holes: Vec<Goal>, deps: Vec<Hash>) -> Construction {
    Construction {
        goal: goal.content_hash(),
        term: term.as_bytes().to_vec(),
        holes: holes.into_iter().collect::<Holes>(),
        deps: deps.into_iter().collect(),
    }
}

fn encoded(object: Object) -> String {
    hex(&object.encode())
}

/// A vector of a construction, with what composition needs and the module it forms, or `None`
/// for a composition that fails.
struct Composition {
    objects: Vec<Object>,
    filling: Vec<(Hash, Hash)>,
    module: Option<String>,
}

fn none() -> Composition {
    Composition {
        objects: vec![],
        filling: vec![],
        module: None,
    }
}

fn goal_vector(name: &str, goal: &Goal) -> Json {
    let valid = lean4::check_goal(goal).is_ok();
    let mut v = json!({
        "name": name,
        "goal": encoded(Object::Goal(goal.clone())),
        "valid": valid,
    });
    if valid {
        v["hole_name"] = json!(hole_name(&goal.content_hash()));
    }
    v
}

fn construction_vector(
    name: &str,
    goal: &Goal,
    c: &Construction,
    composition: Composition,
) -> Json {
    let valid = lean4::check_construction(c, goal).is_ok();
    let mut v = json!({
        "name": name,
        "goal": encoded(Object::Goal(goal.clone())),
        "construction": encoded(Object::Construction(c.clone())),
        "valid": valid,
    });
    if !valid {
        assert!(composition.module.is_none() && composition.objects.is_empty());
        return v;
    }
    v["citation_name"] = json!(citation_name(&c.content_hash()));
    let mut objects: BTreeMap<Hash, Object> = composition
        .objects
        .iter()
        .map(|o| (o.content_hash(), o.clone()))
        .collect();
    objects.insert(goal.content_hash(), Object::Goal(goal.clone()));
    let filling: BTreeMap<Hash, Hash> = composition.filling.iter().copied().collect();
    let formed = lean4::module(c, &objects, &filling).ok();
    assert_eq!(formed, composition.module, "{name}");
    v["objects"] = json!(composition
        .objects
        .into_iter()
        .map(encoded)
        .collect::<Vec<_>>());
    v["filling"] = json!(filling
        .iter()
        .map(|(g, c)| (g.to_string(), json!(c.to_string())))
        .collect::<serde_json::Map<_, _>>());
    v["module"] = json!(formed);
    v
}

fn decl(name: &str, spec: &str, term: &str) -> String {
    format!("def {name} : {spec} :=\n{term}\n\n")
}

pub fn vectors() -> Json {
    let g = lean_goal();
    let g_spec = "\u{2200} (a b : Nat), a + b = b + a";
    let h_spec = "\u{2200} (x y : Nat), x + y = y + x";
    let k_spec = "\u{2200} (p q : Nat), p + q = q + p";
    let h = hole(h_spec);
    let k = hole(k_spec);
    let hn = hole_name(&h.content_hash());

    let mut out = vec![
        goal_vector("a goal", &g),
        goal_vector(
            "a goal over two lines, with a tab",
            &hole("\u{2200} (a b : Nat),\n\ta + b = b + a"),
        ),
        goal_vector("an empty spec", &hole("")),
        goal_vector(
            "a spec with CR LF",
            &hole("\u{2200} (a b : Nat),\r\n  a + b = b + a"),
        ),
        goal_vector("a spec that ends with a line feed", &hole("True\n")),
        goal_vector("a spec that begins with a space", &hole(" True")),
        goal_vector("a spec with NUL", &hole("True\u{0}")),
        goal_vector("a spec that isn't UTF-8", &goal_in(LEAN, b"True \xff")),
        goal_vector(
            "a spec that cites a construction not in its context",
            &hole(&format!(
                "{} = {}",
                citation_name(&g.content_hash()),
                citation_name(&g.content_hash())
            )),
        ),
        goal_vector(
            "a context with a construction the spec doesn't cite",
            &Goal {
                context: [g.content_hash()].into_iter().collect(),
                ..hole("True")
            },
        ),
        goal_vector(
            "a spec that refers to a hole",
            &hole(&format!("{} = 0", hole_name(&g.content_hash()))),
        ),
        goal_vector("a spec_lang with no version", &goal_in("lean4@", b"True")),
    ];

    // Complete, citing nothing.
    let direct = construction(&g, "Nat.add_comm", vec![], vec![]);
    let direct_name = citation_name(&direct.content_hash());
    out.push(construction_vector(
        "a complete construction",
        &g,
        &direct,
        Composition {
            objects: vec![],
            filling: vec![],
            module: Some(decl(&direct_name, g_spec, "Nat.add_comm")),
        },
    ));

    // Partial, with its hole filled.
    let sketch_term = format!("by\n  intro a b\n  exact {hn} a b");
    let sketch = construction(&g, &sketch_term, vec![h.clone()], vec![]);
    let fill_h = construction(&h, "Nat.add_comm", vec![], vec![]);
    out.push(construction_vector(
        "a partial construction, filled",
        &g,
        &sketch,
        Composition {
            objects: vec![Object::Construction(fill_h.clone())],
            filling: vec![(h.content_hash(), fill_h.content_hash())],
            module: Some(
                decl(&hn, h_spec, "Nat.add_comm")
                    + &decl(&citation_name(&sketch.content_hash()), g_spec, &sketch_term),
            ),
        },
    ));

    // Citing two constructions: of two ready declarations, the lesser name comes first.
    let for_h = construction(&h, "Nat.add_comm", vec![], vec![]);
    let for_k = construction(&k, "fun p q => Nat.add_comm p q", vec![], vec![]);
    let (an, bn) = (
        citation_name(&for_h.content_hash()),
        citation_name(&for_k.content_hash()),
    );
    let citing_term = format!("fun a b => (({an} a b).trans ({bn} b a)).trans ({bn} a b)");
    let citing = construction(
        &g,
        &citing_term,
        vec![],
        vec![for_h.content_hash(), for_k.content_hash()],
    );
    let mut cited = vec![
        (an.clone(), decl(&an, h_spec, "Nat.add_comm")),
        (bn.clone(), decl(&bn, k_spec, "fun p q => Nat.add_comm p q")),
    ];
    cited.sort();
    out.push(construction_vector(
        "a construction citing two",
        &g,
        &citing,
        Composition {
            objects: vec![
                Object::Construction(for_h.clone()),
                Object::Goal(h.clone()),
                Object::Construction(for_k.clone()),
                Object::Goal(k.clone()),
            ],
            filling: vec![],
            module: Some(
                cited.into_iter().map(|(_, d)| d).collect::<String>()
                    + &decl(&citation_name(&citing.content_hash()), g_spec, &citing_term),
            ),
        },
    ));

    // A hole whose filling cites a construction: the cited theorem comes before the hole's.
    let fill_citing_term = format!("fun x y => {bn} x y");
    let fill_citing = construction(&h, &fill_citing_term, vec![], vec![for_k.content_hash()]);
    out.push(construction_vector(
        "a partial construction, filled by one that cites",
        &g,
        &sketch,
        Composition {
            objects: vec![
                Object::Construction(fill_citing.clone()),
                Object::Construction(for_k.clone()),
                Object::Goal(k.clone()),
            ],
            filling: vec![(h.content_hash(), fill_citing.content_hash())],
            module: Some(
                decl(&bn, k_spec, "fun p q => Nat.add_comm p q")
                    + &decl(&hn, h_spec, &fill_citing_term)
                    + &decl(&citation_name(&sketch.content_hash()), g_spec, &sketch_term),
            ),
        },
    ));

    // A program, a goal that cites it, and a program whose proof is a hole that cites it.
    let program_spec = "Nat \u{2192} Nat";
    let program_goal = hole(program_spec);
    let program = construction(&program_goal, "fun n => n + 1", vec![], vec![]);
    let pn = citation_name(&program.content_hash());
    let citing_goal = |spec: &str| Goal {
        context: [program.content_hash()].into_iter().collect(),
        ..hole(spec)
    };
    out.push(goal_vector(
        "a goal that cites a construction",
        &citing_goal(&format!("{{ y : Nat // y = {pn} 41 }}")),
    ));
    out.push(construction_vector(
        "a program",
        &program_goal,
        &program,
        Composition {
            objects: vec![],
            filling: vec![],
            module: Some(decl(&pn, program_spec, "fun n => n + 1")),
        },
    ));
    let value_spec = format!("{{ y : Nat // y = {pn} 41 }}");
    let value_goal = citing_goal(&value_spec);
    let value = construction(&value_goal, "\u{27e8}42, rfl\u{27e9}", vec![], vec![]);
    out.push(construction_vector(
        "a value of a cited program",
        &value_goal,
        &value,
        Composition {
            objects: vec![
                Object::Construction(program.clone()),
                Object::Goal(program_goal.clone()),
            ],
            filling: vec![],
            module: Some(
                decl(&pn, program_spec, "fun n => n + 1")
                    + &decl(
                        &citation_name(&value.content_hash()),
                        &value_spec,
                        "\u{27e8}42, rfl\u{27e9}",
                    ),
            ),
        },
    ));
    let bound_spec = format!("\u{2200} n, n < {pn} n");
    let bound = citing_goal(&bound_spec);
    let bn_hole = hole_name(&bound.content_hash());
    let specified_spec = "{ f : Nat \u{2192} Nat // \u{2200} n, n < f n }";
    let specified_goal = hole(specified_spec);
    let specified_term = format!("\u{27e8}{pn}, {bn_hole}\u{27e9}");
    let specified = construction(
        &specified_goal,
        &specified_term,
        vec![bound.clone()],
        vec![program.content_hash()],
    );
    let bound_proof = construction(&bound, "fun n => Nat.lt_succ_self n", vec![], vec![]);
    out.push(construction_vector(
        "a program whose proof is a hole that cites it",
        &specified_goal,
        &specified,
        Composition {
            objects: vec![
                Object::Construction(program.clone()),
                Object::Goal(program_goal.clone()),
                Object::Construction(bound_proof.clone()),
            ],
            filling: vec![(bound.content_hash(), bound_proof.content_hash())],
            module: Some(
                decl(&pn, program_spec, "fun n => n + 1")
                    + &decl(&bn_hole, &bound_spec, "fun n => Nat.lt_succ_self n")
                    + &decl(
                        &citation_name(&specified.content_hash()),
                        specified_spec,
                        &specified_term,
                    ),
            ),
        },
    ));
    out.push(construction_vector(
        "a value of a cited program that is missing",
        &value_goal,
        &value,
        none(),
    ));

    // Compositions that fail.
    out.push(construction_vector(
        "a partial construction, with no filling",
        &g,
        &sketch,
        none(),
    ));
    let for_g = construction(&g, "Nat.add_comm", vec![], vec![]);
    out.push(construction_vector(
        "a partial construction, filled by a construction for another goal",
        &g,
        &sketch,
        Composition {
            objects: vec![Object::Construction(for_g.clone())],
            filling: vec![(h.content_hash(), for_g.content_hash())],
            module: None,
        },
    ));
    let circular = construction(&h, &hn, vec![h.clone()], vec![]);
    out.push(construction_vector(
        "a partial construction, filled by one that needs itself",
        &g,
        &sketch,
        Composition {
            objects: vec![Object::Construction(circular.clone())],
            filling: vec![(h.content_hash(), circular.content_hash())],
            module: None,
        },
    ));
    let other_lang = goal_in("lean4@4.36.0", h_spec.as_bytes());
    let foreign = construction(&other_lang, "Nat.add_comm", vec![], vec![]);
    let foreign_term = format!("fun a b => {} a b", citation_name(&foreign.content_hash()));
    let cites_foreign = construction(&g, &foreign_term, vec![], vec![foreign.content_hash()]);
    out.push(construction_vector(
        "a construction citing one in another language",
        &g,
        &cites_foreign,
        Composition {
            objects: vec![
                Object::Construction(foreign),
                Object::Goal(other_lang.clone()),
            ],
            filling: vec![],
            module: None,
        },
    ));

    // Constructions that are not well-formed.
    let kn = hole_name(&k.content_hash());
    for (name, c) in [
        (
            "a term that refers to a hole not in holes",
            construction(&g, &format!("{kn} {hn}"), vec![h.clone()], vec![]),
        ),
        (
            "holes with a goal the term doesn't refer to",
            construction(&g, &hn, vec![h.clone(), k.clone()], vec![]),
        ),
        (
            "a term that cites a construction not in deps",
            construction(
                &g,
                &format!("{an} {bn}"),
                vec![],
                vec![for_h.content_hash()],
            ),
        ),
        (
            "deps with a construction the term doesn't cite",
            construction(
                &g,
                &an,
                vec![],
                vec![for_h.content_hash(), for_k.content_hash()],
            ),
        ),
        (
            "a reference without its digest",
            construction(&g, "sha256_ is not a name", vec![], vec![]),
        ),
        (
            "a reference with an uppercase digest",
            construction(
                &g,
                &an.to_uppercase().replacen("SHA256_", "sha256_", 1),
                vec![],
                vec![],
            ),
        ),
        (
            "a hole in another language",
            construction(
                &g,
                &hole_name(&other_lang.content_hash()),
                vec![other_lang.clone()],
                vec![],
            ),
        ),
        (
            "a hole that isn't well-formed",
            construction(
                &g,
                &hole_name(&hole("True\n").content_hash()),
                vec![hole("True\n")],
                vec![],
            ),
        ),
        (
            "a term that ends with a line feed",
            construction(&g, "Nat.add_comm\n", vec![], vec![]),
        ),
        ("an empty term", construction(&g, "", vec![], vec![])),
        (
            "a construction for another goal",
            construction(&h, "Nat.add_comm", vec![], vec![]),
        ),
    ] {
        out.push(construction_vector(name, &g, &c, none()));
    }

    json!({
        "description": "The Lean 4 language definition (spec/languages/lean4.md, Sections 3 and 4). Each vector has a `goal` and may have a `construction`, each the hex of an object that is valid under spec/core.md. A vector is `valid` if its goal, or its construction as a construction for its goal, is well-formed (Section 3); an implementation MUST reject every other. For a valid goal, `hole_name` is the name by which a term refers to it as a hole; for a valid construction, `citation_name` is the name by which a term cites it. For a valid construction, composition (Section 4) is given the goal, the objects in `objects` (cited constructions, and the goals of constructions other than the vector's and those that fill holes) and `filling`, which maps each hole's content hash to the content hash of the construction that fills it, and MUST form exactly `module`, or fail if `module` is null.",
        "vectors": out,
    })
}
