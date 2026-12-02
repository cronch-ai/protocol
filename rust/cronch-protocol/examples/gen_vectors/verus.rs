use super::{hex, Json};
use cronch_protocol::verus::{self, citation_name, hole_name, MODULE_END, MODULE_START};
use cronch_protocol::{Construction, Definition, Goal, Hash, Holes, Object};
use serde_json::json;
use std::collections::BTreeMap;

pub const VERUS: &str = "verus@0.2026.11.02.8bf68ee";

fn goal(spec: &str, context: &[Hash]) -> Goal {
    goal_in(VERUS, spec.as_bytes(), context)
}

fn goal_in(spec_lang: &str, spec: &[u8], context: &[Hash]) -> Goal {
    Goal {
        spec_lang: spec_lang.into(),
        spec: spec.to_vec(),
        context: context.iter().copied().collect(),
    }
}

fn def(body: &str, context: &[Hash]) -> Definition {
    def_in(VERUS, body.as_bytes(), context)
}

fn def_in(spec_lang: &str, body: &[u8], context: &[Hash]) -> Definition {
    Definition {
        spec_lang: spec_lang.into(),
        body: body.to_vec(),
        context: context.iter().copied().collect(),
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

/// A vector of a construction, with what composition needs and the declarations of the module it
/// forms, or `None` for a composition that fails.
struct Composition {
    objects: Vec<Object>,
    filling: Vec<(Hash, Hash)>,
    declarations: Option<Vec<String>>,
    /// Whether composition is with open holes, so a hole the filling doesn't fill is assumed.
    open_holes: bool,
}

fn none() -> Composition {
    Composition {
        open_holes: false,
        objects: vec![],
        filling: vec![],
        declarations: None,
    }
}

fn goal_vector(name: &str, goal: &Goal) -> Json {
    let valid = verus::check_goal(goal).is_ok();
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

fn definition_vector(name: &str, d: &Definition) -> Json {
    let valid = verus::check_definition(d).is_ok();
    let mut v = json!({
        "name": name,
        "definition": encoded(Object::Definition(d.clone())),
        "valid": valid,
    });
    if valid {
        v["citation_name"] = json!(citation_name(&d.content_hash()));
    }
    v
}

/// A vector of a valid definition, with the definitions it cites and the declarations of its own
/// module, or `None` for a composition that fails.
fn definition_module_vector(
    name: &str,
    d: &Definition,
    cited: Vec<Definition>,
    declarations: Option<Vec<String>>,
) -> Json {
    let mut v = definition_vector(name, d);
    assert_eq!(v["valid"], json!(true), "{name}");
    let objects: Vec<Object> = cited.into_iter().map(Object::Definition).collect();
    let by_hash: BTreeMap<Hash, Object> = objects
        .iter()
        .map(|o| (o.content_hash(), o.clone()))
        .collect();
    let formed = verus::definition_module(d, &by_hash).ok();
    let expected = declarations.map(|ds| String::from(MODULE_START) + &ds.concat() + MODULE_END);
    assert_eq!(formed, expected, "{name}");
    v["objects"] = json!(objects.into_iter().map(encoded).collect::<Vec<_>>());
    v["module"] = json!(formed);
    v
}

fn construction_vector(
    name: &str,
    goal: &Goal,
    c: &Construction,
    composition: Composition,
) -> Json {
    let valid = verus::check_construction(c, goal).is_ok();
    let mut v = json!({
        "name": name,
        "goal": encoded(Object::Goal(goal.clone())),
        "construction": encoded(Object::Construction(c.clone())),
        "valid": valid,
    });
    if !valid {
        assert!(composition.declarations.is_none() && composition.objects.is_empty());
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
    let formed = if composition.open_holes {
        verus::module_with_open_holes(c, &objects, &filling).ok()
    } else {
        verus::module(c, &objects, &filling).ok()
    };
    let expected = composition
        .declarations
        .map(|ds| String::from(MODULE_START) + &ds.concat() + MODULE_END);
    assert_eq!(formed, expected, "{name}");
    v["objects"] = json!(composition
        .objects
        .into_iter()
        .map(encoded)
        .collect::<Vec<_>>());
    v["filling"] = json!(filling
        .iter()
        .map(|(g, c)| (g.to_string(), json!(c.to_string())))
        .collect::<serde_json::Map<_, _>>());
    if composition.open_holes {
        v["open_holes"] = json!(true);
    }
    v["module"] = json!(formed);
    v
}

/// The declaration of a function: `spec` named `name`, then a line feed and `term`.
fn function(name: &str, spec: &str, term: &str) -> String {
    let (keyword, rest) = split(spec);
    format!("{keyword} {name}{rest}\n{term}\n\n")
}

/// The declaration of an open hole: `spec` named `name`, assumed by Verus.
fn assumed(name: &str, spec: &str) -> String {
    let (keyword, rest) = split(spec);
    format!("#[verifier::external_body]\n{keyword} {name}{rest}\n{{ unimplemented!() }}\n\n")
}

/// The declaration of a definition: `body` named `name`.
fn definition(name: &str, body: &str) -> String {
    let (keyword, rest) = split(body);
    format!("{keyword} {name}{rest}\n\n")
}

fn split(text: &str) -> (&str, &str) {
    for keyword in ["proof fn", "spec fn", "fn"] {
        if let Some(rest) = text.strip_prefix(keyword) {
            return (keyword, rest);
        }
    }
    panic!("no keyword: {text}")
}

pub fn vectors() -> Json {
    // A program, and a lemma.
    let inc_spec =
        "fn(x: u64) -> (r: u64)\n    requires\n        x < 100,\n    ensures\n        r == x + 1,";
    let inc_goal = goal(inc_spec, &[]);
    let comm_spec = "proof fn(a: int, b: int)\n    ensures\n        a + b == b + a,";
    let comm_goal = goal(comm_spec, &[]);

    // A definition, one that cites it, and goals that cite them.
    let double_body = "spec fn(n: nat) -> nat {\n    n * 2\n}";
    let double = def(double_body, &[]);
    let dn = citation_name(&double.content_hash());
    let quad_body = format!("spec fn(n: nat) -> nat {{\n    {dn}({dn}(n))\n}}");
    let quad = def(&quad_body, &[double.content_hash()]);
    let qn = citation_name(&quad.content_hash());
    let double_spec = format!(
        "fn(x: u32) -> (r: u32)\n    requires\n        x < 1000,\n    ensures\n        r == {dn}(x as nat),"
    );
    let double_goal = goal(&double_spec, &[double.content_hash()]);
    let quad_spec = format!(
        "fn(x: u32) -> (r: u32)\n    requires\n        x < 250,\n    ensures\n        r == {qn}(x as nat),"
    );
    let quad_goal = goal(&quad_spec, &[quad.content_hash()]);
    let value_spec = format!("fn() -> (y: u64)\n    ensures\n        y == {dn}(21),");
    let value_goal = goal(&value_spec, &[double.content_hash()]);

    let mut out = vec![
        goal_vector("a program's goal", &inc_goal),
        goal_vector("a lemma's goal", &comm_goal),
        goal_vector("a goal that cites a definition", &double_goal),
        goal_vector("a goal for the value of a program", &value_goal),
        goal_vector(
            "a goal with a word that contains an excluded word",
            &goal(
                "proof fn(assumed: bool)\n    ensures\n        assumed || !assumed,",
                &[],
            ),
        ),
        goal_vector(
            "a goal with a tab",
            &goal("proof fn(a: int)\n\tensures\n\t\ta == a,", &[]),
        ),
        goal_vector(
            "a spec that begins with `spec fn(`",
            &goal("spec fn(a: int) -> int", &[]),
        ),
        goal_vector(
            "a spec with no keyword",
            &goal("(a: int)\n    ensures\n        a == a,", &[]),
        ),
        goal_vector(
            "a spec with a space before its parameters",
            &goal("proof fn (a: int)\n    ensures\n        a == a,", &[]),
        ),
        goal_vector(
            "a spec with generic parameters",
            &goal("proof fn<T>(a: T)\n    ensures\n        a == a,", &[]),
        ),
        goal_vector(
            "a spec with a name",
            &goal("proof fn lemma(a: int)\n    ensures\n        a == a,", &[]),
        ),
        goal_vector(
            "a spec with the word `assume`",
            &goal("proof fn(a: int)\n    ensures\n        assume == a,", &[]),
        ),
        goal_vector(
            "a spec with the word `unsafe`",
            &goal("fn(a: u8)\n    ensures\n        unsafe == a,", &[]),
        ),
        goal_vector(
            "a spec with an attribute",
            &goal("proof fn(a: int)\n    ensures\n        a == a, #[x]", &[]),
        ),
        goal_vector("an empty spec", &goal("", &[])),
        goal_vector(
            "a spec that ends with a line feed",
            &goal("proof fn(a: int)\n    ensures\n        a == a,\n", &[]),
        ),
        goal_vector(
            "a spec that begins with a space",
            &goal(" proof fn(a: int)\n    ensures\n        a == a,", &[]),
        ),
        goal_vector(
            "a spec with CR LF",
            &goal("proof fn(a: int)\r\n    ensures\r\n        a == a,", &[]),
        ),
        goal_vector(
            "a spec that isn't UTF-8",
            &goal_in(VERUS, b"proof fn(a: int) ensures a == a, // \xff", &[]),
        ),
        goal_vector(
            "a spec that cites a definition not in its context",
            &goal(&double_spec, &[]),
        ),
        goal_vector(
            "a context with a definition the spec doesn't cite",
            &goal(inc_spec, &[double.content_hash()]),
        ),
        goal_vector(
            "a spec that refers to a hole",
            &goal(
                &format!(
                    "proof fn(a: int)\n    ensures\n        {}(a),",
                    hole_name(&inc_goal.content_hash())
                ),
                &[],
            ),
        ),
        goal_vector(
            "a spec_lang with no release",
            &goal_in("verus@", inc_spec.as_bytes(), &[]),
        ),
        goal_vector(
            "a spec_lang of another language",
            &goal_in("lean4@4.35.0", inc_spec.as_bytes(), &[]),
        ),
        definition_module_vector(
            "a definition",
            &double,
            vec![],
            Some(vec![definition(&dn, double_body)]),
        ),
        definition_module_vector(
            "a definition that cites a definition",
            &quad,
            vec![double.clone()],
            Some(vec![
                definition(&dn, double_body),
                definition(&qn, &quad_body),
            ]),
        ),
        definition_module_vector(
            "a definition whose cited definition is missing",
            &quad,
            vec![],
            None,
        ),
        definition_vector(
            "a definition that cites a definition not in its context",
            &def(&quad_body, &[]),
        ),
        definition_vector(
            "a body that begins with `fn(`",
            &def("fn(n: u64) -> u64 {\n    n\n}", &[]),
        ),
        definition_vector(
            "a body that begins with `proof fn(`",
            &def("proof fn(n: int) {\n}", &[]),
        ),
        definition_vector(
            "a body with an attribute",
            &def("spec fn(n: nat) -> nat {\n    #[x] n\n}", &[]),
        ),
        definition_vector(
            "a body that refers to a hole",
            &def(
                &format!(
                    "spec fn(n: nat) -> nat {{\n    {}(n)\n}}",
                    hole_name(&inc_goal.content_hash())
                ),
                &[],
            ),
        ),
        definition_vector(
            "a definition in another language",
            &def_in("lean4@4.35.0", double_body.as_bytes(), &[]),
        ),
    ];

    // A complete program, and a complete lemma.
    let inc_term = "{\n    x + 1\n}";
    let inc = construction(&inc_goal, inc_term, vec![], vec![]);
    let inc_name = citation_name(&inc.content_hash());
    out.push(construction_vector(
        "a program",
        &inc_goal,
        &inc,
        Composition {
            open_holes: false,
            objects: vec![],
            filling: vec![],
            declarations: Some(vec![function(&inc_name, inc_spec, inc_term)]),
        },
    ));
    let comm = construction(&comm_goal, "{\n}", vec![], vec![]);
    let comm_name = citation_name(&comm.content_hash());
    out.push(construction_vector(
        "a lemma",
        &comm_goal,
        &comm,
        Composition {
            open_holes: false,
            objects: vec![],
            filling: vec![],
            declarations: Some(vec![function(&comm_name, comm_spec, "{\n}")]),
        },
    ));

    // A program specified by a definition, and one by a definition that cites another.
    let double_term = "{\n    x * 2\n}";
    let doubler = construction(&double_goal, double_term, vec![], vec![]);
    out.push(construction_vector(
        "a program specified by a definition",
        &double_goal,
        &doubler,
        Composition {
            open_holes: false,
            objects: vec![Object::Definition(double.clone())],
            filling: vec![],
            declarations: Some(vec![
                definition(&dn, double_body),
                function(
                    &citation_name(&doubler.content_hash()),
                    &double_spec,
                    double_term,
                ),
            ]),
        },
    ));
    let helper_spec = "proof fn(n: nat)\n    ensures\n        n + n == n * 2,";
    let helper_goal = goal(helper_spec, &[]);
    let helper_term = format!("{{\n    assert({dn}(n) == n + n);\n}}");
    let helper = construction(
        &helper_goal,
        &helper_term,
        vec![],
        vec![double.content_hash()],
    );
    out.push(construction_vector(
        "a lemma that uses a definition its contract doesn't mention",
        &helper_goal,
        &helper,
        Composition {
            open_holes: false,
            objects: vec![Object::Definition(double.clone())],
            filling: vec![],
            declarations: Some(vec![
                definition(&dn, double_body),
                function(
                    &citation_name(&helper.content_hash()),
                    helper_spec,
                    &helper_term,
                ),
            ]),
        },
    ));
    let doubler_name = citation_name(&doubler.content_hash());
    let quad_term = format!("{{\n    let y = {doubler_name}(x);\n    {doubler_name}(y)\n}}");
    let quadrupler = construction(&quad_goal, &quad_term, vec![], vec![doubler.content_hash()]);
    let quadrupler_name = citation_name(&quadrupler.content_hash());
    // `quad` needs `double`, and `doubler` needs `double`: once `double` is placed, the lesser of
    // the two names comes first.
    let mut ready = vec![
        (qn.clone(), definition(&qn, &quad_body)),
        (
            doubler_name.clone(),
            function(&doubler_name, &double_spec, double_term),
        ),
    ];
    ready.sort();
    out.push(construction_vector(
        "a program that calls a cited program",
        &quad_goal,
        &quadrupler,
        Composition {
            open_holes: false,
            objects: vec![
                Object::Definition(quad.clone()),
                Object::Definition(double.clone()),
                Object::Construction(doubler.clone()),
                Object::Goal(double_goal.clone()),
            ],
            filling: vec![],
            declarations: Some(
                [definition(&dn, double_body)]
                    .into_iter()
                    .chain(ready.into_iter().map(|(_, d)| d))
                    .chain([function(&quadrupler_name, &quad_spec, &quad_term)])
                    .collect(),
            ),
        },
    ));

    // The value of a program at an input.
    let value_term = "{\n    42\n}";
    let value = construction(&value_goal, value_term, vec![], vec![]);
    out.push(construction_vector(
        "the value of a program at an input",
        &value_goal,
        &value,
        Composition {
            open_holes: false,
            objects: vec![Object::Definition(double.clone())],
            filling: vec![],
            declarations: Some(vec![
                definition(&dn, double_body),
                function(
                    &citation_name(&value.content_hash()),
                    &value_spec,
                    value_term,
                ),
            ]),
        },
    ));

    // A partial program, with its hole filled; and one whose term calls a lemma.
    let add2_spec =
        "fn(x: u64) -> (r: u64)\n    requires\n        x < 50,\n    ensures\n        r == x + 2,";
    let add2_goal = goal(add2_spec, &[]);
    let hn = hole_name(&inc_goal.content_hash());
    let add2_term = format!("{{\n    let y = {hn}(x);\n    {hn}(y)\n}}");
    let add2 = construction(&add2_goal, &add2_term, vec![inc_goal.clone()], vec![]);
    out.push(construction_vector(
        "a partial program, filled",
        &add2_goal,
        &add2,
        Composition {
            open_holes: false,
            objects: vec![Object::Construction(inc.clone())],
            filling: vec![(inc_goal.content_hash(), inc.content_hash())],
            declarations: Some(vec![
                function(&hn, inc_spec, inc_term),
                function(&citation_name(&add2.content_hash()), add2_spec, &add2_term),
            ]),
        },
    ));
    out.push(construction_vector(
        "a partial program, with its hole open",
        &add2_goal,
        &add2,
        Composition {
            objects: vec![],
            filling: vec![],
            declarations: Some(vec![
                assumed(&hn, inc_spec),
                function(&citation_name(&add2.content_hash()), add2_spec, &add2_term),
            ]),
            open_holes: true,
        },
    ));
    let comm3_spec =
        "proof fn(a: int, b: int, c: int)\n    ensures\n        a + b + c == c + b + a,";
    let comm3_goal = goal(comm3_spec, &[]);
    let comm3_term = format!("{{\n    {comm_name}(a + b, c);\n    {comm_name}(a, b);\n}}");
    let comm3 = construction(&comm3_goal, &comm3_term, vec![], vec![comm.content_hash()]);
    out.push(construction_vector(
        "a lemma that calls a cited lemma",
        &comm3_goal,
        &comm3,
        Composition {
            open_holes: false,
            objects: vec![
                Object::Construction(comm.clone()),
                Object::Goal(comm_goal.clone()),
            ],
            filling: vec![],
            declarations: Some(vec![
                function(&comm_name, comm_spec, "{\n}"),
                function(
                    &citation_name(&comm3.content_hash()),
                    comm3_spec,
                    &comm3_term,
                ),
            ]),
        },
    ));
    // A hole filled by a construction that cites one: the cited function comes before the hole's.
    let inc_via_term = format!("{{\n    {inc_name}(x)\n}}");
    let inc_via = construction(&inc_goal, &inc_via_term, vec![], vec![inc.content_hash()]);
    out.push(construction_vector(
        "a partial program, filled by one that cites",
        &add2_goal,
        &add2,
        Composition {
            open_holes: false,
            objects: vec![
                Object::Construction(inc_via.clone()),
                Object::Construction(inc.clone()),
                Object::Goal(inc_goal.clone()),
            ],
            filling: vec![(inc_goal.content_hash(), inc_via.content_hash())],
            declarations: Some(vec![
                function(&inc_name, inc_spec, inc_term),
                function(&hn, inc_spec, &inc_via_term),
                function(&citation_name(&add2.content_hash()), add2_spec, &add2_term),
            ]),
        },
    ));

    // Compositions that fail.
    out.push(construction_vector(
        "a partial program, with no filling",
        &add2_goal,
        &add2,
        none(),
    ));
    out.push(construction_vector(
        "a partial program, filled by a construction for another goal",
        &add2_goal,
        &add2,
        Composition {
            open_holes: false,
            objects: vec![Object::Construction(comm.clone())],
            filling: vec![(inc_goal.content_hash(), comm.content_hash())],
            declarations: None,
        },
    ));
    let circular = construction(
        &inc_goal,
        &format!("{{\n    {hn}(x)\n}}"),
        vec![inc_goal.clone()],
        vec![],
    );
    out.push(construction_vector(
        "a partial program, filled by one that needs itself",
        &add2_goal,
        &add2,
        Composition {
            open_holes: false,
            objects: vec![Object::Construction(circular.clone())],
            filling: vec![(inc_goal.content_hash(), circular.content_hash())],
            declarations: None,
        },
    ));
    out.push(construction_vector(
        "a program whose definition is missing",
        &double_goal,
        &doubler,
        none(),
    ));
    // A goal whose context names a construction where it needs a definition.
    let misnamed_spec = format!("fn(x: u64) -> (r: u64)\n    ensures\n        r == {inc_name}(x),");
    let misnamed_goal = goal(&misnamed_spec, &[inc.content_hash()]);
    let misnamed = construction(&misnamed_goal, "{\n    0\n}", vec![], vec![]);
    out.push(construction_vector(
        "a goal whose context names a construction",
        &misnamed_goal,
        &misnamed,
        Composition {
            open_holes: false,
            objects: vec![
                Object::Construction(inc.clone()),
                Object::Goal(inc_goal.clone()),
            ],
            filling: vec![],
            declarations: None,
        },
    ));
    let other_lang = "verus@0.2026.10.01.0000000";
    let foreign_goal = goal_in(other_lang, inc_spec.as_bytes(), &[]);
    let foreign = construction(&foreign_goal, inc_term, vec![], vec![]);
    let foreign_term = format!("{{\n    {}(x)\n}}", citation_name(&foreign.content_hash()));
    let cites_foreign = construction(
        &inc_goal,
        &foreign_term,
        vec![],
        vec![foreign.content_hash()],
    );
    out.push(construction_vector(
        "a program citing one in another release",
        &inc_goal,
        &cites_foreign,
        Composition {
            open_holes: false,
            objects: vec![Object::Construction(foreign), Object::Goal(foreign_goal)],
            filling: vec![],
            declarations: None,
        },
    ));
    let foreign_double = def_in(other_lang, double_body.as_bytes(), &[]);
    let fdn = citation_name(&foreign_double.content_hash());
    let foreign_def_spec = format!(
        "fn(x: u32) -> (r: u32)\n    requires\n        x < 1000,\n    ensures\n        r == {fdn}(x as nat),"
    );
    let foreign_def_goal = goal(&foreign_def_spec, &[foreign_double.content_hash()]);
    let foreign_def = construction(&foreign_def_goal, double_term, vec![], vec![]);
    out.push(construction_vector(
        "a program specified by a definition in another release",
        &foreign_def_goal,
        &foreign_def,
        Composition {
            open_holes: false,
            objects: vec![Object::Definition(foreign_double)],
            filling: vec![],
            declarations: None,
        },
    ));

    // Constructions that are not well-formed.
    let comm_hn = hole_name(&comm_goal.content_hash());
    for (name, g, c) in [
        (
            "a term that isn't a block",
            &inc_goal,
            construction(&inc_goal, "x + 1", vec![], vec![]),
        ),
        (
            "a term with the word `assume`",
            &comm_goal,
            construction(&comm_goal, "{\n    assume(false);\n}", vec![], vec![]),
        ),
        (
            "a term with the word `admit`",
            &comm_goal,
            construction(&comm_goal, "{\n    admit();\n}", vec![], vec![]),
        ),
        (
            "a term with an attribute",
            &inc_goal,
            construction(
                &inc_goal,
                "{\n    #[allow(unused)]\n    x + 1\n}",
                vec![],
                vec![],
            ),
        ),
        (
            "a term that includes a file",
            &inc_goal,
            construction(&inc_goal, "{\n    include!(\"x\")\n}", vec![], vec![]),
        ),
        (
            "a term that closes its body early",
            &inc_goal,
            construction(&inc_goal, "{\n    x + 1\n}\nmod m {\n}", vec![], vec![]),
        ),
        (
            "a term that refers to a hole not in holes",
            &add2_goal,
            construction(&add2_goal, &add2_term, vec![], vec![]),
        ),
        (
            "holes with a goal the term doesn't refer to",
            &add2_goal,
            construction(
                &add2_goal,
                &add2_term,
                vec![inc_goal.clone(), comm_goal.clone()],
                vec![],
            ),
        ),
        (
            "a hole that isn't a well-formed goal",
            &comm3_goal,
            construction(
                &comm3_goal,
                &format!(
                    "{{\n    {}(a, b);\n}}",
                    hole_name(&goal("spec fn(a: int, b: int) -> bool", &[]).content_hash())
                ),
                vec![goal("spec fn(a: int, b: int) -> bool", &[])],
                vec![],
            ),
        ),
        (
            "a hole in another release",
            &comm3_goal,
            construction(
                &comm3_goal,
                &format!(
                    "{{\n    {}(a, b);\n}}",
                    hole_name(&goal_in(other_lang, comm_spec.as_bytes(), &[]).content_hash())
                ),
                vec![goal_in(other_lang, comm_spec.as_bytes(), &[])],
                vec![],
            ),
        ),
        (
            "a term that cites what is neither in deps nor in its goal's context",
            &comm3_goal,
            construction(&comm3_goal, &comm3_term, vec![], vec![]),
        ),
        (
            "deps with a construction the term doesn't cite",
            &comm3_goal,
            construction(
                &comm3_goal,
                &comm3_term,
                vec![],
                vec![comm.content_hash(), inc.content_hash()],
            ),
        ),
        (
            "a construction for another goal",
            &comm3_goal,
            construction(&comm_goal, "{\n}", vec![], vec![]),
        ),
        (
            "a construction whose goal begins with `spec fn(`",
            &goal("spec fn(a: int) -> int", &[]),
            construction(
                &goal("spec fn(a: int) -> int", &[]),
                "{\n    a\n}",
                vec![],
                vec![],
            ),
        ),
        (
            "a term that refers to a hole of a lemma by a hole of a program",
            &add2_goal,
            construction(
                &add2_goal,
                &format!("{{\n    {comm_hn}(x)\n}}"),
                vec![inc_goal.clone()],
                vec![],
            ),
        ),
    ] {
        out.push(construction_vector(name, g, &c, none()));
    }
    // A term may name a definition of its goal's context without citing it in deps.
    let named_term = format!("{{\n    let r = x * 2;\n    assert(r == {dn}(x as nat));\n    r\n}}");
    let named = construction(&double_goal, &named_term, vec![], vec![]);
    out.push(construction_vector(
        "a term that names a definition of its goal's context",
        &double_goal,
        &named,
        Composition {
            open_holes: false,
            objects: vec![Object::Definition(double.clone())],
            filling: vec![],
            declarations: Some(vec![
                definition(&dn, double_body),
                function(
                    &citation_name(&named.content_hash()),
                    &double_spec,
                    &named_term,
                ),
            ]),
        },
    ));

    json!({
        "description": "The Verus language definition (spec/languages/verus.md): which goals, definitions and constructions are well-formed, the names of Section 3.5, and the module that composition forms (Section 4). A vector with `definition` is checked as a definition, and for one with `module`, `objects` holds the definitions it cites and `module` is its own module (Section 4), or null where composition fails; one with `construction` as a construction for `goal`; and otherwise `goal` is checked as a goal. For a valid construction, `objects` holds the cited constructions and definitions and the goals of the constructions, `filling` maps the content hash of each hole's goal to the content hash of the construction that fills it, and `module` is the module that composition forms, or null where composition fails. Where `open_holes` is true, composition is with open holes (Section 4), and a hole that `filling` doesn't fill is open. Each module was verified by Verus 0.2026.11.02.8bf68ee.",
        "vectors": out,
    })
}
