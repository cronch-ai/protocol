use super::{hex, Json};
use cronch_protocol::dafny::{self, citation_name, hole_name};
use cronch_protocol::{Construction, Definition, Goal, Hash, Holes, Object};
use serde_json::json;
use std::collections::BTreeMap;

pub const DAFNY: &str = "dafny@4.11.0";

fn goal(spec: &str, context: &[Hash]) -> Goal {
    goal_in(DAFNY, spec.as_bytes(), context)
}

fn goal_in(spec_lang: &str, spec: &[u8], context: &[Hash]) -> Goal {
    Goal {
        spec_lang: spec_lang.into(),
        spec: spec.to_vec(),
        context: context.iter().copied().collect(),
    }
}

fn def(body: &str, context: &[Hash]) -> Definition {
    def_in(DAFNY, body.as_bytes(), context)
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

/// A vector of a construction, with what composition needs, the declarations of the module it
/// forms (`None` for a composition that fails), and whether Dafny accepts that module.
struct Composition {
    objects: Vec<Object>,
    filling: Vec<(Hash, Hash)>,
    declarations: Option<Vec<String>>,
    accepted: bool,
}

fn none() -> Composition {
    Composition {
        objects: vec![],
        filling: vec![],
        declarations: None,
        accepted: false,
    }
}

fn accepted(
    objects: Vec<Object>,
    filling: Vec<(Hash, Hash)>,
    declarations: Vec<String>,
) -> Composition {
    Composition {
        objects,
        filling,
        declarations: Some(declarations),
        accepted: true,
    }
}

fn rejected(objects: Vec<Object>, declarations: Vec<String>) -> Composition {
    Composition {
        objects,
        filling: vec![],
        declarations: Some(declarations),
        accepted: false,
    }
}

fn goal_vector(name: &str, goal: &Goal) -> Json {
    let valid = dafny::check_goal(goal).is_ok();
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
    let valid = dafny::check_definition(d).is_ok();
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

/// A vector of a valid definition, with the definitions it cites, the declarations of its own
/// module (`None` for a composition that fails), and whether Dafny accepts that module.
fn definition_module_vector(
    name: &str,
    d: &Definition,
    cited: Vec<Definition>,
    declarations: Option<Vec<String>>,
    accepted: bool,
) -> Json {
    let mut v = definition_vector(name, d);
    assert_eq!(v["valid"], json!(true), "{name}");
    let objects: Vec<Object> = cited.into_iter().map(Object::Definition).collect();
    let by_hash: BTreeMap<Hash, Object> = objects
        .iter()
        .map(|o| (o.content_hash(), o.clone()))
        .collect();
    let formed = dafny::definition_module(d, &by_hash).ok();
    assert_eq!(formed, declarations.map(|ds| ds.concat()), "{name}");
    v["objects"] = json!(objects.into_iter().map(encoded).collect::<Vec<_>>());
    if formed.is_some() {
        v["accepted"] = json!(accepted);
    }
    v["module"] = json!(formed);
    v
}

fn construction_vector(
    name: &str,
    goal: &Goal,
    c: &Construction,
    composition: Composition,
) -> Json {
    let valid = dafny::check_construction(c, goal).is_ok();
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
    let composed = dafny::module_with_open_holes(c, &objects, &filling).ok();
    let formed = composed.as_ref().map(|m| m.formed.clone());
    assert_eq!(
        formed,
        composition.declarations.map(|ds| ds.concat()),
        "{name}"
    );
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
    if let Some(m) = composed {
        v["open"] = json!(m.open.iter().map(|h| h.to_string()).collect::<Vec<_>>());
        v["accepted"] = json!(composition.accepted);
    }
    v
}

/// The declaration of a method or lemma: `spec` named `name`, then a line feed and `term`.
fn function(name: &str, spec: &str, term: &str) -> String {
    let (keyword, rest) = split(spec);
    format!("{keyword} {name}{rest}\n{term}\n\n")
}

/// The declaration of an open hole: `spec` named `name`, with no body, assumed by Dafny.
fn assumed(name: &str, spec: &str) -> String {
    let (keyword, rest) = split(spec);
    format!("{keyword} {{:axiom}} {name}{rest}\n\n")
}

/// The declaration of a definition: `body` named `name`.
fn definition(name: &str, body: &str) -> String {
    let (keyword, rest) = split(body);
    format!("{keyword} {name}{rest}\n\n")
}

fn split(text: &str) -> (&str, &str) {
    for keyword in [
        "ghost function",
        "ghost predicate",
        "function",
        "predicate",
        "method",
        "lemma",
    ] {
        if let Some(rest) = text.strip_prefix(keyword) {
            return (keyword, rest);
        }
    }
    panic!("no keyword: {text}")
}

pub fn vectors() -> Json {
    // A program, and a lemma.
    let inc_spec = "method(x: int) returns (r: int)\n  requires x < 100\n  ensures r == x + 1";
    let inc_goal = goal(inc_spec, &[]);
    let comm_spec = "lemma(a: int, b: int)\n  ensures a + b == b + a";
    let comm_goal = goal(comm_spec, &[]);

    // A definition, one that cites it, and goals that cite them.
    let double_body = "function(n: nat): nat {\n  n * 2\n}";
    let double = def(double_body, &[]);
    let dn = citation_name(&double.content_hash());
    let quad_body = format!("function(n: nat): nat {{\n  {dn}({dn}(n))\n}}");
    let quad = def(&quad_body, &[double.content_hash()]);
    let qn = citation_name(&quad.content_hash());
    let double_spec = format!("method(x: nat) returns (r: nat)\n  ensures r == {dn}(x)");
    let double_goal = goal(&double_spec, &[double.content_hash()]);
    let quad_spec = format!("method(x: nat) returns (r: nat)\n  ensures r == {qn}(x)");
    let quad_goal = goal(&quad_spec, &[quad.content_hash()]);
    let value_spec = format!("method() returns (y: nat)\n  ensures y == {dn}(21)");
    let value_goal = goal(&value_spec, &[double.content_hash()]);

    // The largest element of a sequence: a ghost predicate, and a program specified by it.
    let max_body =
        "ghost predicate(s: seq<int>, m: int) {\n  m in s && forall i :: 0 <= i < |s| ==> s[i] <= m\n}";
    let max = def(max_body, &[]);
    let mn = citation_name(&max.content_hash());
    let max_spec =
        format!("method(s: seq<int>) returns (m: int)\n  requires |s| > 0\n  ensures {mn}(s, m)");
    let max_goal = goal(&max_spec, &[max.content_hash()]);

    let mut out = vec![
        goal_vector("a program's goal", &inc_goal),
        goal_vector("a lemma's goal", &comm_goal),
        goal_vector("a goal that cites a definition", &double_goal),
        goal_vector("a goal for the value of a program", &value_goal),
        goal_vector("a goal that cites a ghost predicate", &max_goal),
        goal_vector(
            "a goal with a word that contains an excluded word",
            &goal("lemma(assumed: bool)\n  ensures assumed || !assumed", &[]),
        ),
        goal_vector(
            "a goal with a tab",
            &goal("lemma(a: int)\n\tensures a == a", &[]),
        ),
        goal_vector(
            "a goal with a set display",
            &goal("lemma(a: int)\n  ensures a in {a, 1}", &[]),
        ),
        goal_vector(
            "a goal whose decreases clause is a product",
            &goal("lemma(a: nat, b: nat)\n  decreases a * b", &[]),
        ),
        goal_vector(
            "a spec that begins with `function(`",
            &goal("function(a: int): int", &[]),
        ),
        goal_vector(
            "a spec with no keyword",
            &goal("(a: int)\n  ensures a == a", &[]),
        ),
        goal_vector(
            "a spec with a space before its parameters",
            &goal("lemma (a: int)\n  ensures a == a", &[]),
        ),
        goal_vector(
            "a spec with type parameters",
            &goal("lemma<T>(a: T)\n  ensures a == a", &[]),
        ),
        goal_vector(
            "a spec with a name",
            &goal("lemma L(a: int)\n  ensures a == a", &[]),
        ),
        goal_vector(
            "a spec of a ghost method",
            &goal("ghost method(a: int)\n  ensures a == a", &[]),
        ),
        goal_vector(
            "a spec with the word `assume`",
            &goal("lemma(a: int)\n  ensures assume == a", &[]),
        ),
        goal_vector(
            "a spec with the word `expect`",
            &goal("method(a: int)\n  ensures expect == a", &[]),
        ),
        goal_vector(
            "a spec with an attribute",
            &goal("lemma {:axiom}(a: int)\n  ensures a == a", &[]),
        ),
        goal_vector(
            "a spec with an attribute after a space",
            &goal("lemma(a: int)\n  ensures { :verify false} a == a", &[]),
        ),
        goal_vector(
            "a spec with an attribute after a line feed",
            &goal("lemma(a: int)\n  ensures {\n:axiom} a == a", &[]),
        ),
        goal_vector(
            "a spec with an `@` attribute",
            &goal("lemma(a: int)\n  ensures a == a\n@Axiom", &[]),
        ),
        goal_vector(
            "a spec with a line comment",
            &goal("lemma(a: int)\n  ensures a == a // x", &[]),
        ),
        goal_vector(
            "a spec with a block comment",
            &goal("lemma(a: int)\n  ensures a == a /* x */", &[]),
        ),
        goal_vector(
            "a spec with `decreases *`",
            &goal("method(n: nat)\n  decreases *", &[]),
        ),
        goal_vector(
            "a spec with `decreases*`",
            &goal("method(n: nat)\n  decreases*", &[]),
        ),
        goal_vector(
            "a spec with `modifies`",
            &goal("method(a: array<int>)\n  modifies a", &[]),
        ),
        goal_vector("an empty spec", &goal("", &[])),
        goal_vector(
            "a spec that ends with a line feed",
            &goal("lemma(a: int)\n  ensures a == a\n", &[]),
        ),
        goal_vector(
            "a spec that begins with a space",
            &goal(" lemma(a: int)\n  ensures a == a", &[]),
        ),
        goal_vector(
            "a spec with CR LF",
            &goal("lemma(a: int)\r\n  ensures a == a", &[]),
        ),
        goal_vector(
            "a spec that isn't UTF-8",
            &goal_in(DAFNY, b"lemma(a: int) ensures a == a \xff", &[]),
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
                    "lemma(a: int)\n  ensures {}(a) == a",
                    hole_name(&inc_goal.content_hash())
                ),
                &[],
            ),
        ),
        goal_vector(
            "a spec_lang with no release",
            &goal_in("dafny@", inc_spec.as_bytes(), &[]),
        ),
        goal_vector(
            "a spec_lang of another language",
            &goal_in("verus@0.2026.11.02.8bf68ee", inc_spec.as_bytes(), &[]),
        ),
        definition_module_vector(
            "a definition",
            &double,
            vec![],
            Some(vec![definition(&dn, double_body)]),
            true,
        ),
        definition_module_vector(
            "a ghost predicate",
            &max,
            vec![],
            Some(vec![definition(&mn, max_body)]),
            true,
        ),
        definition_module_vector(
            "a definition that cites a definition",
            &quad,
            vec![double.clone()],
            Some(vec![
                definition(&dn, double_body),
                definition(&qn, &quad_body),
            ]),
            true,
        ),
        definition_module_vector(
            "a definition whose cited definition is missing",
            &quad,
            vec![],
            None,
            false,
        ),
    ];
    // A function with no body is an axiom: Dafny warns, and the warning fails verification.
    let bodiless_body = "function(n: nat): nat\n  ensures false";
    let bodiless = def(bodiless_body, &[]);
    out.extend([
        definition_module_vector(
            "a definition with no body",
            &bodiless,
            vec![],
            Some(vec![definition(
                &citation_name(&bodiless.content_hash()),
                bodiless_body,
            )]),
            false,
        ),
        definition_vector(
            "a definition that cites a definition not in its context",
            &def(&quad_body, &[]),
        ),
        definition_vector(
            "a body that begins with `method(`",
            &def("method(n: int) returns (r: int) {\n  r := n;\n}", &[]),
        ),
        definition_vector(
            "a body that begins with `lemma(`",
            &def("lemma(n: int) {\n}", &[]),
        ),
        definition_vector(
            "a body with an attribute",
            &def("function(n: nat): nat {\n  {:x} n\n}", &[]),
        ),
        definition_vector(
            "a body with a name",
            &def("function F(n: nat): nat {\n  n\n}", &[]),
        ),
        definition_vector(
            "a body that refers to a hole",
            &def(
                &format!(
                    "function(n: nat): nat {{\n  {}(n)\n}}",
                    hole_name(&inc_goal.content_hash())
                ),
                &[],
            ),
        ),
        definition_vector(
            "a definition in another language",
            &def_in("lean4@4.35.0", double_body.as_bytes(), &[]),
        ),
    ]);

    // A complete program, and a complete lemma.
    let inc_term = "{\n  r := x + 1;\n}";
    let inc = construction(&inc_goal, inc_term, vec![], vec![]);
    let inc_name = citation_name(&inc.content_hash());
    out.push(construction_vector(
        "a program",
        &inc_goal,
        &inc,
        accepted(
            vec![],
            vec![],
            vec![function(&inc_name, inc_spec, inc_term)],
        ),
    ));
    let comm = construction(&comm_goal, "{\n}", vec![], vec![]);
    let comm_name = citation_name(&comm.content_hash());
    out.push(construction_vector(
        "a lemma",
        &comm_goal,
        &comm,
        accepted(
            vec![],
            vec![],
            vec![function(&comm_name, comm_spec, "{\n}")],
        ),
    ));

    // A program with a loop, specified by a ghost predicate.
    let max_term = "{\n  m := s[0];\n  var i := 1;\n  while i < |s|\n    invariant 1 <= i <= |s|\n    invariant m in s\n    invariant forall j :: 0 <= j < i ==> s[j] <= m\n  {\n    if s[i] > m {\n      m := s[i];\n    }\n    i := i + 1;\n  }\n}";
    let maximum = construction(&max_goal, max_term, vec![], vec![]);
    out.push(construction_vector(
        "a program with a loop",
        &max_goal,
        &maximum,
        accepted(
            vec![Object::Definition(max.clone())],
            vec![],
            vec![
                definition(&mn, max_body),
                function(&citation_name(&maximum.content_hash()), &max_spec, max_term),
            ],
        ),
    ));

    // A program specified by a definition, and one by a definition that cites another.
    let double_term = "{\n  r := x * 2;\n}";
    let doubler = construction(&double_goal, double_term, vec![], vec![]);
    out.push(construction_vector(
        "a program specified by a definition",
        &double_goal,
        &doubler,
        accepted(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(
                    &citation_name(&doubler.content_hash()),
                    &double_spec,
                    double_term,
                ),
            ],
        ),
    ));
    let helper_spec = "lemma(n: nat)\n  ensures n + n == n * 2";
    let helper_goal = goal(helper_spec, &[]);
    let helper_term = format!("{{\n  assert {dn}(n) == n + n;\n}}");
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
        accepted(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(
                    &citation_name(&helper.content_hash()),
                    helper_spec,
                    &helper_term,
                ),
            ],
        ),
    ));
    let doubler_name = citation_name(&doubler.content_hash());
    let quad_term = format!("{{\n  var y := {doubler_name}(x);\n  r := {doubler_name}(y);\n}}");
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
        accepted(
            vec![
                Object::Definition(quad.clone()),
                Object::Definition(double.clone()),
                Object::Construction(doubler.clone()),
                Object::Goal(double_goal.clone()),
            ],
            vec![],
            [definition(&dn, double_body)]
                .into_iter()
                .chain(ready.into_iter().map(|(_, d)| d))
                .chain([function(&quadrupler_name, &quad_spec, &quad_term)])
                .collect(),
        ),
    ));

    // The value of a program at an input.
    let value_term = "{\n  y := 42;\n}";
    let value = construction(&value_goal, value_term, vec![], vec![]);
    out.push(construction_vector(
        "the value of a program at an input",
        &value_goal,
        &value,
        accepted(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(
                    &citation_name(&value.content_hash()),
                    &value_spec,
                    value_term,
                ),
            ],
        ),
    ));

    // A partial program, with its hole filled and open; and a lemma that calls a lemma.
    let add2_spec = "method(x: int) returns (r: int)\n  requires x < 50\n  ensures r == x + 2";
    let add2_goal = goal(add2_spec, &[]);
    let hn = hole_name(&inc_goal.content_hash());
    let add2_term = format!("{{\n  var y := {hn}(x);\n  r := {hn}(y);\n}}");
    let add2 = construction(&add2_goal, &add2_term, vec![inc_goal.clone()], vec![]);
    out.push(construction_vector(
        "a partial program, filled",
        &add2_goal,
        &add2,
        accepted(
            vec![Object::Construction(inc.clone())],
            vec![(inc_goal.content_hash(), inc.content_hash())],
            vec![
                function(&hn, inc_spec, inc_term),
                function(&citation_name(&add2.content_hash()), add2_spec, &add2_term),
            ],
        ),
    ));
    out.push(construction_vector(
        "a partial program, with its hole open",
        &add2_goal,
        &add2,
        accepted(
            vec![],
            vec![],
            vec![
                assumed(&hn, inc_spec),
                function(&citation_name(&add2.content_hash()), add2_spec, &add2_term),
            ],
        ),
    ));
    let comm3_spec = "lemma(a: int, b: int, c: int)\n  ensures a + b + c == c + b + a";
    let comm3_goal = goal(comm3_spec, &[]);
    let comm3_term = format!("{{\n  {comm_name}(a + b, c);\n  {comm_name}(a, b);\n}}");
    let comm3 = construction(&comm3_goal, &comm3_term, vec![], vec![comm.content_hash()]);
    out.push(construction_vector(
        "a lemma that calls a cited lemma",
        &comm3_goal,
        &comm3,
        accepted(
            vec![
                Object::Construction(comm.clone()),
                Object::Goal(comm_goal.clone()),
            ],
            vec![],
            vec![
                function(&comm_name, comm_spec, "{\n}"),
                function(
                    &citation_name(&comm3.content_hash()),
                    comm3_spec,
                    &comm3_term,
                ),
            ],
        ),
    ));
    // A hole filled by a construction that cites one: the cited method comes before the hole's.
    let inc_via_term = format!("{{\n  r := {inc_name}(x);\n}}");
    let inc_via = construction(&inc_goal, &inc_via_term, vec![], vec![inc.content_hash()]);
    out.push(construction_vector(
        "a partial program, filled by one that cites",
        &add2_goal,
        &add2,
        accepted(
            vec![
                Object::Construction(inc_via.clone()),
                Object::Construction(inc.clone()),
                Object::Goal(inc_goal.clone()),
            ],
            vec![(inc_goal.content_hash(), inc_via.content_hash())],
            vec![
                function(&inc_name, inc_spec, inc_term),
                function(&hn, inc_spec, &inc_via_term),
                function(&citation_name(&add2.content_hash()), add2_spec, &add2_term),
            ],
        ),
    ));

    // Well-formed constructions that Dafny rejects.
    let wrong_term = "{\n  r := x;\n}";
    let wrong = construction(&inc_goal, wrong_term, vec![], vec![]);
    out.push(construction_vector(
        "a program that doesn't meet its contract",
        &inc_goal,
        &wrong,
        rejected(
            vec![],
            vec![function(
                &citation_name(&wrong.content_hash()),
                inc_spec,
                wrong_term,
            )],
        ),
    ));
    // A loop with no body assumes its invariants and the negation of its guard.
    let count_spec = "method(n: nat) returns (r: nat)\n  ensures r == n";
    let count_goal = goal(count_spec, &[]);
    let loop_term = "{\n  r := 0;\n  while r < n\n    invariant r <= n\n}";
    let bodiless_loop = construction(&count_goal, loop_term, vec![], vec![]);
    out.push(construction_vector(
        "a program with a loop with no body",
        &count_goal,
        &bodiless_loop,
        rejected(
            vec![],
            vec![function(
                &citation_name(&bodiless_loop.content_hash()),
                count_spec,
                loop_term,
            )],
        ),
    ));
    // A forall statement with no body assumes its ensures clause.
    let false_spec = "lemma()\n  ensures false";
    let false_goal = goal(false_spec, &[]);
    let forall_term = "{\n  forall n: nat\n    ensures false\n}";
    let bodiless_forall = construction(&false_goal, forall_term, vec![], vec![]);
    out.push(construction_vector(
        "a lemma with a forall statement with no body",
        &false_goal,
        &bodiless_forall,
        rejected(
            vec![],
            vec![function(
                &citation_name(&bodiless_forall.content_hash()),
                false_spec,
                forall_term,
            )],
        ),
    ));

    // Compositions that fail.
    out.push(construction_vector(
        "a partial program, filled by a construction for another goal",
        &add2_goal,
        &add2,
        Composition {
            objects: vec![Object::Construction(comm.clone())],
            filling: vec![(inc_goal.content_hash(), comm.content_hash())],
            declarations: None,
            accepted: false,
        },
    ));
    let circular = construction(
        &inc_goal,
        &format!("{{\n  r := {hn}(x);\n}}"),
        vec![inc_goal.clone()],
        vec![],
    );
    out.push(construction_vector(
        "a partial program, filled by one that needs itself",
        &add2_goal,
        &add2,
        Composition {
            objects: vec![Object::Construction(circular.clone())],
            filling: vec![(inc_goal.content_hash(), circular.content_hash())],
            declarations: None,
            accepted: false,
        },
    ));
    out.push(construction_vector(
        "a program whose definition is missing",
        &double_goal,
        &doubler,
        none(),
    ));
    // A goal whose context names a construction where it needs a definition.
    let misnamed_spec = format!("method(x: int) returns (r: int)\n  ensures r == {inc_name}(x)");
    let misnamed_goal = goal(&misnamed_spec, &[inc.content_hash()]);
    let misnamed = construction(&misnamed_goal, "{\n  r := 0;\n}", vec![], vec![]);
    out.push(construction_vector(
        "a goal whose context names a construction",
        &misnamed_goal,
        &misnamed,
        Composition {
            objects: vec![
                Object::Construction(inc.clone()),
                Object::Goal(inc_goal.clone()),
            ],
            filling: vec![],
            declarations: None,
            accepted: false,
        },
    ));
    let other_lang = "dafny@4.10.0";
    let foreign_goal = goal_in(other_lang, inc_spec.as_bytes(), &[]);
    let foreign = construction(&foreign_goal, inc_term, vec![], vec![]);
    let foreign_term = format!(
        "{{\n  r := {}(x);\n}}",
        citation_name(&foreign.content_hash())
    );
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
            objects: vec![Object::Construction(foreign), Object::Goal(foreign_goal)],
            filling: vec![],
            declarations: None,
            accepted: false,
        },
    ));
    let foreign_double = def_in(other_lang, double_body.as_bytes(), &[]);
    let fdn = citation_name(&foreign_double.content_hash());
    let foreign_def_spec = format!("method(x: nat) returns (r: nat)\n  ensures r == {fdn}(x)");
    let foreign_def_goal = goal(&foreign_def_spec, &[foreign_double.content_hash()]);
    let foreign_def = construction(&foreign_def_goal, double_term, vec![], vec![]);
    out.push(construction_vector(
        "a program specified by a definition in another release",
        &foreign_def_goal,
        &foreign_def,
        Composition {
            objects: vec![Object::Definition(foreign_double)],
            filling: vec![],
            declarations: None,
            accepted: false,
        },
    ));

    // Constructions that are not well-formed.
    let comm_hn = hole_name(&comm_goal.content_hash());
    for (name, g, c) in [
        (
            "a term that isn't a block",
            &inc_goal,
            construction(&inc_goal, "r := x + 1;", vec![], vec![]),
        ),
        (
            "a term with the word `assume`",
            &comm_goal,
            construction(&comm_goal, "{\n  assume false;\n}", vec![], vec![]),
        ),
        (
            "a term with the word `expect`",
            &inc_goal,
            construction(
                &inc_goal,
                "{\n  r := x;\n  expect r == x + 1;\n}",
                vec![],
                vec![],
            ),
        ),
        (
            "a term with the word `print`",
            &inc_goal,
            construction(&inc_goal, "{\n  print x;\n  r := x + 1;\n}", vec![], vec![]),
        ),
        (
            "a term with an attribute on an assertion",
            &comm_goal,
            construction(&comm_goal, "{\n  assert {:axiom} false;\n}", vec![], vec![]),
        ),
        (
            "a term with `{:verify false}`",
            &inc_goal,
            construction(
                &inc_goal,
                "{\n  r := x;\n}\n{ :verify false}",
                vec![],
                vec![],
            ),
        ),
        (
            "a term with a loop that may not terminate",
            &inc_goal,
            construction(
                &inc_goal,
                "{\n  r := x + 1;\n  while true\n    decreases *\n  {\n  }\n}",
                vec![],
                vec![],
            ),
        ),
        (
            "a term that includes a file",
            &inc_goal,
            construction(
                &inc_goal,
                "{\n  r := x + 1;\n}\ninclude \"x.dfy\"",
                vec![],
                vec![],
            ),
        ),
        (
            "a term that closes its body early",
            &inc_goal,
            construction(
                &inc_goal,
                "{\n  r := x + 1;\n}\nmodule M {\n}",
                vec![],
                vec![],
            ),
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
                    "{{\n  {}(a, b);\n}}",
                    hole_name(&goal("function(a: int, b: int): bool", &[]).content_hash())
                ),
                vec![goal("function(a: int, b: int): bool", &[])],
                vec![],
            ),
        ),
        (
            "a hole in another release",
            &comm3_goal,
            construction(
                &comm3_goal,
                &format!(
                    "{{\n  {}(a, b);\n}}",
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
            "a construction whose goal begins with `function(`",
            &goal("function(a: int): int", &[]),
            construction(
                &goal("function(a: int): int", &[]),
                "{\n  a\n}",
                vec![],
                vec![],
            ),
        ),
        (
            "a term that refers to a hole of a lemma by a hole of a program",
            &add2_goal,
            construction(
                &add2_goal,
                &format!("{{\n  r := {comm_hn}(x);\n}}"),
                vec![inc_goal.clone()],
                vec![],
            ),
        ),
    ] {
        out.push(construction_vector(name, g, &c, none()));
    }
    // A term may name a definition of its goal's context without citing it in deps.
    let named_term = format!("{{\n  r := x * 2;\n  assert r == {dn}(x);\n}}");
    let named = construction(&double_goal, &named_term, vec![], vec![]);
    out.push(construction_vector(
        "a term that names a definition of its goal's context",
        &double_goal,
        &named,
        accepted(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(
                    &citation_name(&named.content_hash()),
                    &double_spec,
                    &named_term,
                ),
            ],
        ),
    ));

    json!({
        "description": "The Dafny language definition (spec/languages/dafny.md): which goals, definitions and constructions are well-formed, the names of Section 3.5, the module that composition forms (Section 4), and whether Dafny accepts it (Section 5). A vector with `definition` is checked as a definition, and for one with `module`, `objects` holds the definitions it cites and `module` is its own module (Section 4), or null where composition fails; one with `construction` as a construction for `goal`; and otherwise `goal` is checked as a goal. For a valid construction, `objects` holds the cited constructions and definitions and the goals of the constructions, `filling` maps the content hash of each hole's goal to the content hash of the construction that fills it, and `module` is the module that composition with open holes forms (Section 4), or null where composition fails; `open` lists the content hashes of the goals of the holes that `filling` leaves open. Composition without open holes MUST form the same module if `open` is empty, and fail otherwise. `accepted` is whether Dafny 4.11.0 accepts the module (Section 5, relative to the open holes if any are open), as tools/dafny/check_vectors.py checks.",
        "vectors": out,
    })
}
