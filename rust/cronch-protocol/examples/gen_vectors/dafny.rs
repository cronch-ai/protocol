use super::{arr, hex, m, t, Json};
use cronch_protocol::cbor::Value;
use cronch_protocol::dafny::{self, def_name, goal_name, Reference, Source};
use cronch_protocol::{verus, Construction, Definition, Goal, Hash, Object};
use serde_json::json;
use std::collections::BTreeMap;

/// A `dafny/source` form of `text`, with the links its names call for.
fn source(text: &str) -> Value {
    Source::of_text(text).unwrap().to_value(dafny::SOURCE)
}

/// A `dafny/source` form of `text` with `links` as given, in the order given.
fn source_with(text: &str, links: &[Reference]) -> Value {
    m(vec![
        ("type", t(dafny::SOURCE)),
        ("text", t(text)),
        (
            "links",
            arr(links.iter().map(Reference::to_value).collect()),
        ),
    ])
}

fn goal(spec: &str) -> Goal {
    goal_of(source(spec))
}

fn goal_of(spec: Value) -> Goal {
    Goal {
        language: dafny::language_hash(),
        spec,
    }
}

fn def(body: &str) -> Definition {
    def_of(source(body))
}

fn def_of(body: Value) -> Definition {
    Definition {
        language: dafny::language_hash(),
        body,
    }
}

fn construction(term: &str) -> Construction {
    Construction { term: source(term) }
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
    failing(vec![], vec![])
}

fn failing(objects: Vec<Object>, filling: Vec<(Hash, Hash)>) -> Composition {
    Composition {
        objects,
        filling,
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

fn rejected(
    objects: Vec<Object>,
    filling: Vec<(Hash, Hash)>,
    declarations: Vec<String>,
) -> Composition {
    Composition {
        objects,
        filling,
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
        v["goal_name"] = json!(goal_name(&goal.content_hash()));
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
        v["def_name"] = json!(def_name(&d.content_hash()));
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
    let valid = dafny::check_construction(c).is_ok();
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
    v["def_name"] = json!(def_name(&c.content_hash()));
    let objects: BTreeMap<Hash, Object> = composition
        .objects
        .iter()
        .map(|o| (o.content_hash(), o.clone()))
        .collect();
    let filling: BTreeMap<Hash, Hash> = composition.filling.iter().copied().collect();
    let composed = dafny::module_with_open_goals(c, goal, &objects, &filling).ok();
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

/// The declaration of an open cited goal: `spec` named `name`, with no body, assumed by Dafny.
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
    let language = dafny::language();
    assert_eq!(
        Object::Language(language.clone()).content_hash(),
        dafny::language_hash()
    );

    // A program, and a lemma.
    let inc_spec = "method(x: int) returns (r: int)\n  requires x < 100\n  ensures r == x + 1";
    let inc_goal = goal(inc_spec);
    let comm_spec = "lemma(a: int, b: int)\n  ensures a + b == b + a";
    let comm_goal = goal(comm_spec);

    // A definition, one that cites it, and goals that cite them.
    let double_body = "function(n: nat): nat {\n  n * 2\n}";
    let double = def(double_body);
    let dn = def_name(&double.content_hash());
    let quad_body = format!("function(n: nat): nat {{\n  {dn}({dn}(n))\n}}");
    let quad = def(&quad_body);
    let qn = def_name(&quad.content_hash());
    let double_spec = format!("method(x: nat) returns (r: nat)\n  ensures r == {dn}(x)");
    let double_goal = goal(&double_spec);
    let quad_spec = format!("method(x: nat) returns (r: nat)\n  ensures r == {qn}(x)");
    let quad_goal = goal(&quad_spec);
    let value_spec = format!("method() returns (y: nat)\n  ensures y == {dn}(21)");
    let value_goal = goal(&value_spec);

    // The largest element of a sequence: a ghost predicate, and a program specified by it.
    let max_body =
        "ghost predicate(s: seq<int>, m: int) {\n  m in s && forall i :: 0 <= i < |s| ==> s[i] <= m\n}";
    let max = def(max_body);
    let mn = def_name(&max.content_hash());
    let max_spec =
        format!("method(s: seq<int>) returns (m: int)\n  requires |s| > 0\n  ensures {mn}(s, m)");
    let max_goal = goal(&max_spec);

    let gn_inc = goal_name(&inc_goal.content_hash());
    let mut out = vec![
        goal_vector("a program's goal", &inc_goal),
        goal_vector("a lemma's goal", &comm_goal),
        goal_vector("a goal that cites a definition", &double_goal),
        goal_vector("a goal for the value of a program", &value_goal),
        goal_vector("a goal that cites a ghost predicate", &max_goal),
        goal_vector(
            "a goal with a word that contains an excluded word",
            &goal("lemma(assumed: bool)\n  ensures assumed || !assumed"),
        ),
        goal_vector(
            "a goal with a tab",
            &goal("lemma(a: int)\n\tensures a == a"),
        ),
        goal_vector(
            "a goal with a set display",
            &goal("lemma(a: int)\n  ensures a in {a, 1}"),
        ),
        goal_vector(
            "a goal whose decreases clause is a product",
            &goal("lemma(a: nat, b: nat)\n  decreases a * b"),
        ),
        goal_vector(
            "a spec that begins with `function(`",
            &goal("function(a: int): int"),
        ),
        goal_vector(
            "a spec with no keyword",
            &goal("(a: int)\n  ensures a == a"),
        ),
        goal_vector(
            "a spec with a space before its parameters",
            &goal("lemma (a: int)\n  ensures a == a"),
        ),
        goal_vector(
            "a spec with type parameters",
            &goal("lemma<T>(a: T)\n  ensures a == a"),
        ),
        goal_vector(
            "a spec with a name",
            &goal("lemma L(a: int)\n  ensures a == a"),
        ),
        goal_vector(
            "a spec of a ghost method",
            &goal("ghost method(a: int)\n  ensures a == a"),
        ),
        goal_vector(
            "a spec with the word `assume`",
            &goal("lemma(a: int)\n  ensures assume == a"),
        ),
        goal_vector(
            "a spec with the word `expect`",
            &goal("method(a: int)\n  ensures expect == a"),
        ),
        goal_vector(
            "a spec with an attribute",
            &goal("lemma {:axiom}(a: int)\n  ensures a == a"),
        ),
        goal_vector(
            "a spec with an attribute after a space",
            &goal("lemma(a: int)\n  ensures { :verify false} a == a"),
        ),
        goal_vector(
            "a spec with an attribute after a line feed",
            &goal("lemma(a: int)\n  ensures {\n:axiom} a == a"),
        ),
        goal_vector(
            "a spec with an `@` attribute",
            &goal("lemma(a: int)\n  ensures a == a\n@Axiom"),
        ),
        goal_vector(
            "a spec with a line comment",
            &goal("lemma(a: int)\n  ensures a == a // x"),
        ),
        goal_vector(
            "a spec with a block comment",
            &goal("lemma(a: int)\n  ensures a == a /* x */"),
        ),
        goal_vector(
            "a spec with `decreases *`",
            &goal("method(n: nat)\n  decreases *"),
        ),
        goal_vector(
            "a spec with `decreases*`",
            &goal("method(n: nat)\n  decreases*"),
        ),
        goal_vector(
            "a spec with `modifies`",
            &goal("method(a: array<int>)\n  modifies a"),
        ),
        goal_vector("an empty spec", &goal("")),
        goal_vector(
            "a spec that ends with a line feed",
            &goal("lemma(a: int)\n  ensures a == a\n"),
        ),
        goal_vector(
            "a spec that begins with a space",
            &goal(" lemma(a: int)\n  ensures a == a"),
        ),
        goal_vector(
            "a spec with CR LF",
            &goal("lemma(a: int)\r\n  ensures a == a"),
        ),
        goal_vector(
            "a spec whose links lack a definition it names",
            &goal_of(source_with(&double_spec, &[])),
        ),
        goal_vector(
            "links with a definition the spec doesn't name",
            &goal_of(source_with(
                inc_spec,
                &[Reference::Def(double.content_hash())],
            )),
        ),
        goal_vector(
            "a spec that names a definition by a `goal` reference",
            &goal_of(source_with(
                &double_spec,
                &[Reference::Goal(double.content_hash())],
            )),
        ),
        goal_vector(
            "a spec that cites a goal",
            &goal(&format!("lemma(a: int)\n  ensures {gn_inc}(a) == a")),
        ),
        goal_vector(
            "a spec whose `type` is another language's form",
            &goal_of(Source::of_text(inc_spec).unwrap().to_value(verus::SOURCE)),
        ),
        goal_vector(
            "a spec without `links`",
            &goal_of(m(vec![("type", t(dafny::SOURCE)), ("text", t(inc_spec))])),
        ),
        goal_vector(
            "a goal in another language",
            &Goal {
                language: verus::language_hash(),
                spec: source(inc_spec),
            },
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
    let bodiless = def(bodiless_body);
    out.extend([
        definition_module_vector(
            "a definition with no body",
            &bodiless,
            vec![],
            Some(vec![definition(
                &def_name(&bodiless.content_hash()),
                bodiless_body,
            )]),
            false,
        ),
        definition_vector(
            "a body whose links lack a definition it names",
            &def_of(source_with(&quad_body, &[])),
        ),
        definition_vector(
            "a body that begins with `method(`",
            &def("method(n: int) returns (r: int) {\n  r := n;\n}"),
        ),
        definition_vector(
            "a body that begins with `lemma(`",
            &def("lemma(n: int) {\n}"),
        ),
        definition_vector(
            "a body with an attribute",
            &def("function(n: nat): nat {\n  {:x} n\n}"),
        ),
        definition_vector(
            "a body with a name",
            &def("function F(n: nat): nat {\n  n\n}"),
        ),
        definition_vector(
            "a body that cites a goal",
            &def(&format!("function(n: nat): nat {{\n  {gn_inc}(n)\n}}")),
        ),
        definition_vector(
            "a definition in another language",
            &Definition {
                language: verus::language_hash(),
                body: source(double_body),
            },
        ),
    ]);

    // A complete program, and a complete lemma.
    let inc_term = "{\n  r := x + 1;\n}";
    let inc = construction(inc_term);
    let inc_name = def_name(&inc.content_hash());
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
    let comm = construction("{\n}");
    let comm_name = def_name(&comm.content_hash());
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

    // A program with a loop, specified by a ghost predicate: the example of the spec's composition.
    let max_term = "{\n  m := s[0];\n  var i := 1;\n  while i < |s|\n    invariant 1 <= i <= |s|\n    invariant m in s\n    invariant forall j :: 0 <= j < i ==> s[j] <= m\n  {\n    if s[i] > m {\n      m := s[i];\n    }\n    i := i + 1;\n  }\n}";
    let maximum = construction(max_term);
    out.push(construction_vector(
        "a program with a loop",
        &max_goal,
        &maximum,
        accepted(
            vec![Object::Definition(max.clone())],
            vec![],
            vec![
                definition(&mn, max_body),
                function(&def_name(&maximum.content_hash()), &max_spec, max_term),
            ],
        ),
    ));

    // A program specified by a definition, and a lemma that uses one its contract doesn't name.
    let double_term = "{\n  r := x * 2;\n}";
    let doubler = construction(double_term);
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
                    &def_name(&doubler.content_hash()),
                    &double_spec,
                    double_term,
                ),
            ],
        ),
    ));
    let helper_spec = "lemma(n: nat)\n  ensures n + n == n * 2";
    let helper_goal = goal(helper_spec);
    let helper_term = format!("{{\n  assert {dn}(n) == n + n;\n}}");
    let helper = construction(&helper_term);
    out.push(construction_vector(
        "a lemma that uses a definition its contract doesn't name",
        &helper_goal,
        &helper,
        accepted(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(&def_name(&helper.content_hash()), helper_spec, &helper_term),
            ],
        ),
    ));
    let named_term = format!("{{\n  r := x * 2;\n  assert r == {dn}(x);\n}}");
    let named = construction(&named_term);
    out.push(construction_vector(
        "a term that names a definition its goal's spec names",
        &double_goal,
        &named,
        accepted(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(&def_name(&named.content_hash()), &double_spec, &named_term),
            ],
        ),
    ));

    // A program that calls a cited goal, filled: `quad` needs `double`, and the filled goal
    // needs `double`. Once `double` is placed, the lesser of the two names comes first.
    let gn_double = goal_name(&double_goal.content_hash());
    let quad_term = format!("{{\n  var y := {gn_double}(x);\n  r := {gn_double}(y);\n}}");
    let quadrupler = construction(&quad_term);
    let mut ready = vec![
        (qn.clone(), definition(&qn, &quad_body)),
        (
            gn_double.clone(),
            function(&gn_double, &double_spec, double_term),
        ),
    ];
    ready.sort();
    out.push(construction_vector(
        "a program that calls a cited goal, filled",
        &quad_goal,
        &quadrupler,
        accepted(
            vec![
                Object::Definition(quad.clone()),
                Object::Definition(double.clone()),
                Object::Goal(double_goal.clone()),
                Object::Construction(doubler.clone()),
            ],
            vec![(double_goal.content_hash(), doubler.content_hash())],
            [definition(&dn, double_body)]
                .into_iter()
                .chain(ready.into_iter().map(|(_, d)| d))
                .chain([function(
                    &def_name(&quadrupler.content_hash()),
                    &quad_spec,
                    &quad_term,
                )])
                .collect(),
        ),
    ));

    // The value of a program at an input.
    let value_term = "{\n  y := 42;\n}";
    let value = construction(value_term);
    out.push(construction_vector(
        "the value of a program at an input",
        &value_goal,
        &value,
        accepted(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(&def_name(&value.content_hash()), &value_spec, value_term),
            ],
        ),
    ));

    // A partial program, with its cited goal filled and open.
    let add2_spec = "method(x: int) returns (r: int)\n  requires x < 50\n  ensures r == x + 2";
    let add2_goal = goal(add2_spec);
    let add2_term = format!("{{\n  var y := {gn_inc}(x);\n  r := {gn_inc}(y);\n}}");
    let add2 = construction(&add2_term);
    let add2_name = def_name(&add2.content_hash());
    out.push(construction_vector(
        "a partial program, filled",
        &add2_goal,
        &add2,
        accepted(
            vec![
                Object::Goal(inc_goal.clone()),
                Object::Construction(inc.clone()),
            ],
            vec![(inc_goal.content_hash(), inc.content_hash())],
            vec![
                function(&gn_inc, inc_spec, inc_term),
                function(&add2_name, add2_spec, &add2_term),
            ],
        ),
    ));
    out.push(construction_vector(
        "a partial program, with its cited goal open: the module of acceptance",
        &add2_goal,
        &add2,
        accepted(
            vec![Object::Goal(inc_goal.clone())],
            vec![],
            vec![
                assumed(&gn_inc, inc_spec),
                function(&add2_name, add2_spec, &add2_term),
            ],
        ),
    ));
    // The goal it cites, filled by a construction that cites a goal of its own, filled too.
    let one_spec = "method() returns (r: int)\n  ensures r == 1";
    let one_goal = goal(one_spec);
    let one = construction("{\n  r := 1;\n}");
    let gn_one = goal_name(&one_goal.content_hash());
    let inc_via_term = format!("{{\n  var one := {gn_one}();\n  r := x + one;\n}}");
    let inc_via = construction(&inc_via_term);
    out.push(construction_vector(
        "a partial program, filled by one that cites a goal, filled too",
        &add2_goal,
        &add2,
        accepted(
            vec![
                Object::Goal(inc_goal.clone()),
                Object::Construction(inc_via.clone()),
                Object::Goal(one_goal.clone()),
                Object::Construction(one.clone()),
            ],
            vec![
                (inc_goal.content_hash(), inc_via.content_hash()),
                (one_goal.content_hash(), one.content_hash()),
            ],
            vec![
                function(&gn_one, one_spec, "{\n  r := 1;\n}"),
                function(&gn_inc, inc_spec, &inc_via_term),
                function(&add2_name, add2_spec, &add2_term),
            ],
        ),
    ));
    out.push(construction_vector(
        "a partial program, filled by one whose own cited goal is open",
        &add2_goal,
        &add2,
        accepted(
            vec![
                Object::Goal(inc_goal.clone()),
                Object::Construction(inc_via.clone()),
                Object::Goal(one_goal.clone()),
            ],
            vec![(inc_goal.content_hash(), inc_via.content_hash())],
            vec![
                assumed(&gn_one, one_spec),
                function(&gn_inc, inc_spec, &inc_via_term),
                function(&add2_name, add2_spec, &add2_term),
            ],
        ),
    ));

    // A lemma that uses a cited lemma, open and filled.
    let comm3_spec = "lemma(a: int, b: int, c: int)\n  ensures a + b + c == c + b + a";
    let comm3_goal = goal(comm3_spec);
    let gn_comm = goal_name(&comm_goal.content_hash());
    let comm3_term = format!("{{\n  {gn_comm}(a + b, c);\n  {gn_comm}(a, b);\n}}");
    let comm3 = construction(&comm3_term);
    let comm3_name = def_name(&comm3.content_hash());
    out.push(construction_vector(
        "a lemma that uses a cited lemma, open",
        &comm3_goal,
        &comm3,
        accepted(
            vec![Object::Goal(comm_goal.clone())],
            vec![],
            vec![
                assumed(&gn_comm, comm_spec),
                function(&comm3_name, comm3_spec, &comm3_term),
            ],
        ),
    ));
    out.push(construction_vector(
        "a lemma that uses a cited lemma, filled",
        &comm3_goal,
        &comm3,
        accepted(
            vec![
                Object::Goal(comm_goal.clone()),
                Object::Construction(comm.clone()),
            ],
            vec![(comm_goal.content_hash(), comm.content_hash())],
            vec![
                function(&gn_comm, comm_spec, "{\n}"),
                function(&comm3_name, comm3_spec, &comm3_term),
            ],
        ),
    ));

    // Well-formed constructions that Dafny rejects.
    let wrong_term = "{\n  r := x;\n}";
    let wrong = construction(wrong_term);
    out.push(construction_vector(
        "a program that doesn't meet its contract",
        &inc_goal,
        &wrong,
        rejected(
            vec![],
            vec![],
            vec![function(
                &def_name(&wrong.content_hash()),
                inc_spec,
                wrong_term,
            )],
        ),
    ));
    // A loop with no body assumes its invariants and the negation of its guard.
    let count_spec = "method(n: nat) returns (r: nat)\n  ensures r == n";
    let count_goal = goal(count_spec);
    let loop_term = "{\n  r := 0;\n  while r < n\n    invariant r <= n\n}";
    let bodiless_loop = construction(loop_term);
    out.push(construction_vector(
        "a program with a loop with no body",
        &count_goal,
        &bodiless_loop,
        rejected(
            vec![],
            vec![],
            vec![function(
                &def_name(&bodiless_loop.content_hash()),
                count_spec,
                loop_term,
            )],
        ),
    ));
    // A forall statement with no body assumes its ensures clause.
    let false_spec = "lemma()\n  ensures false";
    let false_goal = goal(false_spec);
    let forall_term = "{\n  forall n: nat\n    ensures false\n}";
    let bodiless_forall = construction(forall_term);
    out.push(construction_vector(
        "a lemma with a forall statement with no body",
        &false_goal,
        &bodiless_forall,
        rejected(
            vec![],
            vec![],
            vec![function(
                &def_name(&bodiless_forall.content_hash()),
                false_spec,
                forall_term,
            )],
        ),
    ));
    // A construction is checked against the goal it fills: a lemma's term doesn't make a program.
    out.push(construction_vector(
        "a partial program, filled by a construction that doesn't meet the cited goal",
        &add2_goal,
        &add2,
        rejected(
            vec![
                Object::Goal(inc_goal.clone()),
                Object::Construction(comm.clone()),
            ],
            vec![(inc_goal.content_hash(), comm.content_hash())],
            vec![
                function(&gn_inc, inc_spec, "{\n}"),
                function(&add2_name, add2_spec, &add2_term),
            ],
        ),
    ));
    let gn_comm_term = format!("{{\n  r := {gn_comm}(x);\n}}");
    let calls_lemma = construction(&gn_comm_term);
    out.push(construction_vector(
        "a program that calls a cited lemma as a method",
        &inc_goal,
        &calls_lemma,
        rejected(
            vec![Object::Goal(comm_goal.clone())],
            vec![],
            vec![
                assumed(&gn_comm, comm_spec),
                function(
                    &def_name(&calls_lemma.content_hash()),
                    inc_spec,
                    &gn_comm_term,
                ),
            ],
        ),
    ));

    // Compositions that fail.
    let circular = construction(&format!("{{\n  r := {gn_inc}(x);\n}}"));
    out.push(construction_vector(
        "a partial program, filled by one that needs itself",
        &add2_goal,
        &add2,
        failing(
            vec![
                Object::Goal(inc_goal.clone()),
                Object::Construction(circular.clone()),
            ],
            vec![(inc_goal.content_hash(), circular.content_hash())],
        ),
    ));
    out.push(construction_vector(
        "a program whose definition is missing",
        &double_goal,
        &doubler,
        none(),
    ));
    out.push(construction_vector(
        "a partial program whose cited goal is missing",
        &add2_goal,
        &add2,
        none(),
    ));
    // A spec whose `def` reference names a construction.
    let misnamed_spec = format!("method(x: int) returns (r: int)\n  ensures r == {inc_name}(x)");
    let misnamed_goal = goal(&misnamed_spec);
    let misnamed = construction("{\n  r := 0;\n}");
    out.push(construction_vector(
        "a spec whose definition is a construction",
        &misnamed_goal,
        &misnamed,
        failing(vec![Object::Construction(inc.clone())], vec![]),
    ));
    let foreign_goal = Goal {
        language: verus::language_hash(),
        spec: source(inc_spec),
    };
    let cites_foreign = construction(&format!(
        "{{\n  r := {}(x);\n}}",
        goal_name(&foreign_goal.content_hash())
    ));
    out.push(construction_vector(
        "a program that cites a goal in another language",
        &inc_goal,
        &cites_foreign,
        failing(vec![Object::Goal(foreign_goal)], vec![]),
    ));
    let foreign_double = Definition {
        language: verus::language_hash(),
        body: source(double_body),
    };
    let fdn = def_name(&foreign_double.content_hash());
    let foreign_def_goal = goal(&format!(
        "method(x: nat) returns (r: nat)\n  ensures r == {fdn}(x)"
    ));
    let foreign_def = construction(double_term);
    out.push(construction_vector(
        "a program specified by a definition in another language",
        &foreign_def_goal,
        &foreign_def,
        failing(vec![Object::Definition(foreign_double)], vec![]),
    ));
    let bad_cited = goal("function(a: int, b: int): bool");
    let cites_bad = construction(&format!(
        "{{\n  {}(a, b);\n}}",
        goal_name(&bad_cited.content_hash())
    ));
    out.push(construction_vector(
        "a term that cites a goal that isn't well-formed",
        &comm_goal,
        &cites_bad,
        failing(vec![Object::Goal(bad_cited)], vec![]),
    ));
    let function_goal = goal("function(a: int): int");
    out.push(construction_vector(
        "a construction checked against a goal that begins with `function(`",
        &function_goal,
        &construction("{\n  a\n}"),
        none(),
    ));

    // Constructions that are not well-formed.
    let raw = |text: &str, links: &[Reference]| Construction {
        term: source_with(text, links),
    };
    let both = {
        let mut both = [
            Reference::Goal(inc_goal.content_hash()),
            Reference::Goal(comm_goal.content_hash()),
        ];
        both.sort_by_key(|r| cronch_protocol::cbor::encode(&r.to_value()));
        both
    };
    for (name, g, c) in [
        (
            "a term that isn't a block",
            &inc_goal,
            construction("r := x + 1;"),
        ),
        (
            "a term with the word `assume`",
            &comm_goal,
            construction("{\n  assume false;\n}"),
        ),
        (
            "a term with the word `expect`",
            &inc_goal,
            construction("{\n  r := x;\n  expect r == x + 1;\n}"),
        ),
        (
            "a term with the word `print`",
            &inc_goal,
            construction("{\n  print x;\n  r := x + 1;\n}"),
        ),
        (
            "a term with an attribute on an assertion",
            &comm_goal,
            construction("{\n  assert {:axiom} false;\n}"),
        ),
        (
            "a term with `{:verify false}`",
            &inc_goal,
            construction("{\n  r := x;\n}\n{ :verify false}"),
        ),
        (
            "a term with a loop that may not terminate",
            &inc_goal,
            construction("{\n  r := x + 1;\n  while true\n    decreases *\n  {\n  }\n}"),
        ),
        (
            "a term that includes a file",
            &inc_goal,
            construction("{\n  r := x + 1;\n}\ninclude \"x.dfy\""),
        ),
        (
            "a term that closes its body early",
            &inc_goal,
            construction("{\n  r := x + 1;\n}\nmodule M {\n}"),
        ),
        (
            "a term whose links lack a goal it cites",
            &add2_goal,
            raw(&add2_term, &[]),
        ),
        (
            "links with a goal the term doesn't cite",
            &add2_goal,
            raw(&add2_term, &both),
        ),
        (
            "links in descending order",
            &add2_goal,
            raw(&add2_term, &[both[1], both[0]]),
        ),
        (
            "links with a reference repeated",
            &add2_goal,
            raw(
                &add2_term,
                &[
                    Reference::Goal(inc_goal.content_hash()),
                    Reference::Goal(inc_goal.content_hash()),
                ],
            ),
        ),
        (
            "a term that cites a construction by value",
            &inc_goal,
            raw(
                &format!("{{\n  r := {inc_name}(x);\n}}"),
                &[Reference::Value(
                    inc.content_hash(),
                    inc_goal.content_hash(),
                )],
            ),
        ),
        (
            "a term with a name that is not a content hash",
            &inc_goal,
            raw("{\n  r := bafyreix(x);\n}", &[]),
        ),
    ] {
        out.push(construction_vector(name, g, &c, none()));
    }

    json!({
        "description": "The Dafny language definition (spec/languages/dafny.md). `language` is the encoding of the `dafny` language (Section 2), and `language_hash` its content hash. A vector with `definition` is checked as a definition, and for one with `module`, `objects` holds the definitions it cites and `module` is its own module (Section 4), or null where composition fails; one with `construction` as a construction checked against `goal`; and otherwise `goal` is checked as a goal. `goal_name` and `def_name` are the names of Section 3.5 of a valid goal, definition or construction. For a valid construction, `objects` holds the objects that composition needs, other than the construction and `goal`, `filling` maps the content hash of each cited goal it fills to the content hash of the construction that fills it, and `module` is the module that composition forms (Section 4), or null where composition fails; `open` lists the content hashes of the cited goals that `filling` leaves open. Composition with a closed filling MUST form the same module if `open` is empty, and fail otherwise. `accepted` is whether Dafny 4.11.0 accepts the module (Section 5), assuming the open cited goals, as tools/dafny/check_vectors.py checks.",
        "language": encoded(Object::Language(language)),
        "language_hash": dafny::language_hash().to_string(),
        "vectors": out,
    })
}
