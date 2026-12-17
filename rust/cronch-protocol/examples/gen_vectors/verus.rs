use super::{arr, cite, hex, is_cited, m, t, Json};
use cronch_protocol::cbor::Value;
use cronch_protocol::verus::{self, name, Reference, Source, MODULE_END, MODULE_START};
use cronch_protocol::{dafny, Construction, Definition, Goal, Hash, Object};
use serde_json::json;
use std::collections::BTreeMap;

/// The reference a name stands for: a cited goal, or a definition.
fn reference_of(h: &Hash) -> Option<Reference> {
    Some(if is_cited(h) {
        Reference::Goal(*h)
    } else {
        Reference::Def(*h)
    })
}

/// A `verus/source` form of `text`, with the links its names call for.
fn source(text: &str) -> Value {
    Source::of_text(text, reference_of)
        .unwrap()
        .to_value(verus::SOURCE)
}

/// A `verus/source` form of `text` with `links` as given, in the order given.
fn source_with(text: &str, links: &[Reference]) -> Value {
    m(vec![
        ("type", t(verus::SOURCE)),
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
        language: verus::language_hash(),
        spec,
    }
}

fn def(body: &str) -> Definition {
    def_of(source(body))
}

fn def_of(body: Value) -> Definition {
    Definition {
        language: verus::language_hash(),
        body,
    }
}

fn construction(term: &str) -> Construction {
    Construction { term: source(term) }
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
}

fn none() -> Composition {
    failing(vec![], vec![])
}

fn failing(objects: Vec<Object>, filling: Vec<(Hash, Hash)>) -> Composition {
    Composition {
        objects,
        filling,
        declarations: None,
    }
}

fn formed(
    objects: Vec<Object>,
    filling: Vec<(Hash, Hash)>,
    declarations: Vec<String>,
) -> Composition {
    Composition {
        objects,
        filling,
        declarations: Some(declarations),
    }
}

fn module(declarations: Vec<String>) -> String {
    String::from(MODULE_START) + &declarations.concat() + MODULE_END
}

fn goal_vector(name: &str, goal: &Goal) -> Json {
    let valid = verus::check_goal(goal).is_ok();
    json!({
        "name": name,
        "goal": encoded(Object::Goal(goal.clone())),
        "valid": valid,
    })
}

fn definition_vector(name: &str, d: &Definition) -> Json {
    let valid = verus::check_definition(d).is_ok();
    json!({
        "name": name,
        "definition": encoded(Object::Definition(d.clone())),
        "valid": valid,
    })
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
    assert_eq!(formed, declarations.map(module), "{name}");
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
    let valid = verus::check_construction(c).is_ok();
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
    let objects: BTreeMap<Hash, Object> = composition
        .objects
        .iter()
        .map(|o| (o.content_hash(), o.clone()))
        .collect();
    let filling: BTreeMap<Hash, Hash> = composition.filling.iter().copied().collect();
    let composed = verus::module_with_open_goals(c, goal, &objects, &filling).ok();
    let formed = composed.as_ref().map(|m| m.formed.clone());
    assert_eq!(formed, composition.declarations.map(module), "{name}");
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
    }
    v
}

/// The declaration of a function: `spec` named `name`, then a line feed and `term`.
fn function(name: &str, spec: &str, term: &str) -> String {
    let (keyword, rest) = split(spec);
    format!("{keyword} {name}{rest}\n{term}\n\n")
}

/// The declaration of an open cited goal: `spec` named `name`, assumed by Verus.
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
    let language = verus::language();
    assert_eq!(
        Object::Language(language.clone()).content_hash(),
        verus::language_hash()
    );

    // A program, and a lemma.
    let inc_spec =
        "fn(x: u64) -> (r: u64)\n    requires\n        x < 100,\n    ensures\n        r == x + 1,";
    let inc_goal = goal(inc_spec);
    let comm_spec = "proof fn(a: int, b: int)\n    ensures\n        a + b == b + a,";
    let comm_goal = goal(comm_spec);

    // A definition, one that cites it, and goals that cite them.
    let double_body = "spec fn(n: nat) -> nat {\n    n * 2\n}";
    let double = def(double_body);
    let dn = name(&double.content_hash());
    let quad_body = format!("spec fn(n: nat) -> nat {{\n    {dn}({dn}(n))\n}}");
    let quad = def(&quad_body);
    let qn = name(&quad.content_hash());
    let double_spec = format!(
        "fn(x: u32) -> (r: u32)\n    requires\n        x < 1000,\n    ensures\n        r == {dn}(x as nat),"
    );
    let double_goal = goal(&double_spec);
    let quad_spec = format!(
        "fn(x: u32) -> (r: u32)\n    requires\n        x < 250,\n    ensures\n        r == {qn}(x as nat),"
    );
    let quad_goal = goal(&quad_spec);
    let value_spec = format!("fn() -> (y: u64)\n    ensures\n        y == {dn}(21),");
    let value_goal = goal(&value_spec);

    let gn_inc = cite(&inc_goal.content_hash());
    let mut out = vec![
        goal_vector("a program's goal", &inc_goal),
        goal_vector("a lemma's goal", &comm_goal),
        goal_vector("a goal that cites a definition", &double_goal),
        goal_vector("a goal for the value of a program", &value_goal),
        goal_vector(
            "a goal with a word that contains an excluded word",
            &goal("proof fn(assumed: bool)\n    ensures\n        assumed || !assumed,"),
        ),
        goal_vector(
            "a goal with a tab",
            &goal("proof fn(a: int)\n\tensures\n\t\ta == a,"),
        ),
        goal_vector(
            "a spec that begins with `spec fn(`",
            &goal("spec fn(a: int) -> int"),
        ),
        goal_vector(
            "a spec with no keyword",
            &goal("(a: int)\n    ensures\n        a == a,"),
        ),
        goal_vector(
            "a spec with a space before its parameters",
            &goal("proof fn (a: int)\n    ensures\n        a == a,"),
        ),
        goal_vector(
            "a spec with generic parameters",
            &goal("proof fn<T>(a: T)\n    ensures\n        a == a,"),
        ),
        goal_vector(
            "a spec with a name",
            &goal("proof fn lemma(a: int)\n    ensures\n        a == a,"),
        ),
        goal_vector(
            "a spec with the word `assume`",
            &goal("proof fn(a: int)\n    ensures\n        assume == a,"),
        ),
        goal_vector(
            "a spec with the word `unsafe`",
            &goal("fn(a: u8)\n    ensures\n        unsafe == a,"),
        ),
        goal_vector(
            "a spec with an attribute",
            &goal("proof fn(a: int)\n    ensures\n        a == a, #[x]"),
        ),
        goal_vector("an empty spec", &goal("")),
        goal_vector(
            "a spec that ends with a line feed",
            &goal("proof fn(a: int)\n    ensures\n        a == a,\n"),
        ),
        goal_vector(
            "a spec that begins with a space",
            &goal(" proof fn(a: int)\n    ensures\n        a == a,"),
        ),
        goal_vector(
            "a spec with CR LF",
            &goal("proof fn(a: int)\r\n    ensures\r\n        a == a,"),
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
            "a spec that cites a goal",
            &goal(&format!(
                "proof fn(a: int)\n    ensures\n        {gn_inc}(a),"
            )),
        ),
        goal_vector(
            "a spec whose `type` is another language's form",
            &goal_of(
                Source::of_text(inc_spec, reference_of)
                    .unwrap()
                    .to_value(dafny::SOURCE),
            ),
        ),
        goal_vector(
            "a goal in another language",
            &Goal {
                language: dafny::language_hash(),
                spec: source(inc_spec),
            },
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
            "a body whose links lack a definition it names",
            &def_of(source_with(&quad_body, &[])),
        ),
        definition_vector(
            "a body that begins with `fn(`",
            &def("fn(n: u64) -> u64 {\n    n\n}"),
        ),
        definition_vector(
            "a body that begins with `proof fn(`",
            &def("proof fn(n: int) {\n}"),
        ),
        definition_vector(
            "a body with an attribute",
            &def("spec fn(n: nat) -> nat {\n    #[x] n\n}"),
        ),
        definition_vector(
            "a body that cites a goal",
            &def(&format!("spec fn(n: nat) -> nat {{\n    {gn_inc}(n)\n}}")),
        ),
        definition_vector(
            "a definition in another language",
            &Definition {
                language: dafny::language_hash(),
                body: source(double_body),
            },
        ),
    ];

    // A complete program, and a complete lemma.
    let inc_term = "{\n    x + 1\n}";
    let inc = construction(inc_term);
    let inc_name = name(&inc.content_hash());
    out.push(construction_vector(
        "a program",
        &inc_goal,
        &inc,
        formed(
            vec![],
            vec![],
            vec![function(&inc_name, inc_spec, inc_term)],
        ),
    ));
    let comm = construction("{\n}");
    let comm_name = name(&comm.content_hash());
    out.push(construction_vector(
        "a lemma",
        &comm_goal,
        &comm,
        formed(
            vec![],
            vec![],
            vec![function(&comm_name, comm_spec, "{\n}")],
        ),
    ));

    // A program specified by a definition, and a lemma that uses one its contract doesn't name.
    let double_term = "{\n    x * 2\n}";
    let doubler = construction(double_term);
    out.push(construction_vector(
        "a program specified by a definition",
        &double_goal,
        &doubler,
        formed(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(&name(&doubler.content_hash()), &double_spec, double_term),
            ],
        ),
    ));
    let helper_spec = "proof fn(n: nat)\n    ensures\n        n + n == n * 2,";
    let helper_goal = goal(helper_spec);
    let helper_term = format!("{{\n    assert({dn}(n) == n + n);\n}}");
    let helper = construction(&helper_term);
    out.push(construction_vector(
        "a lemma that uses a definition its contract doesn't name",
        &helper_goal,
        &helper,
        formed(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(&name(&helper.content_hash()), helper_spec, &helper_term),
            ],
        ),
    ));
    let named_term = format!("{{\n    let r = x * 2;\n    assert(r == {dn}(x as nat));\n    r\n}}");
    let named = construction(&named_term);
    out.push(construction_vector(
        "a term that names a definition its goal's spec names",
        &double_goal,
        &named,
        formed(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(&name(&named.content_hash()), &double_spec, &named_term),
            ],
        ),
    ));

    // A program that calls a cited goal, filled: `quad` needs `double`, and the filled goal
    // needs `double`. Once `double` is placed, the lesser of the two names comes first.
    let gn_double = cite(&double_goal.content_hash());
    let quad_term = format!("{{\n    let y = {gn_double}(x);\n    {gn_double}(y)\n}}");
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
        formed(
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
                    &name(&quadrupler.content_hash()),
                    &quad_spec,
                    &quad_term,
                )])
                .collect(),
        ),
    ));

    // The value of a program at an input.
    let value_term = "{\n    42\n}";
    let value = construction(value_term);
    out.push(construction_vector(
        "the value of a program at an input",
        &value_goal,
        &value,
        formed(
            vec![Object::Definition(double.clone())],
            vec![],
            vec![
                definition(&dn, double_body),
                function(&name(&value.content_hash()), &value_spec, value_term),
            ],
        ),
    ));

    // A partial program, with its cited goal filled and open.
    let add2_spec =
        "fn(x: u64) -> (r: u64)\n    requires\n        x < 50,\n    ensures\n        r == x + 2,";
    let add2_goal = goal(add2_spec);
    let add2_term = format!("{{\n    let y = {gn_inc}(x);\n    {gn_inc}(y)\n}}");
    let add2 = construction(&add2_term);
    let add2_name = name(&add2.content_hash());
    out.push(construction_vector(
        "a partial program, filled",
        &add2_goal,
        &add2,
        formed(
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
        formed(
            vec![Object::Goal(inc_goal.clone())],
            vec![],
            vec![
                assumed(&gn_inc, inc_spec),
                function(&add2_name, add2_spec, &add2_term),
            ],
        ),
    ));
    // The goal it cites, filled by a construction that cites a goal of its own.
    let one_spec = "fn() -> (r: u64)\n    ensures\n        r == 1,";
    let one_goal = goal(one_spec);
    let one = construction("{\n    1\n}");
    let gn_one = cite(&one_goal.content_hash());
    let inc_via_term = format!("{{\n    let one = {gn_one}();\n    x + one\n}}");
    let inc_via = construction(&inc_via_term);
    out.push(construction_vector(
        "a partial program, filled by one that cites a goal, filled too",
        &add2_goal,
        &add2,
        formed(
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
                function(&gn_one, one_spec, "{\n    1\n}"),
                function(&gn_inc, inc_spec, &inc_via_term),
                function(&add2_name, add2_spec, &add2_term),
            ],
        ),
    ));
    out.push(construction_vector(
        "a partial program, filled by one whose own cited goal is open",
        &add2_goal,
        &add2,
        formed(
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
    let comm3_spec =
        "proof fn(a: int, b: int, c: int)\n    ensures\n        a + b + c == c + b + a,";
    let comm3_goal = goal(comm3_spec);
    let gn_comm = cite(&comm_goal.content_hash());
    let comm3_term = format!("{{\n    {gn_comm}(a + b, c);\n    {gn_comm}(a, b);\n}}");
    let comm3 = construction(&comm3_term);
    let comm3_name = name(&comm3.content_hash());
    out.push(construction_vector(
        "a lemma that uses a cited lemma, open",
        &comm3_goal,
        &comm3,
        formed(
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
        formed(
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

    // Compositions that fail.
    let circular = construction(&format!("{{\n    {gn_inc}(x)\n}}"));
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
    let misnamed_spec = format!("fn(x: u64) -> (r: u64)\n    ensures\n        r == {inc_name}(x),");
    let misnamed_goal = goal(&misnamed_spec);
    let misnamed = construction("{\n    0\n}");
    out.push(construction_vector(
        "a spec whose definition is a construction",
        &misnamed_goal,
        &misnamed,
        failing(vec![Object::Construction(inc.clone())], vec![]),
    ));
    let foreign_goal = Goal {
        language: dafny::language_hash(),
        spec: source(inc_spec),
    };
    let cites_foreign = construction(&format!(
        "{{\n    {}(x)\n}}",
        cite(&foreign_goal.content_hash())
    ));
    out.push(construction_vector(
        "a program that cites a goal in another language",
        &inc_goal,
        &cites_foreign,
        failing(vec![Object::Goal(foreign_goal)], vec![]),
    ));
    let foreign_double = Definition {
        language: dafny::language_hash(),
        body: source(double_body),
    };
    let fdn = name(&foreign_double.content_hash());
    let foreign_def_goal = goal(&format!(
        "fn(x: u32) -> (r: u32)\n    requires\n        x < 1000,\n    ensures\n        r == {fdn}(x as nat),"
    ));
    let foreign_def = construction(double_term);
    out.push(construction_vector(
        "a program specified by a definition in another language",
        &foreign_def_goal,
        &foreign_def,
        failing(vec![Object::Definition(foreign_double)], vec![]),
    ));
    let bad_cited = goal("spec fn(a: int, b: int) -> bool");
    let cites_bad = construction(&format!(
        "{{\n    {}(a, b);\n}}",
        cite(&bad_cited.content_hash())
    ));
    out.push(construction_vector(
        "a term that cites a goal that isn't well-formed",
        &comm_goal,
        &cites_bad,
        failing(vec![Object::Goal(bad_cited)], vec![]),
    ));
    out.push(construction_vector(
        "a construction checked against a goal that begins with `spec fn(`",
        &goal("spec fn(a: int) -> int"),
        &construction("{\n    a\n}"),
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
            construction("x + 1"),
        ),
        (
            "a term with the word `assume`",
            &comm_goal,
            construction("{\n    assume(false);\n}"),
        ),
        (
            "a term with the word `admit`",
            &comm_goal,
            construction("{\n    admit();\n}"),
        ),
        (
            "a term with an attribute",
            &inc_goal,
            construction("{\n    #[allow(unused)]\n    x + 1\n}"),
        ),
        (
            "a term that includes a file",
            &inc_goal,
            construction("{\n    include!(\"x\")\n}"),
        ),
        (
            "a term that closes its body early",
            &inc_goal,
            construction("{\n    x + 1\n}\nmod m {\n}"),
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
            "a term that cites a construction by value",
            &inc_goal,
            raw(
                &format!("{{\n    {inc_name}(x)\n}}"),
                &[Reference::Value(
                    inc.content_hash(),
                    inc_goal.content_hash(),
                )],
            ),
        ),
    ] {
        out.push(construction_vector(name, g, &c, none()));
    }

    json!({
        "description": "The Verus language family (spec/languages/verus.md). `language` is the encoding of the language of the vectors (Section 2), and `language_hash` its content hash; `family` and `family_hash` are those of the `verus` family. A vector with `definition` is checked as a definition, and for one with `module`, `objects` holds the definitions it cites and `module` is its own module (Section 4), or null where composition fails; one with `construction` as a construction checked against `goal`; and otherwise `goal` is checked as a goal. For a valid construction, `objects` holds the objects that composition needs, other than the construction and `goal`, `filling` maps the content hash of each cited goal it fills to the content hash of the construction that fills it, and `module` is the module that composition forms (Section 4), or null where composition fails; `open` lists the content hashes of the cited goals that `filling` leaves open. Composition with a closed filling MUST form the same module if `open` is empty, and fail otherwise. Each module was verified by Verus 0.2026.11.02.8bf68ee.",
        "language": encoded(Object::Language(language)),
        "language_hash": verus::language_hash().to_string(),
        "family": encoded(Object::LanguageFamily(cronch_protocol::language::verus())),
        "family_hash": Object::LanguageFamily(cronch_protocol::language::verus()).content_hash().to_string(),
        "vectors": out,
    })
}
