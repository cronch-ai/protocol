use super::{arr, cite, hex, is_cited, m, t, Json};
use cronch_protocol::bend2::{self, name, Reference, Source};
use cronch_protocol::cbor::Value;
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

/// A `bend2/source` form of `text`, with the links its names call for.
fn source(text: &str) -> Value {
    Source::of_text(text, reference_of)
        .unwrap()
        .to_value(bend2::SOURCE)
}

/// A `bend2/source` form of `text` with `links` as given, in the order given.
fn source_with(text: &str, links: &[Reference]) -> Value {
    m(vec![
        ("type", t(bend2::SOURCE)),
        ("text", t(text)),
        (
            "links",
            arr(links.iter().map(Reference::to_value).collect()),
        ),
    ])
}

fn goal(spec: &str) -> Goal {
    Goal {
        language: bend2::language_hash(),
        spec: source(spec),
    }
}

fn def(body: &str) -> Definition {
    Definition {
        language: bend2::language_hash(),
        body: source(body),
    }
}

fn construction(term: &str) -> Construction {
    Construction { term: source(term) }
}

fn encoded(object: Object) -> String {
    hex(&object.encode())
}

/// Two spaces before each line of `text` that isn't empty.
fn indent(text: &str) -> String {
    text.split('\n')
        .map(|l| {
            if l.is_empty() {
                String::new()
            } else {
                format!("  {l}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The declaration of a definition: `def`, its name, and its body.
fn definition(name: &str, body: &str) -> String {
    let body = body.replace("self", name);
    let (head, rest) = body.split_once('\n').unwrap();
    format!("def {name}{head}:\n{}\n\n", indent(rest))
}

/// The declaration of a goal with a construction: the law, and the def that proves it.
fn proved(name: &str, spec: &str, term: &str) -> String {
    format!(
        "law {name}:\n{}\n\n{}",
        indent(spec),
        definition(name, term)
    )
}

/// The declaration of an open cited goal: the law, and an `@unsafe` def that calls itself.
fn assumed(name: &str, spec: &str) -> String {
    format!(
        "law {name}:\n{}\n\n@unsafe def {name}():\n  {name}()\n\n",
        indent(spec)
    )
}

/// Whether `module` is `import Base` and exactly `declarations`, in some order: the placement
/// order is the crate's and check.py's to agree on.
fn same(module: Option<&String>, declarations: Option<Vec<String>>) -> bool {
    match (module, declarations) {
        (None, None) => true,
        (Some(m), Some(mut ds)) => {
            let Some(mut rest) = m.strip_prefix("import Base\n\n") else {
                return false;
            };
            while !rest.is_empty() {
                let Some(i) = ds.iter().position(|d| rest.starts_with(d.as_str())) else {
                    return false;
                };
                rest = &rest[ds.remove(i).len()..];
            }
            ds.is_empty()
        }
        _ => false,
    }
}

/// A vector of a construction: what composition needs, the declarations of the module it forms
/// (`None` for a composition that fails), and whether Bend accepts that module.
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

fn formed(
    objects: Vec<Object>,
    filling: Vec<(Hash, Hash)>,
    declarations: Vec<String>,
    accepted: bool,
) -> Composition {
    Composition {
        objects,
        filling,
        declarations: Some(declarations),
        accepted,
    }
}

fn goal_vector(name: &str, goal: &Goal) -> Json {
    json!({
        "name": name,
        "goal": encoded(Object::Goal(goal.clone())),
        "valid": bend2::check_goal(goal).is_ok(),
    })
}

fn definition_vector(name: &str, d: &Definition) -> Json {
    json!({
        "name": name,
        "definition": encoded(Object::Definition(d.clone())),
        "valid": bend2::check_definition(d).is_ok(),
    })
}

/// A vector of a valid definition, with the definitions it cites, its own module (`None` for a
/// composition that fails), and whether Bend accepts that module.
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
    let formed = bend2::definition_module(d, &by_hash).ok();
    assert!(same(formed.as_ref(), declarations), "{name}: {formed:?}");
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
    let valid = bend2::check_construction(c).is_ok();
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
    let composed = bend2::module_with_open_goals(c, goal, &objects, &filling).ok();
    let formed = composed.as_ref().map(|m| m.formed.clone());
    assert!(
        same(formed.as_ref(), composition.declarations),
        "{name}: {formed:?}"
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

pub fn vectors() -> Json {
    let language = bend2::language();

    // Laws: one about every natural, one with no parameters.
    let add_zero_spec = "for +x: Nat\n{Nat.add(x, 0n) == x : Nat}";
    let add_zero_goal = goal(add_zero_spec);
    let four_spec = "{Nat.add(2n, 2n) == 4n : Nat}";
    let four_goal = goal(four_spec);

    // A definition that recurses, one that cites it, and a goal that cites the first.
    let double_body = "(n: Nat) -> Nat\nmatch n:\n  case 0n:\n    0n\n  case 1n+p:\n    2n+self(p)";
    let double = def(double_body);
    let dn = name(&double.content_hash());
    let quad_body = format!("(n: Nat) -> Nat\n{dn}({dn}(n))");
    let quad = def(&quad_body);
    let double_spec = format!("for +x: Nat\n{{Nat.add({dn}(x), 0n) == {dn}(x) : Nat}}");
    let double_goal = goal(&double_spec);

    let mut out = vec![
        goal_vector("a law about every natural", &add_zero_goal),
        goal_vector("a law with no parameters", &four_goal),
        goal_vector("a goal that cites a definition", &double_goal),
        goal_vector(
            "a goal with a word that contains an excluded word",
            &goal("for +unsafely: Nat\n{unsafely == unsafely : Nat}"),
        ),
        goal_vector("a goal with a comment", &goal("{0n == 0n : Nat} # zero")),
        goal_vector("a goal with `?`", &goal("{?x == 0n : Nat}")),
        goal_vector(
            "a goal with the word `unsafe`",
            &goal("for unsafe: Nat\n{unsafe == unsafe : Nat}"),
        ),
        goal_vector(
            "a goal with the word `import`",
            &goal("for import: Nat\n{import == import : Nat}"),
        ),
        goal_vector(
            "a goal with the word `self`",
            &goal("for +self: Nat\n{self == self : Nat}"),
        ),
        goal_vector("a goal with a tab", &goal("for +x: Nat\n\t{x == x : Nat}")),
        goal_vector(
            "a goal that ends with a line feed",
            &goal("{0n == 0n : Nat}\n"),
        ),
        goal_vector("an empty spec", &goal("")),
    ];
    let cites_goal = goal(&format!(
        "{{{}(2n) == {}(2n) : Nat}}",
        cite(&add_zero_goal.content_hash()),
        add_zero_goal.content_hash()
    ));
    out.push(goal_vector("a spec that cites a goal", &cites_goal));
    out.push(goal_vector(
        "a goal in another language",
        &Goal {
            language: dafny::language_hash(),
            spec: source(four_spec),
        },
    ));

    // Definitions.
    out.push(definition_module_vector(
        "a definition that recurses",
        &double,
        vec![],
        Some(vec![definition(&dn, double_body)]),
        true,
    ));
    out.push(definition_module_vector(
        "a definition that cites a definition",
        &quad,
        vec![double.clone()],
        Some(vec![
            definition(&dn, double_body),
            definition(&name(&quad.content_hash()), &quad_body),
        ]),
        true,
    ));
    out.push(definition_module_vector(
        "a definition whose cited definition is missing",
        &quad,
        vec![],
        None,
        false,
    ));
    let spin_body = "(n: Nat) -> Nat\nself(n)";
    let spin = def(spin_body);
    out.push(definition_module_vector(
        "a definition that doesn't terminate",
        &spin,
        vec![],
        Some(vec![definition(&name(&spin.content_hash()), spin_body)]),
        false,
    ));
    out.push(definition_vector(
        "a definition with no body",
        &def("(n: Nat) -> Nat"),
    ));
    out.push(definition_vector(
        "a body that doesn't begin with `(`",
        &def("def(n: Nat) -> Nat\nn"),
    ));
    let cites_goal_body = def(&format!(
        "(n: Nat) -> Nat\n{}(n)",
        cite(&add_zero_goal.content_hash())
    ));
    out.push(definition_vector(
        "a body that cites a goal",
        &cites_goal_body,
    ));
    out.push(definition_vector(
        "a definition in another language",
        &Definition {
            language: dafny::language_hash(),
            body: source(double_body),
        },
    ));

    // Constructions.
    let az = cite(&add_zero_goal.content_hash());
    let by_computation = construction("()\n{==}");
    out.push(construction_vector(
        "a proof by computation",
        &four_goal,
        &by_computation,
        formed(
            vec![],
            vec![],
            vec![proved(
                &name(&by_computation.content_hash()),
                four_spec,
                "()\n{==}",
            )],
            true,
        ),
    ));
    let induction_term =
        "(x)\nmatch x:\n  case 0n:\n    {==}\n  case 1n+p:\n    %self(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}\n    {==}";
    let induction = construction(induction_term);
    out.push(construction_vector(
        "a proof by induction",
        &add_zero_goal,
        &induction,
        formed(
            vec![],
            vec![],
            vec![proved(
                &name(&induction.content_hash()),
                add_zero_spec,
                induction_term,
            )],
            true,
        ),
    ));

    // A partial proof whose cited goal is the law of `induction`.
    let partial_term = format!("(x)\n{az}({dn}(x))");
    let partial = construction(&partial_term);
    let pn = name(&partial.content_hash());
    out.push(construction_vector(
        "a partial proof, with its cited goal open: the module of acceptance",
        &double_goal,
        &partial,
        formed(
            vec![
                Object::Goal(add_zero_goal.clone()),
                Object::Definition(double.clone()),
            ],
            vec![],
            vec![
                definition(&dn, double_body),
                assumed(&az, add_zero_spec),
                proved(&pn, &double_spec, &partial_term),
            ],
            true,
        ),
    ));
    out.push(construction_vector(
        "a partial proof, filled",
        &double_goal,
        &partial,
        formed(
            vec![
                Object::Goal(add_zero_goal.clone()),
                Object::Definition(double.clone()),
                Object::Construction(induction.clone()),
            ],
            vec![(add_zero_goal.content_hash(), induction.content_hash())],
            vec![
                definition(&dn, double_body),
                proved(&az, add_zero_spec, induction_term),
                proved(&pn, &double_spec, &partial_term),
            ],
            true,
        ),
    ));
    let wrong_term = "(y)\n{==}";
    let wrong = construction(wrong_term);
    out.push(construction_vector(
        "a partial proof, filled by a construction that doesn't meet the cited goal",
        &double_goal,
        &partial,
        formed(
            vec![
                Object::Goal(add_zero_goal.clone()),
                Object::Definition(double.clone()),
                Object::Construction(wrong.clone()),
            ],
            vec![(add_zero_goal.content_hash(), wrong.content_hash())],
            vec![
                definition(&dn, double_body),
                proved(&az, add_zero_spec, wrong_term),
                proved(&pn, &double_spec, &partial_term),
            ],
            false,
        ),
    ));
    let twice_spec = "for +x: Nat\n{Nat.add(Nat.add(x, 0n), 0n) == x : Nat}";
    let twice_goal = goal(twice_spec);
    let twice_term =
        format!("(x)\n%{az}(x) : {{Nat.add(Nat.add(x, 0n), 0n) == _ : Nat}}\n{az}(Nat.add(x, 0n))");
    let twice = construction(&twice_term);
    out.push(construction_vector(
        "a proof that uses its cited goal twice, open",
        &twice_goal,
        &twice,
        formed(
            vec![Object::Goal(add_zero_goal.clone())],
            vec![],
            vec![
                assumed(&az, add_zero_spec),
                proved(&name(&twice.content_hash()), twice_spec, &twice_term),
            ],
            true,
        ),
    ));
    let false_spec = "for +x: Nat\n{Nat.add(x, 1n) == x : Nat}";
    let false_goal = goal(false_spec);
    let refl = construction("(x)\n{==}");
    out.push(construction_vector(
        "a proof of a false law",
        &false_goal,
        &refl,
        formed(
            vec![],
            vec![],
            vec![proved(&name(&refl.content_hash()), false_spec, "(x)\n{==}")],
            false,
        ),
    ));
    let absurd_spec = "{0n == 1n : Nat}";
    let absurd_goal = goal(absurd_spec);
    let loops = construction("()\nself()");
    out.push(construction_vector(
        "a proof that loops",
        &absurd_goal,
        &loops,
        formed(
            vec![],
            vec![],
            vec![proved(
                &name(&loops.content_hash()),
                absurd_spec,
                "()\nself()",
            )],
            false,
        ),
    ));

    // Compositions that fail.
    let circular = construction(&format!("(x)\n{az}(x)"));
    out.push(construction_vector(
        "a partial proof, filled by one that needs itself",
        &double_goal,
        &partial,
        failing(
            vec![
                Object::Goal(add_zero_goal.clone()),
                Object::Definition(double.clone()),
                Object::Construction(circular.clone()),
            ],
            vec![(add_zero_goal.content_hash(), circular.content_hash())],
        ),
    ));
    out.push(construction_vector(
        "a partial proof whose cited goal is missing",
        &double_goal,
        &partial,
        failing(vec![Object::Definition(double.clone())], vec![]),
    ));
    out.push(construction_vector(
        "a proof whose definition is missing",
        &double_goal,
        &partial,
        failing(vec![Object::Goal(add_zero_goal.clone())], vec![]),
    ));

    // Constructions that are not well-formed.
    let raw = |text: &str, links: &[Reference]| Construction {
        term: source_with(text, links),
    };
    for (name, g, c) in [
        (
            "a term with `?TODO`",
            &add_zero_goal,
            construction("(x)\n?TODO"),
        ),
        (
            "a term whose first line isn't a parameter list",
            &four_goal,
            construction("x\n{==}"),
        ),
        ("a term with no body", &four_goal, construction("()")),
        (
            "a term with a foreign import",
            &four_goal,
            construction("()\nimport \"./e.c\""),
        ),
        (
            "a term whose links lack a goal it cites",
            &double_goal,
            raw(&partial_term, &[Reference::Def(double.content_hash())]),
        ),
        (
            "a term that cites a construction by value",
            &four_goal,
            raw(
                &format!("()\n{}()", name(&by_computation.content_hash())),
                &[Reference::Value(
                    by_computation.content_hash(),
                    four_goal.content_hash(),
                )],
            ),
        ),
        (
            "a term with a name that is not a content hash",
            &four_goal,
            raw("()\nbafyreix()", &[]),
        ),
    ] {
        out.push(construction_vector(name, g, &c, none()));
    }

    json!({
        "description": "The Bend 2 language family (spec/languages/bend2.md). `language` is the encoding of the language of the vectors, whose prelude is the Base library of Bend 2.0.41 (Section 2), and `language_hash` its content hash; `family` and `family_hash` are those of the `bend2` family. A vector with `definition` is checked as a definition, and for one with `module`, `objects` holds the definitions it cites and `module` is its own module (Section 4), or null where composition fails; one with `construction` as a construction checked against `goal`; and otherwise `goal` is checked as a goal. For a valid construction, `objects` holds the objects that composition needs, other than the construction and `goal`, `filling` maps the content hash of each cited goal it fills to the content hash of the construction that fills it, and `module` is the module that composition forms (Section 4), or null where composition fails; `open` lists the content hashes of the cited goals that `filling` leaves open. Composition with a closed filling MUST form the same module if `open` is empty, and fail otherwise. `accepted` is whether Bend 2.0.41 accepts the module (Section 5), relative to the open cited goals, as tools/bend2/check_vectors.py checks.",
        "language": encoded(Object::Language(language)),
        "language_hash": bend2::language_hash().to_string(),
        "family": encoded(Object::LanguageFamily(cronch_protocol::language::bend2())),
        "family_hash": Object::LanguageFamily(cronch_protocol::language::bend2()).content_hash().to_string(),
        "vectors": out,
    })
}
