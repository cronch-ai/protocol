//! The vectors of the family with facts (spec/languages/lean4-facts.md).

use super::*;
use cronch_protocol::lean4::fields::Holds;
use cronch_protocol::lean4::kernel::{Fact, Facts};

/// `inductive Nope : Prop` as 4.38.0-rc2 exports it, with fields that no release has besides, and
/// lines after its own.
fn nope(version: &str, stated: &str, before: &str, after: &str) -> String {
    let lines = [
        &format!(
            r#"{{"meta":{{"exporter":{{"name":"lean4export","version":"{version}"}},"format":{{"version":"{version}"}},"lean":{{"githash":"{}","version":"{}"}}}}}}"#,
            RELEASE_3.1, RELEASE_3.0
        ),
        r#"{"in":1,"str":{"pre":0,"str":"Nope"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"rec"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":4,"str":{"pre":0,"str":"motive"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"t"}}"#,
        r#"{"in":6,"str":{"pre":0,"str":"later"}}"#,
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
        before,
        &format!(
            r#"{{"inductive":{{"ctors":[],"recs":[{{"all":[1],"isUnsafe":false,"k":false,"levelParams":[3],"name":2,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":8}}],"types":[{{"all":[1],"ctors":[],{stated}"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}}]}}}}"#
        ),
        after,
    ];
    let lines: Vec<&str> = lines.into_iter().filter(|l| !l.is_empty()).collect();
    lines.join("\n")
}

fn holds(kind: &str) -> Holds {
    match kind {
        "Nat" => Holds::Nat,
        "Name" => Holds::Name,
        "Level" => Holds::Level,
        "Expr" => Holds::Expr,
        _ => panic!("{kind}"),
    }
}

/// The vector of an export, translated with `with` and with `fields` as well as Appendix A's.
fn export(name: &str, text: &str, fields: &[(&str, &str)], refused: bool) -> Json {
    let known = fields
        .iter()
        .map(|(f, k)| ((*f).to_string(), holds(k)))
        .collect();
    let made = Export::parse_with(text, known)
        .and_then(|x| translate::translate_language(&x, &built(BUILTINS_3).1.refs));
    assert_eq!(made.is_err(), refused, "{name}: {:?}", made.err());
    let mut v = json!({
        "name": format!("facts: {name}"),
        "export": text,
        "with": BUILTINS_3,
        "refused": refused,
    });
    if !fields.is_empty() {
        let fields: serde_json::Map<_, _> = fields
            .iter()
            .map(|(f, k)| ((*f).to_string(), json!(k)))
            .collect();
        v["fields"] = json!(fields);
    }
    if let Ok((_, t)) = made {
        let refs: serde_json::Map<_, _> = t
            .refs
            .iter()
            .map(|(n, r)| (dotted(n), ref_json(r)))
            .collect();
        v["refs"] = json!(refs);
        v["untranslated"] = json!(t.untranslated.iter().map(dotted).collect::<Vec<_>>());
    }
    v
}

pub fn exports() -> Vec<Json> {
    let mut out = Vec::new();
    let v = FORMAT_3;
    let stated = |s: &str| nope(v, s, "", "");
    let mut add = |name: &str, text: String, fields: &[(&str, &str)], refused: bool| {
        out.push(export(name, &text, fields, refused));
    };
    add("a type with no facts", stated(""), &[], false);
    add("false", stated(r#""hasEta":false,"#), &[], false);
    add("true", stated(r#""hasEta":true,"#), &[], false);
    add("a text", stated(r#""mode":"strict","#), &[], false);
    let arity = [("types.arity", "Nat")];
    add("a count", stated(r#""arity":2,"#), &arity, false);
    add(
        "a number in no known field",
        stated(r#""arity":2,"#),
        &[],
        true,
    );
    let friend = [("types.friend", "Name")];
    add("its own name", stated(r#""friend":1,"#), &friend, false);
    let later = r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":0}}"#;
    let text = nope(v, r#""friend":6,"#, "", later);
    add(
        "the name of a constant declared after it",
        text,
        &friend,
        false,
    );
    let text = stated(r#""friend":6,"#);
    add(
        "the name of a constant that isn't declared",
        text,
        &friend,
        false,
    );
    let friends = [("types.friends", "Name")];
    add(
        "a list of names",
        stated(r#""friends":[1,2],"#),
        &friends,
        false,
    );
    let height = [("types.height", "Level")];
    add("a level", stated(r#""height":0,"#), &height, false);
    let text = stated(r#""height":1,"#);
    add(
        "a level with a parameter its type doesn't have",
        text,
        &height,
        true,
    );
    let shape = [("types.shape", "Expr")];
    add("an expression", stated(r#""shape":1,"#), &shape, false);
    let again = r#"{"const":{"name":1,"us":[]},"ie":9}"#;
    let text = nope(v, r#""shape":9,"#, again, "");
    add("the same expression by another number", text, &shape, false);
    let extra = [("types.extra.a", "Nat")];
    let text = stated(r#""extra":{"a":7,"b":[true,"x"]},"#);
    add("fields within a field", text, &extra, false);
    let text = stated(r#""extra":{"b":[true,"x"],"a":7},"#);
    add("the same fields in another order", text, &extra, false);
    add("null", stated(r#""mode":null,"#), &[], true);
    add("a negative number", stated(r#""arity":-1,"#), &arity, true);
    add("a fraction", stated(r#""arity":1.5,"#), &arity, true);
    add(
        "a field given twice",
        stated(r#""hasEta":true,"hasEta":true,"#),
        &[],
        true,
    );
    let text = stated("").replace(r#""k":false"#, r#""k":false,"known":true"#);
    add("a fact of a recursor", text, &[], false);
    let text = stated("").replace(r#""ctors":[],"recs""#, r#""ctors":[],"known":true,"recs""#);
    add("a field of a block", text, &[], true);
    let text = stated("").replace(r#"{"arg":5,"fn":4}"#, r#"{"arg":5,"fn":4,"known":true}"#);
    add("a field of an expression", text, &[], true);
    let theorem =
        r#"{"thm":{"all":[6],"known":true,"levelParams":[],"name":6,"type":0,"value":0}}"#;
    add("a field of a theorem", nope(v, "", "", theorem), &[], true);
    let text = nope("3.7.0", "", "", "");
    add("a later version 3.x", text, &[], false);
    for version in ["3.1.1", "3.02.0", "3.2", "4.0.0"] {
        let text = nope(version, "", "", "");
        add(&format!("format version {version}"), text, &[], true);
    }
    let bytes = |version: &str, hex: &str| {
        let ty = r#"{"in":7,"str":{"pre":0,"str":"ByteArray"}}
{"const":{"name":7,"us":[]},"ie":9}"#;
        let value = format!(r#"{{"byteArrayVal":"{hex}","ie":10}}"#);
        let def = r#"{"def":{"all":[6],"hints":"opaque","levelParams":[],"name":6,"safety":"safe","type":9,"value":10}}"#;
        nope(version, "", "", &[ty, &value, def].join("\n"))
    };
    add("a byte array literal", bytes(v, "00ff"), &[], false);
    add("an empty byte array literal", bytes(v, ""), &[], false);
    add(
        "a byte array literal of half a byte",
        bytes(v, "0"),
        &[],
        true,
    );
    add(
        "a byte array literal in capitals",
        bytes(v, "0F"),
        &[],
        true,
    );
    let text = bytes(v, "00").replacen("3.2.0", "3.1.0", 2);
    add(
        "a byte array literal in format version 3.1.0",
        text,
        &[],
        true,
    );
    out
}

fn first(k: &mut Kernel) -> &mut Facts {
    &mut k.facts.as_mut().unwrap()[0]
}

pub fn vectors(
    pool: &BTreeMap<&str, Translation>,
    out: &mut Vec<Json>,
    compositions: &mut Vec<Json>,
    definitions: &mut Vec<Json>,
) {
    let t = &pool[FACTS];
    for (n, what) in [
        ("P.triv", "a proof by structural recursion"),
        ("below_self", "a type whose facts Lean set by hand"),
        ("eta", "eta for a structure"),
        ("uses", "a declaration of each kind"),
        ("bytes", "a proof that reduces a string to its bytes"),
        ("literal", "a proof with a byte array literal"),
    ] {
        let (construction, goal) = construction_of(t, n);
        let composition = Composition {
            goal,
            construction,
            objects: vec![],
            translations: vec![FACTS],
            filling: vec![],
        };
        let name = format!("facts: {what}");
        compositions.push(composition_vector(&name, composition, pool, Some(true)));
    }
    // The first again, for a release of the other family.
    let mut other = compositions[compositions.len() - 6].clone();
    other["name"] = json!("facts: a release whose exports are in the other family's format");
    other["format"] = json!("3.1.0");
    other["export_sha256"] = Json::Null;
    for key in ["open", "axioms", "accepted"] {
        other.as_object_mut().unwrap().remove(key);
    }
    compositions.push(other);

    let p = definition_of(t, "P");
    let with = |body: Value| Definition { body, ..p.clone() };
    let change = |f: &dyn Fn(&mut Kernel)| {
        let mut k = kernel_of(&p.body);
        f(&mut k);
        with(k.to_value())
    };
    let add = |field: &'static str, fact: Fact| {
        change(&move |k| {
            first(k).insert(field.into(), fact.clone());
        })
    };

    // Forms.
    let mut form = |name: &str, d: &Definition, valid: bool| {
        let v = definition_vector(&format!("facts: {name}"), d);
        assert_eq!(v["valid"], json!(valid), "{name}");
        out.push(v);
    };
    form("a type", &p, true);
    let sort = kernel_of(&p.body)
        .table
        .exprs
        .iter()
        .position(|e| matches!(e, Expr::Sort(_)))
        .unwrap();
    let other = kernel_of(&p.body)
        .table
        .exprs
        .iter()
        .position(|e| !matches!(e, Expr::Sort(_)))
        .unwrap();
    let made_up = [
        ("a text", Fact::Text("strict".into())),
        ("a count", Fact::Nat(2)),
        ("a name", Fact::Name(Ref::Own(1))),
        ("a level", Fact::Level(sort)),
        ("an expression", Fact::Expr(other)),
        (
            "a list",
            Fact::List(vec![
                Fact::Expr(other),
                Fact::Bool(true),
                Fact::List(vec![]),
            ]),
        ),
        (
            "a map",
            Fact::Map(Facts::from([
                ("b".into(), Fact::Level(sort)),
                ("a".into(), Fact::Name(Ref::Own(0))),
            ])),
        ),
    ];
    for (name, fact) in &made_up {
        form(name, &add("known", fact.clone()), true);
    }
    form(
        "a level that isn't a sort's",
        &add("known", Fact::Level(other)),
        false,
    );
    form(
        "an expression its table lacks",
        &add("known", Fact::Expr(999)),
        false,
    );
    let far = Fact::List(vec![Fact::Name(Ref::Own(99))]);
    form(
        "a position its definition doesn't have",
        &add("known", far),
        false,
    );
    form(
        "a field that has another place",
        &add("numParams", Fact::Nat(0)),
        false,
    );
    form(
        "a constant without its map",
        &change(&|k| {
            k.facts.as_mut().unwrap().pop();
        }),
        false,
    );
    form(
        "one map too many",
        &change(&|k| k.facts.as_mut().unwrap().push(Facts::new())),
        false,
    );
    form(
        "flags as well as facts",
        &change(&|k| {
            if let Item::Inductive { types, .. } = &mut k.item {
                types[0].flags = Some(kernel::Flags {
                    rec: true,
                    reflexive: false,
                });
            }
        }),
        false,
    );
    form(
        "neither flags nor facts",
        &change(&|k| k.facts = None),
        false,
    );
    // A fact of no kind, in place of the first fact of P.
    for (name, bad) in [
        ("a bare number", Value::Uint(2)),
        (
            "an unknown tag",
            Value::Array(vec![Value::Text(b"int".to_vec()), Value::Uint(1)]),
        ),
        (
            "a tag alone",
            Value::Array(vec![Value::Text(b"nat".to_vec())]),
        ),
        (
            "a count that is a text",
            Value::Array(vec![
                Value::Text(b"nat".to_vec()),
                Value::Text(b"1".to_vec()),
            ]),
        ),
        ("bytes", Value::Bytes(vec![0])),
    ] {
        let body = with_value(&kernel_of(&p.body), |v| {
            let facts = entries(v).iter_mut().find(|(k, _)| k == b"facts").unwrap();
            let Value::Array(maps) = &mut facts.1 else {
                panic!()
            };
            entries(&mut maps[0])[0].1 = bad.clone();
        });
        form(&format!("{name} as a fact"), &with(body), false);
    }
    // Literals, in a definition with facts and in one without.
    let literal = |facts: Option<Vec<Facts>>, e: Expr| {
        let mut b = TableBuilder::default();
        let ty = b.expr(Expr::Const(
            named(&built(BUILTINS_3).1, "ByteArray"),
            vec![],
        ));
        let value = b.expr(e);
        with(
            Kernel {
                table: b.finish(0),
                item: Item::Def {
                    ty,
                    value,
                    hints: Hints::Opaque,
                },
                facts,
            }
            .to_value(),
        )
    };
    let refs = |names: &[&str]| -> Vec<Ref> {
        names
            .iter()
            .map(|n| named(&built(BUILTINS_3).1, n))
            .collect()
    };
    let bytes = refs(&["ByteArray", "UInt8.ofNat"]);
    let text = refs(&["String.ofList", "Char.ofNat", "ByteArray", "UInt8.ofNat"]);
    let some = || Some(vec![Facts::new()]);
    form(
        "a byte array literal",
        &literal(some(), Expr::Bytes(vec![0, 255], bytes.clone())),
        true,
    );
    form(
        "a byte array literal without facts",
        &literal(None, Expr::Bytes(vec![0], bytes.clone())),
        false,
    );
    form(
        "a byte array literal with one reference",
        &literal(some(), Expr::Bytes(vec![0], bytes[..1].to_vec())),
        false,
    );
    form(
        "a string literal of four references",
        &literal(some(), Expr::Str("a".into(), text.clone())),
        true,
    );
    form(
        "a string literal of four references without facts",
        &literal(None, Expr::Str("a".into(), text)),
        false,
    );

    // Exports of definitions.
    let mut compose = |name: &str, d: Definition, known: bool| {
        let mut v = definition_vector_of(
            &format!("facts: {name}"),
            d.content_hash(),
            vec![Object::Definition(d)],
            vec![FACTS],
            pool,
        );
        if !known {
            v["accepted"] = Json::Null;
        }
        definitions.push(v);
    };
    compose(
        "a type that Lean's kernel finds has no eta, with the fact that it has",
        add("hasEta", Fact::Bool(true)),
        true,
    );
    compose(
        "a recursive type with the fact that it isn't",
        add("isRec", Fact::Bool(false)),
        true,
    );
    for b in [false, true] {
        compose(
            &format!("a proposition with isImpredicative {b}"),
            add("isImpredicative", Fact::Bool(b)),
            true,
        );
    }
    for (name, fact) in made_up {
        compose(
            &format!("{name} that no release reads"),
            add("known", fact),
            false,
        );
    }
    // Literals whose references aren't their built-ins, in that order.
    let bytes = refs(&["ByteArray", "UInt8.ofNat"]);
    let swapped = bytes.iter().rev().copied().collect();
    compose(
        "a byte array literal",
        literal(some(), Expr::Bytes(vec![0, 255], bytes)),
        true,
    );
    let d = literal(some(), Expr::Bytes(vec![0], swapped));
    compose("a byte array literal with its references swapped", d, true);
    // The language of P's definition is the other family's.
    let mut stray = p.clone();
    stray.language = lean();
    compose(
        "a definition with facts in a language without them",
        stray,
        true,
    );

    // Tables with rows after the first 57. `two` is in the base language, which any table checks.
    let two = Definition {
        language: Object::Language(lean4::base(lean4::Family::Facts)).content_hash(),
        body: Kernel {
            table: {
                let mut b = TableBuilder::default();
                let nat = named(&built(BUILTINS_3).1, "Nat");
                b.expr(Expr::Const(nat, vec![]));
                b.expr(Expr::Nat("2".into(), nat));
                b.finish(0)
            },
            item: Item::Def {
                ty: 0,
                value: 1,
                hints: Hints::Opaque,
            },
            facts: Some(vec![Facts::new()]),
        }
        .to_value(),
    };
    let reference = Ref::Def(two.content_hash());
    let row = |name: &str, role: &str| {
        Value::Array(vec![
            Value::Text(name.into()),
            Value::Text(role.into()),
            kernel::ref_value(&reference),
        ])
    };
    for (name, rows) in [
        (
            "a built-in that only a later release knows",
            vec![row("Later.two", "kernel")],
        ),
        (
            "a later built-in with the role axiom",
            vec![row("Later.two", "axiom")],
        ),
        ("a later built-in without a name", vec![row("", "kernel")]),
        ("a built-in twice", vec![row("Nat", "kernel")]),
        (
            "a later built-in twice",
            vec![row("Later.two", "kernel"), row("Later.two", "block")],
        ),
    ] {
        let Object::Language(mut l) = built(BUILTINS_3).1.objects[&lean_3()].clone() else {
            panic!()
        };
        let table = entries(&mut l.prelude)
            .iter_mut()
            .find(|(k, _)| k == b"table")
            .unwrap();
        let Value::Array(table) = &mut table.1 else {
            panic!()
        };
        table.extend(rows);
        definitions.push(definition_vector_of(
            &format!("facts: a table with {name}"),
            two.content_hash(),
            vec![Object::Definition(two.clone()), Object::Language(l)],
            vec![BUILTINS_3],
            pool,
        ));
    }
}
