use cronch_protocol::cbor::{self, Value};
use cronch_protocol::{
    accept, Call, Construction, Definition, Envelope, Goal, Hash, Language, Mismatch, Object, Solve,
};
use cronch_protocol::{Outcome, Payload, Response};
use std::collections::BTreeSet;

fn text(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}

/// A form of a test language: `{"text": t, "type": "test/expr", "links": [...]}`.
fn form(t: &str, links: &[Hash]) -> Value {
    Value::Map(vec![
        (b"text".to_vec(), text(t)),
        (b"type".to_vec(), text("test/expr")),
        (
            b"links".to_vec(),
            Value::Array(links.iter().map(Hash::to_link).collect()),
        ),
    ])
}

fn test_language() -> Language {
    let family = cronch_protocol::language::family("test", "form = any\n");
    cronch_protocol::language::language(&family, cronch_protocol::language::form("test", vec![]))
}

/// The translation of a vector export, with the language that translating it gives.
#[cfg(feature = "lean4")]
fn lean4_translated(file: &str) -> (Language, cronch_protocol::lean4::translate::Translation) {
    use cronch_protocol::lean4::translate::{translate_language, Export};
    let read = |f: &str| {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vectors/lean4");
        Export::parse(&std::fs::read_to_string(path.join(f)).unwrap()).unwrap()
    };
    let (_, builtins) = translate_language(&read("builtins.ndjson"), &Default::default()).unwrap();
    translate_language(&read(file), &builtins.refs).unwrap()
}

fn goal(spec: &str) -> Goal {
    Goal {
        language: test_language().content_hash(),
        spec: form(spec, &[]),
    }
}

fn construction(term: &str) -> Construction {
    Construction {
        term: form(term, &[]),
    }
}

fn respond(request: &Envelope, result: Outcome) -> Response {
    Response::new(request.request_hash(), result)
}

#[test]
fn hash_text_form() {
    let h = Hash::of(b"abc");
    let text = h.to_string();
    assert_eq!(
        text,
        "bafyreif2pall7dybz7vecqka3zo24irdwabwdi4wc55jznaq75q7eaavvu"
    );
    assert_eq!(text.parse::<Hash>(), Ok(h));
    assert!(text.to_uppercase().parse::<Hash>().is_err());
    assert!(text.replacen('b', "B", 1).parse::<Hash>().is_err());
    assert!(text.replace("vvu", "vvv").parse::<Hash>().is_err());
    assert!(
        "bafkreif2pall7dybz7vecqka3zo24irdwabwdi4wc55jznaq75q7eaavvu"
            .parse::<Hash>()
            .is_err()
    );
    assert!("bafyreif2".parse::<Hash>().is_err());
    assert!(
        "sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
            .parse::<Hash>()
            .is_err()
    );
}

/// A construction names no goal, so the envelope can't tell which goal it is for: whether it is
/// one for the goal asked is the language's to decide.
#[test]
fn accepts_a_construction_in_answer_to_solve() {
    let g = goal("1 = 1");
    let request = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Solve(Solve::new(g.clone()))),
    );
    let ok = respond(
        &request,
        Outcome::Object(Object::Construction(construction("rfl"))),
    );
    assert!(accept(&request, &ok).is_ok());

    let a_goal = respond(&request, Outcome::Object(Object::Goal(g)));
    assert_eq!(accept(&request, &a_goal), Err(Mismatch::WrongKind));

    let not_found = respond(&request, Outcome::NotFound);
    assert_eq!(accept(&request, &not_found), Err(Mismatch::WrongKind));

    let mut stale = ok.clone();
    stale.request = Hash::of(b"another request");
    assert_eq!(accept(&request, &stale), Err(Mismatch::OtherRequest));
}

fn definition(body: &str, links: &[Hash]) -> Object {
    Object::Definition(Definition {
        language: test_language().content_hash(),
        body: form(body, links),
    })
}

#[test]
fn a_solve_carries_what_its_goal_reaches_in_hash_order_each_once() {
    let sorted = definition("Sorted", &[]);
    let sort = definition("sort", &[sorted.content_hash()]);
    let g = Goal {
        language: test_language().content_hash(),
        spec: form("sort (sort l) = sort l", &[sort.content_hash()]),
    };
    let solve =
        Solve::carrying(g.clone(), vec![sort.clone(), sorted.clone(), sort.clone()]).unwrap();
    let mut want = vec![sort.clone(), sorted.clone()];
    want.sort_by_key(Object::content_hash);
    assert_eq!(solve.objects(), want.as_slice());
    assert_eq!(solve.goal(), &g);

    let envelope = Envelope::new(vec![7; 16], Payload::Call(Call::Solve(solve)));
    assert_eq!(Envelope::decode(&envelope.encode()).unwrap(), envelope);

    let elsewhere = definition("elsewhere", &[]);
    assert!(Solve::carrying(g.clone(), vec![elsewhere]).is_err());
    assert!(Solve::carrying(g.clone(), vec![Object::Goal(g.clone())]).is_err());
    assert_eq!(Solve::carrying(g.clone(), vec![]).unwrap(), Solve::new(g));
}

#[test]
fn a_response_carries_what_its_construction_reaches() {
    let lemma = definition("lemma", &[]);
    let helper = definition("helper", &[lemma.content_hash()]);
    let proof = Outcome::Object(Object::Construction(Construction {
        term: form("helper", &[helper.content_hash()]),
    }));
    let request = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Solve(Solve::new(goal("1 = 1")))),
    );
    let of = |result: &Outcome, objects| {
        Response::carrying(request.request_hash(), result.clone(), objects)
    };
    let response = of(&proof, vec![helper.clone(), lemma.clone(), helper.clone()]).unwrap();
    let mut want = vec![helper.clone(), lemma.clone()];
    want.sort_by_key(Object::content_hash);
    assert_eq!(response.objects(), want.as_slice());
    assert_eq!(accept(&request, &response), Ok(&proof));

    let envelope = Envelope::new(vec![8; 16], Payload::Response(response));
    assert_eq!(Envelope::decode(&envelope.encode()).unwrap(), envelope);
    #[cfg(feature = "serde")]
    {
        let json = serde_json::to_value(&envelope.payload).unwrap();
        assert_eq!(json["objects"].as_array().unwrap().len(), 2);
        let back: Payload = serde_json::from_value(json).unwrap();
        assert_eq!(back, envelope.payload);
    }

    // `lemma` is reached only through `helper`, and a failure reaches nothing.
    assert!(of(&proof, vec![lemma]).is_err());
    assert!(of(&Outcome::NotFound, vec![helper]).is_err());
    assert_eq!(
        of(&proof, vec![]).unwrap(),
        Response::new(request.request_hash(), proof)
    );
}

#[cfg(feature = "serde")]
#[test]
fn a_solve_s_objects_round_trip_through_json() {
    let sorted = definition("Sorted", &[]);
    let g = Goal {
        language: test_language().content_hash(),
        spec: form("Sorted (sort l)", &[sorted.content_hash()]),
    };
    let carrying = Call::Solve(Solve::carrying(g.clone(), vec![sorted]).unwrap());
    let json = serde_json::to_value(&carrying).unwrap();
    assert_eq!(json["objects"][0]["type"], "definition");
    assert_eq!(serde_json::from_value::<Call>(json).unwrap(), carrying);

    let bare = serde_json::to_value(Call::Solve(Solve::new(g))).unwrap();
    assert!(bare.get("objects").is_none());
}

#[test]
fn accepts_only_the_object_fetched() {
    let g = goal("1 = 1");
    let request = Envelope::new(vec![7; 16], Payload::Call(Call::Fetch(g.content_hash())));
    let ok = respond(&request, Outcome::Object(Object::Goal(g)));
    assert!(accept(&request, &ok).is_ok());
    let wrong = respond(&request, Outcome::Object(Object::Goal(goal("2 = 2"))));
    assert_eq!(accept(&request, &wrong), Err(Mismatch::OtherObject));
    assert!(accept(&request, &respond(&request, Outcome::NotFound)).is_ok());
}

/// An object's links are the hashes of the objects it refers to, found in its encoding: each
/// once, in the order they are first encoded.
#[test]
fn links_are_found_in_the_encoding() {
    let (p, q) = (goal("p"), goal("q"));
    let (ph, qh) = (p.content_hash(), q.content_hash());
    let c = Construction {
        term: form("t", &[qh, ph, qh]),
    };
    let object = Object::Construction(c.clone());
    assert_eq!(object.links(), vec![qh, ph]);
    assert_eq!(Hash::of(&object.encode()), c.content_hash());
    // A goal links to its language.
    assert_eq!(
        Object::Goal(p.clone()).links(),
        vec![test_language().content_hash()]
    );
    // The hash of a linked object, as a byte string, is not a link.
    let as_bytes = Construction {
        term: Value::Map(vec![
            (b"text".to_vec(), text("t")),
            (b"type".to_vec(), text("test/expr")),
            (
                b"links".to_vec(),
                Value::Array(vec![Value::Bytes(ph.to_multihash().to_vec())]),
            ),
        ]),
    };
    assert!(Object::Construction(as_bytes).links().is_empty());
}

#[test]
fn changing_any_part_changes_the_hash() {
    let base = goal("p");
    let mut spec = base.clone();
    spec.spec = form("p ", &[]);
    let mut language = base.clone();
    language.language = Hash::of(b"another language");
    let mut links = base.clone();
    links.spec = form("p", &[construction("rfl").content_hash()]);
    let hashes: BTreeSet<Hash> = [&base, &spec, &language, &links]
        .iter()
        .map(|g| g.content_hash())
        .collect();
    assert_eq!(hashes.len(), 4);
}

#[test]
fn no_input_panics() {
    let mut seeds: Vec<Vec<u8>> = Vec::new();
    for file in [
        "messages.json",
        "deadline-v1.json",
        "signed-v1.json",
        "exchange-v1.json",
    ] {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors/");
        let text = std::fs::read_to_string(format!("{path}{file}")).unwrap();
        seeds.extend(
            text.lines()
                .filter_map(|l| l.trim().strip_prefix("\"hex\": \""))
                .map(|h| {
                    let h = h.trim_end_matches(['"', ',']);
                    (0..h.len())
                        .step_by(2)
                        .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
                        .collect()
                }),
        );
    }
    let data: Vec<Vec<u8>> = seeds
        .iter()
        .filter_map(|s| Envelope::decode(s).ok())
        .flat_map(|e| e.ext.into_values())
        .collect();
    seeds.extend(data);
    assert!(!seeds.is_empty());
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for round in 0..20_000 {
        let mut bytes = seeds[round % seeds.len()].clone();
        for _ in 0..=(next() % 4) {
            if bytes.is_empty() {
                break;
            }
            let i = (next() as usize) % bytes.len();
            match next() % 3 {
                0 => bytes[i] = next() as u8,
                1 => bytes.truncate(i),
                _ => bytes.insert(i, next() as u8),
            }
        }
        if let Ok(envelope) = Envelope::decode(&bytes) {
            assert_eq!(envelope.encode(), bytes);
            #[cfg(feature = "deadline")]
            let _ = cronch_protocol::Deadline::of(&envelope);
            #[cfg(feature = "crypto")]
            let _ = cronch_protocol::signed::verify(&envelope, &[]);
            #[cfg(all(feature = "exchange", feature = "crypto"))]
            {
                use cronch_protocol::exchange;
                let _ = exchange::check(&envelope);
                let _ = exchange::arbitrate(
                    &envelope,
                    &cronch_protocol::Key::new(Some([0; 32]), None).unwrap(),
                );
                if let Payload::Response(r) = &envelope.payload {
                    if let Ok(Some(sealed)) = exchange::Sealed::of(&r.result) {
                        let _ = exchange::open(&sealed, &[0x42; 32]);
                    }
                }
            }
        }
        #[cfg(feature = "exchange")]
        if let Ok(offer) = cronch_protocol::exchange::Offer::decode(&bytes) {
            assert_eq!(offer.encode(), bytes);
        }
        #[cfg(feature = "exchange")]
        if let Ok(entry) = cronch_protocol::exchange::Entry::decode(&bytes) {
            assert_eq!(entry.encode(), bytes);
        }
        #[cfg(feature = "exchange")]
        if let Ok(terms) = cronch_protocol::exchange::Terms::decode(&bytes) {
            assert_eq!(terms.encode(), bytes);
        }
        if let Ok(object) = Object::decode(&bytes) {
            assert_eq!(object.encode(), bytes);
        }
        #[cfg(feature = "deadline")]
        if let Ok(deadline) = cronch_protocol::Deadline::decode(&bytes) {
            assert_eq!(deadline.encode(), bytes);
        }
        #[cfg(feature = "signed")]
        if let Ok(signed) = cronch_protocol::Signed::decode(&bytes) {
            assert_eq!(signed.encode(), bytes);
        }
    }
}

fn extension(kind: &str) -> cronch_protocol::Extension {
    cronch_protocol::Extension::new(kind, vec![]).unwrap()
}

#[test]
fn extension_names() {
    use cronch_protocol::Extension;
    assert!(Extension::new("reuse/v1:lookup", vec![]).is_some());
    assert_eq!(extension("reuse/v1:lookup").namespace(), "reuse/v1");
    for bad in [
        "reuse/v1",
        "reuse:lookup",
        "reuse/v1:",
        "Reuse/v1:lookup",
        "solve",
    ] {
        assert!(Extension::new(bad, vec![]).is_none(), "{bad}");
    }
    let typed = vec![("type".to_string(), cronch_protocol::cbor::Value::Uint(0))];
    assert!(Extension::new("reuse/v1:lookup", typed).is_none());
    let twice = vec![
        ("a".to_string(), cronch_protocol::cbor::Value::Uint(0)),
        ("a".to_string(), cronch_protocol::cbor::Value::Uint(1)),
    ];
    assert!(Extension::new("reuse/v1:lookup", twice).is_none());
}

#[test]
fn an_extension_call_s_namespace_is_unsupported_like_a_requirement() {
    let mut call = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Extension(extension("ab/v1:ask"))),
    );
    assert_eq!(call.unsupported(&[], |_| false), ["ab/v1"]);
    assert!(call.unsupported(&["ab/v1"], |_| false).is_empty());
    call.require("b/v1:x");
    assert_eq!(call.unsupported(&[], |_| false), ["ab/v1", "b/v1:x"]);
    call.insert_extension("ab/v1".into(), vec![0xa0], true);
    assert_eq!(call.unsupported(&[], |_| false), ["ab/v1", "b/v1:x"]);
    let failure = cronch_protocol::Failure::unsupported(&call.unsupported(&[], |_| false));
    assert!(accept(&call, &respond(&call, Outcome::Failure(failure))).is_ok());
}

#[test]
fn accepts_extension_results_only_from_the_call_s_extensions() {
    let call = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Extension(extension("a/v1:ask"))),
    );
    let own = respond(&call, Outcome::Extension(extension("a/v1:answer")));
    assert!(accept(&call, &own).is_ok());
    let other = respond(&call, Outcome::Extension(extension("b/v1:answer")));
    assert_eq!(accept(&call, &other), Err(Mismatch::WrongKind));
    let object = respond(&call, Outcome::Object(Object::Goal(goal("1 = 1"))));
    assert_eq!(accept(&call, &object), Err(Mismatch::WrongKind));
    assert_eq!(
        accept(&call, &respond(&call, Outcome::NotFound)),
        Err(Mismatch::WrongKind)
    );

    let mut solve = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Solve(Solve::new(goal("1 = 1")))),
    );
    let handle = Outcome::Extension(extension("b/v1:answer"));
    assert_eq!(
        accept(&solve, &respond(&solve, handle.clone())),
        Err(Mismatch::WrongKind)
    );
    solve.ext.insert("b/v1".into(), vec![0xa0]);
    assert!(accept(&solve, &respond(&solve, handle)).is_ok());
}

#[cfg(feature = "budget")]
#[test]
fn budgets() {
    use cronch_protocol::budget::{self, Detail};
    use cronch_protocol::Budget;
    use std::collections::BTreeMap;
    let limits = |e: &[(&str, u64)]| e.iter().map(|(k, v)| (k.to_string(), *v)).collect();
    use budget::Currency::{Dti, Iso4217};
    assert_eq!(
        budget::money(Iso4217("USD"), 6).as_deref(),
        Some(budget::MICRO_USD)
    );
    let cents = budget::money(Iso4217("eur"), 2);
    assert_eq!(cents.as_deref(), Some("budget/v1:iso4217_eur_e2"));
    let token = budget::money(Dti("X9J9K872S"), 18);
    assert_eq!(token.as_deref(), Some("budget/v1:dti_x9j9k872s_e18"));
    for bad in ["", "US", "USDX", "U$D", "ÜSD", "US1"] {
        assert_eq!(budget::money(Iso4217(bad), 6), None, "{bad}");
    }
    for bad in ["X9J9K872", "X9J9K872S0", "X9J9K872-"] {
        assert_eq!(budget::money(Dti(bad), 6), None, "{bad}");
    }
    assert!(budget::is_unit(&token.unwrap()));
    assert!(budget::is_unit(budget::MICRO_USD));
    assert!(Budget::new(BTreeMap::new()).is_none());
    assert!(Budget::new(limits(&[("calls", 1)])).is_none());
    let b = Budget::new(limits(&[(budget::CALLS, 3), ("x/v1:credits", 9)])).unwrap();
    assert_eq!(Budget::decode(&b.encode()), Ok(b.clone()));
    assert_eq!(b.limits().get(budget::CALLS), Some(&3));

    let mut call = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Solve(Solve::new(goal("1 = 1")))),
    );
    b.attach(&mut call, false, &["x/v1:credits"]);
    assert!(!call.is_required(budget::NAMESPACE));
    assert_eq!(b.required_units(&call), vec!["x/v1:credits"]);
    assert_eq!(Budget::of(&call), Ok(Some(b.clone())));
    let unsupported = call.unsupported(&[budget::NAMESPACE], |r| r == budget::CALLS);
    assert_eq!(unsupported, vec!["x/v1:credits"]);
    assert!(Envelope::decode(&call.encode()).is_ok());

    let failure = Detail::Exhausted(budget::Exhausted {
        unit: budget::CALLS.into(),
        spent: None,
    });
    let outcome = Outcome::Failure(failure.failure());
    assert_eq!(Detail::of(&outcome), Ok(Some(failure)));
    assert_eq!(Detail::of(&Outcome::NotFound), Ok(None));
}

#[test]
fn requirements() {
    use cronch_protocol::{Failure, Reason};
    let mut call = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Solve(Solve::new(goal("1 = 1")))),
    );
    call.insert_extension("deadline/v1".into(), vec![0xa0], true);
    for r in ["ab/v1:long_name", "b/v1:x", "b/v1:x"] {
        call.require(r);
    }
    assert_eq!(call.required, ["b/v1:x", "deadline/v1", "ab/v1:long_name"]);
    assert_eq!(Envelope::decode(&call.encode()), Ok(call.clone()));
    let missing = call.unsupported(&["deadline/v1", "b/v1"], |r| r == "b/v1:x");
    assert_eq!(missing, ["ab/v1:long_name"]);
    let failure = Failure::unsupported(&missing);
    assert_eq!(
        failure.not_understood(),
        Some(Ok(vec!["ab/v1:long_name".into()]))
    );
    assert!(accept(&call, &respond(&call, Outcome::Failure(failure))).is_ok());
    let unordered = Failure {
        reason: Reason::Unsupported,
        detail: Some(cbor::encode(&Value::Array(vec![
            Value::Text(b"b/v1:y".to_vec()),
            Value::Text(b"b/v1:x".to_vec()),
        ]))),
    };
    assert_eq!(
        accept(&call, &respond(&call, Outcome::Failure(unordered))),
        Err(Mismatch::Malformed)
    );

    call.remove_extension("deadline/v1");
    assert!(!call.is_required("deadline/v1"));

    // A required namespace must be carried.
    let mut bare = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Solve(Solve::new(goal("1 = 1")))),
    );
    bare.require("deadline/v1");
    assert!(Envelope::decode(&bare.encode()).is_err());
}

#[cfg(feature = "http")]
#[test]
fn descriptors() {
    use cronch_protocol::http::Descriptor;
    let set = |items: &[&str]| items.iter().map(|s| s.to_string()).collect::<BTreeSet<_>>();
    let make = |endpoint: &str, versions: &[u64], extensions: &[&str], langs: &[Hash]| {
        Descriptor::new(
            endpoint.to_string(),
            versions.iter().copied().collect(),
            set(extensions),
            langs.iter().copied().collect(),
            BTreeSet::new(),
            1 << 20,
            BTreeSet::new(),
        )
    };
    let d = make(
        "https://node.example/",
        &[1],
        &["jobs/v1", "budget/v1"],
        &[test_language().content_hash()],
    )
    .unwrap();
    assert_eq!(d.max_message_bytes(), 1 << 20);
    assert_eq!(Descriptor::decode(&d.encode()), Ok(d));
    assert!(make("http://node.example/", &[1], &[], &[]).is_none());
    assert!(make("http://127.0.0.1:8787/", &[1], &[], &[]).is_some());
    assert!(make("http://127.0.0.1.example/", &[1], &[], &[]).is_none());
    assert!(make("http://[::1]:x/", &[1], &[], &[]).is_none());
    assert!(make("https://", &[1], &[], &[]).is_none());
    assert!(make("https://node.example/", &[], &[], &[]).is_none());
    assert!(make("https://node.example/", &[1], &["jobs"], &[]).is_none());
}

#[cfg(feature = "lean4")]
#[test]
fn lean4_kernel_forms() {
    use cronch_protocol::lean4::kernel::{Expr, Item, Kernel, Level, Table};
    use cronch_protocol::lean4::{self, identity_key_of};
    let (v1, v2) = (
        lean4_translated("builtins.ndjson").0,
        lean4::base(lean4::Family::Fixed),
    );
    // `∀ (α : Sort u), α → α`, the identity on `Sort u`, as its canonical table.
    let id = Kernel {
        facts: None,
        table: Table {
            uparams: 1,
            levels: vec![Level::Param(0)],
            exprs: vec![
                Expr::Sort(0),
                Expr::BVar(0),
                Expr::BVar(1),
                Expr::Forall(1, 2),
                Expr::Forall(0, 3),
            ],
        },
        item: Item::Expr,
    };
    assert_eq!(id.check(), Ok(()));
    assert_eq!(
        lean4::read(&id.to_value()),
        Ok(lean4::Form::Kernel(id.clone()))
    );
    let key = identity_key_of(&v1, &id).unwrap();
    assert_ne!(identity_key_of(&v2, &id), Some(key));
    // A universe parameter the type doesn't have.
    let mut fewer = id.clone();
    fewer.table.uparams = 0;
    assert!(fewer.check().is_err());
    assert_eq!(identity_key_of(&v1, &fewer), None);
    // An expression that refers to one after it.
    let mut forward = id.clone();
    forward.table.exprs[0] = Expr::Forall(1, 4);
    assert!(forward.check().is_err());
    // A node the type doesn't reach.
    let mut unreached = id.clone();
    unreached.table.exprs.insert(0, Expr::BVar(7));
    assert!(unreached.check().is_err());
    // No expression at all.
    let empty = Kernel {
        facts: None,
        table: Table::default(),
        item: Item::Expr,
    };
    assert!(empty.check().is_err());
    assert_eq!(identity_key_of(&v1, &empty), None);
}

/// Bo splits `double_even` leaving `n + n = 2 * n` as a `sorry` (vectors/lean4/Holes.lean). The
/// `sorry` becomes a hole whose goal is the goal of `two_mul_step`, the same step stated on its
/// own, so Cy's proof of it closes Bo's hole. The split answers `double_even`'s goal, and no
/// construction made from a `sorry` refers to `sorryAx`. A pure program whose evidence leaves the
/// same step needs the same goal.
#[test]
#[cfg(feature = "lean4")]
fn a_sorry_is_a_hole_whose_goal_is_the_step_stated_alone() {
    use cronch_protocol::lean4::kernel::{Kernel, Ref};
    use cronch_protocol::lean4::NamePart;
    use cronch_protocol::Object;

    let (_, t) = lean4_translated("holes.ndjson");
    let value = |n: &str| match t.refs[&vec![NamePart::Str(n.into())]] {
        Ref::Value(c, g) => (c, g),
        r => panic!("{n}: {r:?}"),
    };
    let needs = |c| match &t.objects[&c] {
        Object::Construction(c) => Kernel::from_value(&c.term).unwrap().refs(),
        o => panic!("{o:?}"),
    };
    let (split, split_goal) = value("double_even_split");
    let (_, double_even) = value("double_even");
    let (_, step) = value("two_mul_step");
    assert_eq!(split_goal, double_even);
    assert!(needs(split).contains(&Ref::Goal(step)));
    // The pure program `double` whose evidence leaves the same step needs the same goal.
    assert!(needs(value("double_program").0).contains(&Ref::Goal(step)));
    let sorry = t.refs[&vec![NamePart::Str("sorryAx".into())]];
    for n in [
        "double_even",
        "four_even",
        "double_even_split",
        "double_program",
    ] {
        assert!(!needs(value(n).0).contains(&sorry), "{n}");
    }
}

/// The forms the crate carries for each family are the bytes of its CDDL in spec/languages.
#[test]
fn each_familys_forms_are_its_spec_cddl() {
    use cronch_protocol::language::*;
    let spec = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec/languages");
    for (name, forms) in [
        ("lean4", LEAN4_FORMS),
        ("verus", VERUS_FORMS),
        ("rocq", ROCQ_FORMS),
        ("dafny", DAFNY_FORMS),
        ("bend2", BEND2_FORMS),
        ("effects", EFFECTS_FORMS),
        ("combinators", COMBINATORS_FORMS),
    ] {
        let text = std::fs::read_to_string(spec.join(format!("{name}.cddl"))).unwrap();
        assert_eq!(text, forms, "{name}");
    }
}

/// `all_of` and `any_of` list their goals ascending and once, so the same goals make one
/// combinator whatever order they are given in; a goal that breaks the order isn't one.
#[test]
fn combinators_are_one_goal_for_the_same_goals() {
    use cronch_protocol::language::{all_of, any_of, combinator, not, Combinator};
    let (g, h) = (goal("G").content_hash(), goal("H").content_hash());
    let both = all_of(&[g, h]).unwrap();
    assert_eq!(all_of(&[h, g, h]), Some(both.clone()));
    assert_ne!(any_of(&[g, h]), Some(both.clone()));
    assert_eq!(all_of(&[g, g]), None);
    let Some(Combinator::AllOf(parts)) = combinator(&both) else {
        panic!("not all_of")
    };
    assert_eq!(parts.len(), 2);
    assert_eq!(combinator(&not(&g)), Some(Combinator::Not(g)));
    // The same goals, out of order: not a combinator.
    let mut swapped = both.clone();
    if let Value::Map(es) = &mut swapped.spec {
        for (k, v) in es.iter_mut() {
            if k == b"goals" {
                if let Value::Array(xs) = v {
                    xs.reverse();
                }
            }
        }
    }
    assert_eq!(combinator(&swapped), None);
    assert_eq!(combinator(&goal("G")), None);
}

/// `Failure::missing` lists hashes in order, each once, and refuses an empty list; `accept`
/// discards a `missing` failure with no detail, and reads back what it lists.
#[test]
fn missing_lists_hashes_in_order() {
    use cronch_protocol::{Failure, Reason};
    let call = Envelope::new(
        vec![7; 16],
        Payload::Call(Call::Solve(Solve::new(goal("double n % 2 = 0")))),
    );
    let (a, b) = (Hash::of(b"double"), Hash::of(b"quad"));
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    let failure = Failure::missing([hi, lo, hi]).unwrap();
    assert_eq!(failure.reason, Reason::Missing);
    assert_eq!(failure.lacks(), Some(Ok(BTreeSet::from([lo, hi]))));
    assert!(accept(&call, &respond(&call, Outcome::Failure(failure))).is_ok());
    assert_eq!(Failure::missing([]), None);
    let bare = Failure {
        reason: Reason::Missing,
        detail: None,
    };
    assert!(matches!(bare.lacks(), Some(Err(_))));
    assert_eq!(
        accept(&call, &respond(&call, Outcome::Failure(bare))),
        Err(Mismatch::Malformed)
    );
    let refused = Failure {
        reason: Reason::Refused,
        detail: None,
    };
    assert_eq!(refused.lacks(), None);
}
