use cronch_protocol::cbor::{self, Value};
use cronch_protocol::{accept, Call, Construction, Envelope, Goal, Hash, Holes, Mismatch, Object};
use cronch_protocol::{Outcome, Payload, Response};
use std::collections::BTreeSet;

fn goal(spec: &str) -> Goal {
    Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: spec.as_bytes().to_vec(),
        context: BTreeSet::new(),
    }
}

fn construction_for(g: &Goal) -> Construction {
    Construction {
        goal: g.content_hash(),
        term: b"rfl".to_vec(),
        holes: Holes::new(),
        deps: BTreeSet::new(),
    }
}

fn respond(request: &Envelope, result: Outcome) -> Response {
    Response {
        request: request.request_hash(),
        result,
    }
}

#[test]
fn hash_text_form() {
    let h = Hash::of(b"abc");
    let text = h.to_string();
    assert_eq!(
        text,
        "bafkreif2pall7dybz7vecqka3zo24irdwabwdi4wc55jznaq75q7eaavvu"
    );
    assert_eq!(text.parse::<Hash>(), Ok(h));
    assert!(text.to_uppercase().parse::<Hash>().is_err());
    assert!(text.replacen('b', "B", 1).parse::<Hash>().is_err());
    assert!(text.replace("vvu", "vvv").parse::<Hash>().is_err());
    assert!(
        "bafyreif2pall7dybz7vecqka3zo24irdwabwdi4wc55jznaq75q7eaavvu"
            .parse::<Hash>()
            .is_err()
    );
    assert!("bafkreif2".parse::<Hash>().is_err());
    assert!(
        "sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
            .parse::<Hash>()
            .is_err()
    );
}

#[test]
fn accepts_a_construction_for_the_goal_asked() {
    let g = goal("1 = 1");
    let request = Envelope::new(vec![7; 16], Payload::Call(Call::Solve(g.clone())));
    let ok = respond(
        &request,
        Outcome::Object(Object::Construction(construction_for(&g))),
    );
    assert!(accept(&request, &ok).is_ok());

    let other = respond(
        &request,
        Outcome::Object(Object::Construction(construction_for(&goal("2 = 2")))),
    );
    assert_eq!(accept(&request, &other), Err(Mismatch::OtherGoal));

    let not_found = respond(&request, Outcome::NotFound);
    assert_eq!(accept(&request, &not_found), Err(Mismatch::WrongKind));

    let mut stale = ok.clone();
    stale.request = Hash::of(b"another request");
    assert_eq!(accept(&request, &stale), Err(Mismatch::OtherRequest));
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

/// A part is shown to be in an object by the object's header alone: the header hashes to the
/// object's hash, and holds the part's hash.
#[test]
fn headers_prove_parts() {
    let hole = goal("0 + b = b + 0");
    let big_term = vec![0x55; 1 << 20];
    let c = Construction {
        goal: goal("a + b = b + a").content_hash(),
        term: big_term.clone(),
        holes: [hole.clone()].into_iter().collect(),
        deps: BTreeSet::new(),
    };
    let header = c.header();
    assert!(header.len() < 300, "a header doesn't grow with the term");
    assert_eq!(Hash::of(&header), c.content_hash());
    let Some(Value::Map(fields)) = cbor::decode(&header) else {
        panic!("a header is a map")
    };
    let field = |name: &str| {
        fields
            .iter()
            .find(|(k, _)| k == name.as_bytes())
            .map(|(_, v)| v)
    };
    assert_eq!(
        field("term"),
        Some(&Value::Bytes(Hash::of(&big_term).to_multihash().to_vec()))
    );
    assert_eq!(
        field("holes"),
        Some(&Value::Array(vec![Value::Bytes(
            hole.content_hash().to_multihash().to_vec()
        )]))
    );
}

/// Holes are a set: the order they were collected in, and repeats, do not change the hash.
#[test]
fn holes_are_identified_by_content_hash() {
    let (p, q) = (goal("p"), goal("q"));
    let make = |holes: Holes| Construction {
        goal: goal("p -> q").content_hash(),
        term: b"t".to_vec(),
        holes,
        deps: BTreeSet::new(),
    };
    let forward = make([p.clone(), q.clone()].into_iter().collect());
    let backward = make([q.clone(), p.clone(), q.clone()].into_iter().collect());
    assert_eq!(forward.holes.len(), 2);
    assert_eq!(forward.encode(), backward.encode());
    assert_eq!(forward.content_hash(), backward.content_hash());
    assert_eq!(forward.holes.get(&p.content_hash()), Some(&p));
}

#[test]
fn changing_any_part_changes_the_hash() {
    let g = goal("p");
    let base = construction_for(&g);
    let mut term = base.clone();
    term.term = b"rfl'".to_vec();
    let mut holes = base.clone();
    holes.holes = [goal("q")].into_iter().collect();
    let mut deps = base.clone();
    deps.deps.insert(Hash::of(b"lemma"));
    let hashes: BTreeSet<Hash> = [&base, &term, &holes, &deps]
        .iter()
        .map(|c| c.content_hash())
        .collect();
    assert_eq!(hashes.len(), 4);
}

/// The typed layer is not verified, so fuzz it: no input may panic, and whatever decodes must
/// re-encode to the same bytes.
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

    let mut solve = Envelope::new(vec![7; 16], Payload::Call(Call::Solve(goal("1 = 1"))));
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

    let mut call = Envelope::new(vec![7; 16], Payload::Call(Call::Solve(goal("1 = 1"))));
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
    let mut call = Envelope::new(vec![7; 16], Payload::Call(Call::Solve(goal("1 = 1"))));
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
    let mut bare = Envelope::new(vec![7; 16], Payload::Call(Call::Solve(goal("1 = 1"))));
    bare.require("deadline/v1");
    assert!(Envelope::decode(&bare.encode()).is_err());
}

#[cfg(feature = "http")]
#[test]
fn descriptors() {
    use cronch_protocol::http::Descriptor;
    let set = |items: &[&str]| items.iter().map(|s| s.to_string()).collect::<BTreeSet<_>>();
    let make = |endpoint: &str, versions: &[u64], extensions: &[&str], langs: &[&str]| {
        Descriptor::new(
            endpoint.to_string(),
            versions.iter().copied().collect(),
            set(extensions),
            set(langs),
            BTreeSet::new(),
        )
    };
    let d = make(
        "https://node.example/",
        &[1],
        &["jobs/v1", "budget/v1"],
        &["lean4@4.35.0"],
    )
    .unwrap();
    assert_eq!(Descriptor::decode(&d.encode()), Ok(d));
    assert!(make("http://node.example/", &[1], &[], &[]).is_none());
    assert!(make("https://", &[1], &[], &[]).is_none());
    assert!(make("https://node.example/", &[], &[], &[]).is_none());
    assert!(make("https://node.example/", &[1], &["jobs"], &[]).is_none());
    assert!(make("https://node.example/", &[1], &[], &[""]).is_none());
}

#[cfg(feature = "lean4")]
#[test]
fn lean4_kernel_forms() {
    use cronch_protocol::lean4::kernel::{Expr, Item, Kernel, Level, Table};
    use cronch_protocol::lean4::{self, identity_key_of};
    // `∀ (α : Sort u), α → α`, the identity on `Sort u`, as its canonical table.
    let id = Kernel {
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
        lean4::read(&id.encode()),
        Ok(lean4::Form::Kernel(id.clone()))
    );
    let key = identity_key_of("lean4@1", &id).unwrap();
    assert_ne!(identity_key_of("lean4@2", &id), Some(key));
    // A universe parameter the type doesn't have.
    let mut fewer = id.clone();
    fewer.table.uparams = 0;
    assert!(fewer.check().is_err());
    assert_eq!(identity_key_of("lean4@1", &fewer), None);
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
        table: Table::default(),
        item: Item::Expr,
    };
    assert!(empty.check().is_err());
    assert_eq!(identity_key_of("lean4@1", &empty), None);
}
