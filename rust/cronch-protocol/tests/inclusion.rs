use cronch_protocol::inclusion::{self, Carried, Discard, Proof, Rejection, Request, NAMESPACE};
use cronch_protocol::{Construction, Envelope, Goal, Header, Holes, Mismatch, Object};
use cronch_protocol::{Outcome, Payload, Response};
use std::collections::BTreeSet;

fn goal(spec: &str) -> Goal {
    Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: spec.as_bytes().to_vec(),
        context: BTreeSet::new(),
    }
}

fn partial(holes: &[&Goal]) -> Construction {
    Construction {
        goal: goal("main").content_hash(),
        term: b"t".to_vec(),
        holes: holes.iter().map(|g| (*g).clone()).collect(),
        deps: BTreeSet::new(),
    }
}

fn depending_on(c: &Construction) -> Construction {
    Construction {
        goal: goal("top").content_hash(),
        term: b"u".to_vec(),
        holes: Holes::new(),
        deps: [c.content_hash()].into_iter().collect(),
    }
}

#[test]
fn proves_a_nested_hole() {
    let hole = goal("p");
    let inner = partial(&[&hole, &goal("q")]);
    let outer = depending_on(&inner);
    let chain = [
        Object::Construction(outer.clone()),
        Object::Construction(inner.clone()),
        Object::Goal(hole.clone()),
    ];
    let proof = Proof::from_chain(&chain.iter().collect::<Vec<_>>()).unwrap();
    assert_eq!(proof.path.len(), 2);
    let subject = Header::from(&hole);
    assert_eq!(proof.verify(&subject), Ok(outer.content_hash()));
    assert_eq!(Proof::decode(&proof.encode()), Ok(proof.clone()));
    assert_eq!(
        proof.verify_root(&subject, &inner.content_hash()),
        Err(Rejection::WrongRoot)
    );
    assert_eq!(
        proof.verify(&Header::from(&goal("r"))),
        Err(Rejection::HashNotInField(1))
    );
}

#[test]
fn no_proof_between_unrelated_objects() {
    let a = Object::Goal(goal("a"));
    let b = Object::Goal(goal("b"));
    assert_eq!(Proof::from_chain(&[&a, &b]), None);
    assert_eq!(Proof::from_chain(&[&a]), Some(Proof::default()));
}

#[test]
fn a_response_proves_inclusion_in_the_requested_root() {
    let hole = goal("p");
    let c = partial(&[&hole]);
    let request = Request {
        root: c.content_hash(),
    }
    .fetch(vec![1; 16], hole.content_hash());
    assert_eq!(
        inclusion::check(&request),
        Ok(Carried::Request(Request {
            root: c.content_hash()
        }))
    );
    let respond = |ext: Option<Vec<u8>>| {
        let mut e = Envelope::new(
            vec![2; 16],
            Payload::Response(Response {
                request: request.request_hash(),
                result: Outcome::Object(Object::Goal(hole.clone())),
            }),
        );
        if let Some(data) = ext {
            e.ext.insert(NAMESPACE.into(), data);
        }
        e
    };
    let chain = [Object::Construction(c.clone()), Object::Goal(hole.clone())];
    let proof = Proof::from_chain(&chain.iter().collect::<Vec<_>>()).unwrap();
    assert_eq!(
        inclusion::included(&request, &respond(Some(proof.encode()))),
        Ok(true)
    );
    assert_eq!(inclusion::included(&request, &respond(None)), Ok(false));
    assert_eq!(
        inclusion::included(&request, &respond(Some(Proof::default().encode()))),
        Err(Discard::Unproven(Rejection::WrongRoot))
    );
    let mut other = request.clone();
    other.nonce = vec![3; 16];
    assert_eq!(
        inclusion::included(&other, &respond(Some(proof.encode()))),
        Err(Discard::Mismatch(Mismatch::OtherRequest))
    );
}

#[test]
fn never_panics_on_truncated_or_altered_data() {
    let hole = goal("p");
    let c = partial(&[&hole, &goal("q")]);
    let outer = depending_on(&c);
    let chain = [
        Object::Construction(outer),
        Object::Construction(c),
        Object::Goal(hole.clone()),
    ];
    let bytes = Proof::from_chain(&chain.iter().collect::<Vec<_>>())
        .unwrap()
        .encode();
    let subject = Header::from(&hole);
    for end in 0..bytes.len() {
        assert!(Proof::decode(&bytes[..end]).is_err());
    }
    for i in 0..bytes.len() {
        for bit in 0..8 {
            let mut altered = bytes.clone();
            altered[i] ^= 1 << bit;
            if let Ok(proof) = Proof::decode(&altered) {
                let _ = proof.verify(&subject);
            }
            let _ = Request::decode(&altered);
        }
    }
}
