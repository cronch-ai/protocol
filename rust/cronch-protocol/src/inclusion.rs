//! The `inclusion/v1` extension: proofs that an object is part of another object, and requests
//! for such proofs. A proof lists the objects on a path of links from the root down to the
//! subject, without the subject.
//!
//! Verified, with each proof compared by its view, a sequence of objects:
//!
//! - `Proof::verify` accepts exactly the proofs that are valid for the subject (`valid_proof`,
//!   the verification of inclusion-v1), and returns their root. Each rejection names the last
//!   object, counting from the subject, that does not link to the next.
//! - `Proof::from_chain` returns a valid proof whose root is the content hash of the chain's first
//!   object, and returns `None` only if some object in the chain, other than the last, is not well
//!   formed or does not link to the next.
//! - `Proof` and `Request` decoders never panic, return only well-formed values whose encoding
//!   the bytes are, and return every well-formed value from its encoding.
//! - `check` returns what inclusion-v1 makes of a message's data (`spec_check`): nothing, the
//!   request of a `fetch`, or a proof valid for the message's subject with its root; any other data
//!   is discarded. `Request::fetch` builds a `fetch` that `check` reads back as its request.
//! - `included` discards a response that `message::accept` discards (`spec_accept`), and
//!   otherwise decides as `spec_included` says.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(
    clippy::assign_op_pattern,
    clippy::match_like_matches_macro,
    clippy::redundant_as_str,
    clippy::redundant_static_lifetimes,
    clippy::vec_init_then_push
)]

#[cfg(verus_only)]
use crate::cbor::spec::*;
#[cfg(verus_only)]
use crate::cbor::theorems::theorem_injective;
#[cfg(verus_only)]
use crate::cbor::value::*;
use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
#[cfg(verus_only)]
use crate::lemmas::*;
use crate::message::{self, Call, Envelope, Mismatch, Outcome, Payload};
#[cfg(verus_only)]
use crate::message::{extension_data, spec_accept, strings, SCall, SEnvelope, SOutcome, SPayload};
use crate::object::{decode_value, entry, Object, SObject};
#[cfg(verus_only)]
use crate::object::{hash_of, links_to, object_sv, wf_object};
use crate::trusted::string_map_insert;
#[cfg(verus_only)]
use crate::trusted::string_map_view;
use crate::wire::{self, Fields};
#[cfg(verus_only)]
use crate::wire::{
    entry_lt, first, hash_sv, lemma_entries_determined, lemma_entry_lt_strict,
    lemma_hash_sv_injective, lemma_short_key_lt, lemma_wf_entries_sorted, text_sv, utf8,
};
use alloc::borrow::ToOwned;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::string::is_ascii;
#[cfg(verus_only)]
use vstd::utf8::encode_utf8;

/// The failure reason for a `fetch` whose object the responder has but cannot prove to be part
/// of the requested root.
pub const NO_PROOF: &str = "inclusion/v1:no_proof";

verus! {

pub const NAMESPACE: &'static str = "inclusion/v1";

broadcast use {
    crate::hash::lemma_hash_obeys_cmp,
    crate::hash::lemma_hash_view_injective,
    crate::hash::lemma_hash_len,
    crate::hash::lemma_spec_hash_of,
};

/// A proof that a subject is part of a root: the objects from the root down to the subject's
/// parent, each linking to the next. The subject itself is not included.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Proof {
    pub path: Vec<Object>,
}

/// Asks the responder to a `fetch` to prove that the fetched object is part of `root`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Request {
    pub root: Hash,
}

/// Why `Proof::verify` rejects a proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rejection {
    /// The object at this position of the path does not link to the next.
    NoLink(usize),
    /// The proof holds, for another root.
    WrongRoot,
}

impl View for Proof {
    type V = Seq<SObject>;

    open spec fn view(&self) -> Seq<SObject> {
        self.path@.map_values(|o: Object| o@)
    }
}

// ---------------------------------------------------------------------------------------
// What a proof shows (inclusion-v1, Section 3.2)

/// D(i): the content hash of the i-th object on the path, or of the subject (`s`) for i = n.
pub open spec fn hash_at(path: Seq<SObject>, s: Hash, i: int) -> Hash {
    if 0 <= i < path.len() {
        hash_of(path[i])
    } else {
        s
    }
}

/// O(i) links to D(i + 1).
pub open spec fn link_at(path: Seq<SObject>, s: Hash, i: int) -> bool {
    links_to(path[i], hash_at(path, s, i + 1))
}

pub open spec fn holds_from(path: Seq<SObject>, s: Hash, i: int) -> bool {
    forall|j: int| i <= j < path.len() ==> #[trigger] link_at(path, s, j)
}

/// Each object on the path links to the next, and the last to the subject.
pub open spec fn valid_proof(path: Seq<SObject>, s: Hash) -> bool {
    holds_from(path, s, 0)
}

/// The root of a proof for a subject: D(0).
pub open spec fn proof_root(path: Seq<SObject>, s: Hash) -> Hash {
    hash_at(path, s, 0)
}

pub open spec fn rejected(path: Seq<SObject>, s: Hash, r: Rejection) -> bool {
    match r {
        Rejection::NoLink(i) => {
            &&& i < path.len()
            &&& !link_at(path, s, i as int)
            &&& holds_from(path, s, i + 1)
        },
        Rejection::WrongRoot => false,
    }
}

// ---------------------------------------------------------------------------------------
// Encodings

/// Each object on the path is carried as its encoding.
pub open spec fn path_sv(path: Seq<SObject>) -> SValue {
    SValue::Array(path.map_values(|o: SObject| SValue::Bytes(enc(object_sv(o)))))
}

pub open spec fn proof_entries(path: Seq<SObject>) -> Seq<(Seq<u8>, SValue)> {
    seq![(utf8("path"), path_sv(path)), (utf8("type"), text_sv("inclusion_proof"@))]
}

pub open spec fn proof_sv(path: Seq<SObject>) -> SValue {
    SValue::Map(proof_entries(path))
}

pub open spec fn request_entries(root: Hash) -> Seq<(Seq<u8>, SValue)> {
    seq![(utf8("root"), hash_sv(root)), (utf8("type"), text_sv("inclusion_request"@))]
}

pub open spec fn request_sv(root: Hash) -> SValue {
    SValue::Map(request_entries(root))
}

/// Every object on the path is well formed, and the path and each encoding fit a head.
pub open spec fn wf_proof(path: Seq<SObject>) -> bool {
    &&& path.len() < limit()
    &&& forall|i: int|
        0 <= i < path.len() ==> wf_object(#[trigger] path[i]) && enc(object_sv(path[i])).len()
            < limit()
}

proof fn lemma_keys()
    ensures
        utf8("path") == seq![112u8, 97, 116, 104],
        utf8("type") == seq![116u8, 121, 112, 101],
        utf8("root") == seq![114u8, 111, 111, 116],
        key_lt(utf8("path"), utf8("type")),
        key_lt(utf8("root"), utf8("type")),
        wf_text(utf8("path")),
        wf_text(utf8("type")),
        wf_text(utf8("root")),
        wf_text(encode_utf8("inclusion_proof"@)),
        wf_text(encode_utf8("inclusion_request"@)),
{
    broadcast use vstd::string::group_string_axioms;

    reveal_strlit("path");
    reveal_strlit("type");
    reveal_strlit("root");
    reveal_strlit("inclusion_proof");
    reveal_strlit("inclusion_request");
    assert(is_ascii("path"));
    assert(is_ascii("type"));
    assert(is_ascii("root"));
    assert(is_ascii("inclusion_proof"));
    assert(is_ascii("inclusion_request"));
    assert(utf8("path") =~= seq![112u8, 97, 116, 104]);
    assert(utf8("type") =~= seq![116u8, 121, 112, 101]);
    assert(utf8("root") =~= seq![114u8, 111, 111, 116]);
    lemma_short_key_lt(utf8("path"), utf8("type"));
    lemma_short_key_lt(utf8("root"), utf8("type"));
    lemma_encode_utf8_valid("path"@);
    lemma_encode_utf8_valid("type"@);
    lemma_encode_utf8_valid("root"@);
    lemma_encode_utf8_valid("inclusion_proof"@);
    lemma_encode_utf8_valid("inclusion_request"@);
    assert(encode_utf8("inclusion_proof"@) == utf8("inclusion_proof"));
    assert(encode_utf8("inclusion_request"@) == utf8("inclusion_request"));
}

proof fn lemma_wf_entries_2(es: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        es.len() == 2,
    ensures
        wf_entries(es, d) == {
            &&& wf_text(es[0].0) && wf(es[0].1, d)
            &&& wf_text(es[1].0) && wf(es[1].1, d)
            &&& key_lt(es[0].0, es[1].0)
        },
{
    let e1 = es.drop_first();
    let e2 = e1.drop_first();
    assert(e1[0] == es[1]);
    assert(e2.len() == 0);
    assert(wf_entries(e2, d));
    assert(wf_entries(e1, d) == (wf_text(es[1].0) && wf(es[1].1, d)));
}

proof fn lemma_proof_wf(path: Seq<SObject>)
    requires
        wf_proof(path),
    ensures
        wf(proof_sv(path), MAX_DEPTH as nat),
{
    let d = MAX_DEPTH as nat;
    lemma_keys();
    let xs = path_sv(path)->Array_0;
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] wf(xs[i], (d - 2) as nat) by {
        assert(wf_object(path[i]));
    }
    lemma_wf_items_all(xs, (d - 2) as nat);
    lemma_wf_entries_2(proof_entries(path), (d - 1) as nat);
}

proof fn lemma_request_wf(root: Hash)
    ensures
        wf(request_sv(root), MAX_DEPTH as nat),
{
    lemma_keys();
    lemma_wf_entries_2(request_entries(root), (MAX_DEPTH - 1) as nat);
}

// ---------------------------------------------------------------------------------------
// Proofs

impl Proof {
    /// Builds the proof for `chain`, which runs from the root to the subject. Returns `None` if
    /// some object in `chain`, other than the last, is not well formed or does not link to the
    /// object after it.
    pub fn from_chain(chain: &[&Object]) -> (r: Option<Proof>)
        ensures
            chain@.len() > 0 ==> match r {
                Some(p) => {
                    &&& p@.len() + 1 == chain@.len()
                    &&& forall|i: int|
                        0 <= i < p@.len() ==> #[trigger] hash_of(p@[i]) == hash_of(chain@[i]@)
                    &&& forall|i: int|
                        0 <= i < p@.len() && wf_object(chain@[i]@) ==> #[trigger] p@[i]
                            == chain@[i]@
                    &&& valid_proof(p@, hash_of(chain@.last()@))
                    &&& proof_root(p@, hash_of(chain@.last()@)) == hash_of(chain@[0]@)
                },
                None => exists|i: int|
                    0 <= i < chain@.len() - 1 && !(wf_object(chain@[i]@) && links_to(
                        #[trigger] chain@[i]@,
                        hash_of(chain@[i + 1]@),
                    )),
            },
    {
        let n = chain.len();
        if n == 0 {
            return Some(Proof { path: Vec::new() });
        }
        let mut path: Vec<Object> = Vec::new();
        let mut i: usize = 0;
        while i + 1 < n
            invariant
                0 <= i < n,
                n == chain@.len(),
                path@.len() == i,
                forall|j: int|
                    0 <= j < i ==> hash_of((#[trigger] path@[j])@) == hash_of(chain@[j]@),
                forall|j: int|
                    0 <= j < i && wf_object(chain@[j]@) ==> (#[trigger] path@[j])@ == chain@[j]@,
                forall|j: int|
                    0 <= j < i ==> links_to((#[trigger] path@[j])@, hash_of(chain@[j + 1]@)),
            decreases n - i,
        {
            let next = chain[i + 1].content_hash();
            let o = match chain[i].copy() {
                Some(o) => o,
                None => return None,
            };
            if !o.links_to(&next) {
                return None;
            }
            path.push(o);
            i = i + 1;
        }
        let r = Proof { path };
        proof {
            let s = hash_of(chain@.last()@);
            assert forall|j: int| 0 <= j < r@.len() implies #[trigger] link_at(r@, s, j) by {
                assert(r@[j] == path@[j]@);
                assert(links_to(path@[j]@, hash_of(chain@[j + 1]@)));
                if j + 1 < r@.len() {
                    assert(r@[j + 1] == path@[j + 1]@);
                    assert(hash_at(r@, s, j + 1) == hash_of(chain@[j + 1]@));
                } else {
                    assert(j + 1 == n - 1);
                }
            }
            if r@.len() > 0 {
                assert(r@[0] == path@[0]@);
            }
        }
        Some(r)
    }

    /// Checks the proof against the content hash of its subject, and returns the content hash of
    /// the root.
    pub fn verify(&self, subject: &Hash) -> (r: Result<Hash, Rejection>)
        ensures
            r matches Ok(h) ==> valid_proof(self@, *subject) && h == proof_root(self@, *subject),
            valid_proof(self@, *subject) ==> r is Ok,
            r matches Err(e) ==> rejected(self@, *subject, e),
    {
        let n = self.path.len();
        let mut i = n;
        let mut child: Hash = *subject;
        while i > 0
            invariant
                i <= n,
                n == self@.len(),
                child == hash_at(self@, *subject, i as int),
                holds_from(self@, *subject, i as int),
            decreases i,
        {
            let parent = &self.path[i - 1];
            proof {
                assert(parent@ == self@[i - 1]);
            }
            if !parent.links_to(&child) {
                proof {
                    assert(!link_at(self@, *subject, i - 1));
                }
                return Err(Rejection::NoLink(i - 1));
            }
            proof {
                assert(link_at(self@, *subject, i - 1));
            }
            child = parent.content_hash();
            i = i - 1;
        }
        Ok(child)
    }

    /// Checks the proof against the content hash of its subject and the expected `root`.
    pub fn verify_root(&self, subject: &Hash, root: &Hash) -> (r: Result<(), Rejection>)
        ensures
            r is Ok <==> valid_proof(self@, *subject) && proof_root(self@, *subject) == *root,
            r == Err::<(), Rejection>(Rejection::WrongRoot) ==> valid_proof(self@, *subject),
            r matches Err(e) ==> e == Rejection::WrongRoot || rejected(self@, *subject, e),
    {
        let got = self.verify(subject)?;
        if got.eq(root) {
            Ok(())
        } else {
            Err(Rejection::WrongRoot)
        }
    }

    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(proof_sv(self@)),
            wf_proof(self@) ==> wf(proof_sv(self@), MAX_DEPTH as nat),
    {
        proof {
            if wf_proof(self@) {
                lemma_proof_wf(self@);
            }
        }
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> (r: Result<Proof, Error>)
        ensures
            r matches Ok(p) ==> wf_proof(p@) && bytes@ == enc(proof_sv(p@)),
            forall|p: Seq<SObject>|
                wf_proof(p) && bytes@ == #[trigger] enc(proof_sv(p)) ==> (r matches Ok(x) && x@
                    == p),
    {
        proof {
            assert forall|p: Seq<SObject>| wf_proof(p) implies wf(proof_sv(p), MAX_DEPTH as nat) by {
                lemma_proof_wf(p);
            }
        }
        let value = decode_value(bytes)?;
        proof {
            assert forall|p: Seq<SObject>| wf_proof(p) && bytes@ == #[trigger] enc(proof_sv(p)) implies view_value(
                value,
            ) == proof_sv(p) by {
                theorem_injective(view_value(value), proof_sv(p));
            }
        }
        Proof::from_value(value)
    }

    fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == proof_sv(self@),
    {
        let mut items: Vec<Value> = Vec::new();
        let mut i: usize = 0;
        while i < self.path.len()
            invariant
                i <= self.path@.len(),
                items@.len() == i,
                forall|j: int|
                    0 <= j < i ==> view_value(#[trigger] items@[j]) == SValue::Bytes(
                        enc(object_sv(self@[j])),
                    ),
            decreases self.path@.len() - i,
        {
            items.push(Value::Bytes(self.path[i].encode()));
            i = i + 1;
        }
        proof {
            lemma_view_items_index(items@);
            assert(view_items(items@) =~= path_sv(self@)->Array_0);
        }
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("path", Value::Array(items)));
        entries.push(entry("type", wire::text("inclusion_proof")));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= proof_entries(self@));
        }
        Value::Map(entries)
    }

    fn from_value(value: Value) -> (r: Result<Proof, Error>)
        ensures
            r matches Ok(p) ==> wf_proof(p@) && (forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> view_value(value) == proof_sv(p@)),
            forall|p: Seq<SObject>|
                wf_proof(p) && view_value(value) == #[trigger] proof_sv(p) ==> (r matches Ok(x)
                    && x@ == p),
    {
        let ghost v = view_value(value);
        proof {
            lemma_keys();
            assert forall|p: Seq<SObject>| v == #[trigger] proof_sv(p) implies first(
                proof_entries(p),
                utf8("type"),
                1,
            ) && proof_entries(p).remove(1) == seq![proof_entries(p)[0]] && first(
                seq![proof_entries(p)[0]],
                utf8("path"),
                0,
            ) && seq![proof_entries(p)[0]].remove(0) == Seq::<(Seq<u8>, SValue)>::empty() by {
                assert(utf8("path") != utf8("type"));
                assert(proof_entries(p).remove(1) =~= seq![proof_entries(p)[0]]);
                assert(seq![proof_entries(p)[0]].remove(0) =~= Seq::<(Seq<u8>, SValue)>::empty());
            }
        }
        let mut f = Fields::of(value, "inclusion_proof")?;
        let ghost orig = f.orig@;
        let items = wire::to_array(f.required("path")?)?;
        let ghost pv = SValue::Array(view_items(items@));
        let path = objects(items)?;
        f.finish()?;
        let r = Proof { path };
        proof {
            assert(pv == path_sv(r@)) by {
                lemma_view_items_index(items@);
                assert(view_items(items@) =~= path_sv(r@)->Array_0);
            }
            assert(orig.len() == 2);
            assert(orig.contains((utf8("path"), pv)));
            assert(orig.contains((utf8("type"), text_sv("inclusion_proof"@))));
            assert forall|d: nat| #[trigger] wf(v, d) implies v == proof_sv(r@) by {
                let e = proof_entries(r@);
                lemma_wf_entries_sorted(orig, (d - 1) as nat);
                assert(orig.contains(e[0]));
                assert(orig.contains(e[1]));
                lemma_entry_lt_strict();
                assert(entry_lt()(e[0], e[1]));
                assert(sorted_by(e, entry_lt()));
                lemma_entries_determined(orig, e);
            }
        }
        Ok(r)
    }
}

/// The objects of a proof's path, each decoded from its encoding.
fn objects(items: Vec<Value>) -> (r: Result<Vec<Object>, Error>)
    ensures
        r matches Ok(os) ==> {
            &&& os@.len() == items@.len()
            &&& os@.len() < limit()
            &&& forall|i: int|
                0 <= i < os@.len() ==> wf_object((#[trigger] os@[i])@) && view_value(items@[i])
                    == SValue::Bytes(enc(object_sv(os@[i]@))) && enc(object_sv(os@[i]@)).len()
                    < limit()
        },
        forall|p: Seq<SObject>|
            wf_proof(p) && view_items(items@) == #[trigger] path_sv(p)->Array_0 ==> (r matches Ok(
                os,
            ) && os@.map_values(|o: Object| o@) == p),
{
    proof {
        lemma_view_items_index(items@);
    }
    let n = items.len();
    let mut out: Vec<Object> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == items@.len(),
            out@.len() == i,
            view_items(items@).len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] view_items(items@)[j] == view_value(items@[j]),
            forall|j: int|
                0 <= j < i ==> wf_object((#[trigger] out@[j])@) && view_value(items@[j])
                    == SValue::Bytes(enc(object_sv(out@[j]@))) && enc(object_sv(out@[j]@)).len()
                    < limit(),
            forall|p: Seq<SObject>|
                wf_proof(p) && view_items(items@) == #[trigger] path_sv(p)->Array_0 ==> forall|
                    j: int,
                | 0 <= j < i ==> (#[trigger] out@[j])@ == p[j],
        decreases n - i,
    {
        let b = match &items[i] {
            Value::Bytes(b) => b,
            _ => {
                proof {
                    assert forall|p: Seq<SObject>|
                        wf_proof(p) && view_items(items@) == #[trigger] path_sv(p)->Array_0 implies false by {
                        assert(view_items(items@)[i as int] == path_sv(p)->Array_0[i as int]);
                    }
                }
                return Err(Error::Invalid("a path item that isn't an object's encoding"));
            },
        };
        let _len = b.len();
        let o = match Object::decode(b.as_slice()) {
            Ok(o) => o,
            Err(e) => {
                proof {
                    assert forall|p: Seq<SObject>|
                        wf_proof(p) && view_items(items@) == #[trigger] path_sv(p)->Array_0 implies false by {
                        assert(view_items(items@)[i as int] == path_sv(p)->Array_0[i as int]);
                        assert(wf_object(p[i as int]));
                    }
                }
                return Err(e);
            },
        };
        proof {
            assert forall|p: Seq<SObject>|
                wf_proof(p) && view_items(items@) == #[trigger] path_sv(p)->Array_0 implies o@
                == p[i as int] by {
                assert(view_items(items@)[i as int] == path_sv(p)->Array_0[i as int]);
                assert(wf_object(p[i as int]));
            }
        }
        out.push(o);
        i = i + 1;
    }
    proof {
        assert forall|p: Seq<SObject>|
            wf_proof(p) && view_items(items@) == #[trigger] path_sv(p)->Array_0 implies out@.map_values(
            |o: Object| o@,
        ) == p by {
            assert(out@.map_values(|o: Object| o@) =~= p);
        }
    }
    Ok(out)
}

impl Request {
    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(request_sv(self.root)),
            wf(request_sv(self.root), MAX_DEPTH as nat),
    {
        proof {
            lemma_request_wf(self.root);
        }
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("root", wire::hash(&self.root)));
        entries.push(entry("type", wire::text("inclusion_request")));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= request_entries(self.root));
        }
        cbor::encode(&Value::Map(entries))
    }

    pub fn decode(bytes: &[u8]) -> (r: Result<Request, Error>)
        ensures
            r matches Ok(x) ==> bytes@ == enc(request_sv(x.root)),
            forall|root: Hash| bytes@ == #[trigger] enc(request_sv(root)) ==> r == Ok::<
                Request,
                Error,
            >(Request { root }),
    {
        proof {
            assert forall|root: Hash| #[trigger] wf(request_sv(root), MAX_DEPTH as nat) by {
                lemma_request_wf(root);
            }
        }
        let value = decode_value(bytes)?;
        let ghost v = view_value(value);
        proof {
            lemma_keys();
            assert forall|root: Hash| bytes@ == #[trigger] enc(request_sv(root)) implies v
                == request_sv(root) && first(request_entries(root), utf8("type"), 1)
                && request_entries(root).remove(1) == seq![request_entries(root)[0]] && first(
                seq![request_entries(root)[0]],
                utf8("root"),
                0,
            ) && seq![request_entries(root)[0]].remove(0) == Seq::<(Seq<u8>, SValue)>::empty() by {
                lemma_request_wf(root);
                theorem_injective(v, request_sv(root));
                assert(utf8("root") != utf8("type"));
                assert(request_entries(root).remove(1) =~= seq![request_entries(root)[0]]);
                assert(seq![request_entries(root)[0]].remove(0) =~= Seq::<(Seq<u8>, SValue)>::empty());
            }
        }
        let mut f = Fields::of(value, "inclusion_request")?;
        let ghost orig = f.orig@;
        let rv = f.required("root")?;
        let root = wire::to_hash(&rv)?;
        f.finish()?;
        proof {
            let e = request_entries(root);
            assert(orig.len() == 2);
            assert(orig.contains(e[0]));
            assert(orig.contains(e[1]));
            lemma_wf_entries_sorted(orig, (MAX_DEPTH - 1) as nat);
            lemma_entry_lt_strict();
            assert(entry_lt()(e[0], e[1]));
            assert(sorted_by(e, entry_lt()));
            lemma_entries_determined(orig, e);
        }
        Ok(Request { root })
    }
}

// ---------------------------------------------------------------------------------------
// Messages

/// The `inclusion/v1` data of a received message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Carried {
    Nothing,
    Request(Request),
    /// A proof that holds for the message's object, and the content hash of its root.
    Proof(Proof, Hash),
}

/// Why a receiver discards a message because of its `inclusion/v1` data.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    /// The data is malformed, or on a message that cannot carry it.
    Invalid(Error),
    /// The proof does not hold for the message's object.
    Unproven(Rejection),
    /// The response does not answer the request.
    Mismatch(Mismatch),
}

/// What a receiver makes of a message's `inclusion/v1` data, as inclusion-v1 specifies it.
pub ghost enum Checked {
    Nothing,
    Request(Hash),
    Proof(Seq<SObject>, Hash),
    /// The message is discarded: its data is malformed, or on a message that cannot carry it.
    Invalid,
    /// The message is discarded: its proof does not hold for its subject.
    Unproven,
}

/// The subject of a message: a `solve`'s goal, a response's object, or a delivered object.
pub open spec fn spec_subject(p: SPayload) -> Option<Hash> {
    match p {
        SPayload::Call(SCall::Solve(g)) => Some(hash_of(SObject::Goal(g))),
        SPayload::Response(r) => match r.result {
            SOutcome::Object(o) => Some(hash_of(o)),
            _ => None,
        },
        SPayload::Object(o) => Some(hash_of(o)),
        _ => None,
    }
}

pub open spec fn is_fetch(p: SPayload) -> bool {
    p matches SPayload::Call(SCall::Fetch(_))
}

/// A `fetch` carries a request, and a message with a subject a proof that is valid for it. Any
/// other data, or data on any other message, is invalid.
pub open spec fn spec_check(e: SEnvelope) -> Checked {
    match extension_data(e, encode_utf8(NAMESPACE@)) {
        None => Checked::Nothing,
        Some(b) => if is_fetch(e.payload) {
            if exists|root: Hash| b == #[trigger] enc(request_sv(root)) {
                Checked::Request(choose|root: Hash| b == #[trigger] enc(request_sv(root)))
            } else {
                Checked::Invalid
            }
        } else {
            match spec_subject(e.payload) {
                None => Checked::Invalid,
                Some(s) => if exists|p: Seq<SObject>| wf_proof(p) && b == #[trigger] enc(proof_sv(p)) {
                    let p = choose|p: Seq<SObject>| wf_proof(p) && b == #[trigger] enc(proof_sv(p));
                    if valid_proof(p, s) {
                        Checked::Proof(p, proof_root(p, s))
                    } else {
                        Checked::Unproven
                    }
                } else {
                    Checked::Invalid
                },
            }
        },
    }
}

/// Whether a response to a request proves that its object is part of the requested root: `None`
/// if the requester discards the response.
pub open spec fn spec_included(request: SEnvelope, response: SEnvelope) -> Option<bool> {
    match spec_check(request) {
        Checked::Invalid | Checked::Unproven => None,
        Checked::Nothing | Checked::Proof(..) => Some(false),
        Checked::Request(asked) => match spec_check(response) {
            Checked::Invalid | Checked::Unproven => None,
            Checked::Proof(_, root) => if root == asked {
                Some(true)
            } else {
                None
            },
            Checked::Nothing | Checked::Request(_) => Some(false),
        },
    }
}

/// The content hash of the object a message carries: a solve's goal, a response's object, or a
/// delivered object. `None` for a fetch or a response without an object.
pub fn subject(envelope: &Envelope) -> (r: Option<Hash>)
    ensures
        r == spec_subject(envelope@.payload),
{
    match &envelope.payload {
        Payload::Call(Call::Solve(goal)) => Some(goal.content_hash()),
        Payload::Call(Call::Fetch(_)) => None,
        Payload::Call(Call::Extension(_)) => None,
        Payload::Response(r) => match &r.result {
            Outcome::Object(o) => Some(o.content_hash()),
            Outcome::NotFound => None,
            Outcome::Failure(_) => None,
            Outcome::Extension(_) => None,
        },
        Payload::Object(o) => Some(o.content_hash()),
    }
}

impl Request {
    /// A `fetch` for `subject` carrying this request, which it requires.
    pub fn fetch(&self, nonce: Vec<u8>, subject: Hash) -> (e: Envelope)
        ensures
            e@ == (SEnvelope {
                nonce: nonce@,
                payload: SPayload::Call(SCall::Fetch(subject)),
                ext: set![(encode_utf8(NAMESPACE@), enc(request_sv(self.root)))],
                required: seq![NAMESPACE@],
            }),
            spec_check(e@) == Checked::Request(self.root),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;

        let mut ext: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        proof {
            assert(string_map_view(ext@) =~= Set::empty());
        }
        string_map_insert(&mut ext, NAMESPACE.to_owned(), self.encode());
        let mut required: Vec<String> = Vec::new();
        required.push(NAMESPACE.to_owned());
        let e = Envelope { nonce, payload: Payload::Call(Call::Fetch(subject)), ext, required };
        proof {
            let ns = encode_utf8(NAMESPACE@);
            let b = enc(request_sv(self.root));
            assert(string_map_view(e.ext@) =~= set![(ns, b)]);
            assert(e@.ext.contains((ns, b)));
            assert(strings(e.required@) =~= seq![NAMESPACE@]);
            assert(extension_data(e@, ns) == Some(b));
            assert forall|root: Hash| b == #[trigger] enc(request_sv(root)) implies root == self.root by {
                lemma_request_injective(root, self.root);
            }
        }
        e
    }
}

proof fn lemma_request_injective(a: Hash, b: Hash)
    requires
        enc(request_sv(a)) == enc(request_sv(b)),
    ensures
        a == b,
{
    lemma_request_wf(a);
    lemma_request_wf(b);
    theorem_injective(request_sv(a), request_sv(b));
    assert(request_entries(a)[0] == request_entries(b)[0]);
    lemma_hash_sv_injective(a, b);
}

/// Reads a received message's `inclusion/v1` data, and verifies any proof in it.
pub fn check(envelope: &Envelope) -> (r: Result<Carried, Discard>)
    ensures
        match spec_check(envelope@) {
            Checked::Nothing => r == Ok::<Carried, Discard>(Carried::Nothing),
            Checked::Request(root) => r == Ok::<Carried, Discard>(Carried::Request(Request { root })),
            Checked::Proof(p, root) => r matches Ok(Carried::Proof(x, h)) && x@ == p && h == root,
            Checked::Invalid => r matches Err(Discard::Invalid(_)),
            Checked::Unproven => r matches Err(Discard::Unproven(_)),
        },
{
    let ghost e = envelope@;
    let data = match envelope.data(NAMESPACE) {
        Some(data) => data,
        None => return Ok(Carried::Nothing),
    };
    let ghost b = data@;
    if let Payload::Call(Call::Fetch(_)) = &envelope.payload {
        return match Request::decode(data.as_slice()) {
            Ok(q) => {
                proof {
                    let c = choose|root: Hash| b == #[trigger] enc(request_sv(root));
                    lemma_request_injective(c, q.root);
                }
                Ok(Carried::Request(q))
            },
            Err(err) => Err(Discard::Invalid(err)),
        };
    }
    let subject = match subject(envelope) {
        Some(s) => s,
        None => {
            return Err(
                Discard::Invalid(Error::Invalid("inclusion/v1 data on a message without an object")),
            )
        },
    };
    let proof = match Proof::decode(data.as_slice()) {
        Ok(p) => p,
        Err(err) => return Err(Discard::Invalid(err)),
    };
    proof {
        let c = choose|p: Seq<SObject>| wf_proof(p) && b == #[trigger] enc(proof_sv(p));
        assert(wf_proof(c) && b == enc(proof_sv(c)));
        assert(proof@ == c);
    }
    let root = match proof.verify(&subject) {
        Ok(root) => root,
        Err(rejection) => return Err(Discard::Unproven(rejection)),
    };
    Ok(Carried::Proof(proof, root))
}

/// Whether `request` and the response that `message::accept` matched to it prove that the
/// response's object is part of the root the request asked about.
fn proves(request: &Envelope, response: &Envelope) -> (r: Result<bool, Discard>)
    ensures
        match spec_included(request@, response@) {
            Some(b) => r == Ok::<bool, Discard>(b),
            None => r matches Err(Discard::Invalid(_)) || r matches Err(Discard::Unproven(_)),
        },
        (spec_check(request@) matches Checked::Request(asked) && spec_check(response@) matches Checked::Proof(
            _,
            root,
        ) && root != asked) ==> r == Err::<bool, Discard>(Discard::Unproven(Rejection::WrongRoot)),
{
    let asked = match check(request)? {
        Carried::Request(asked) => asked,
        Carried::Nothing => return Ok(false),
        Carried::Proof(..) => return Ok(false),
    };
    match check(response)? {
        Carried::Proof(_, root) => if root.eq(&asked.root) {
            Ok(true)
        } else {
            Err(Discard::Unproven(Rejection::WrongRoot))
        },
        Carried::Nothing => Ok(false),
        Carried::Request(_) => Ok(false),
    }
}

/// Whether `response` proves that its object is part of the root `request` asked about.
/// `Ok(false)` if either message has no `inclusion/v1` data; `Err` if the requester must
/// discard the response.
pub fn included(request: &Envelope, response: &Envelope) -> (r: Result<bool, Discard>)
    ensures
        match response@.payload {
            SPayload::Response(x) => match spec_accept(request@, x) {
                Some(m) => r == Err::<bool, Discard>(Discard::Mismatch(m)),
                None => match spec_included(request@, response@) {
                    Some(b) => r == Ok::<bool, Discard>(b),
                    None => r matches Err(Discard::Invalid(_)) || r matches Err(
                        Discard::Unproven(_),
                    ),
                },
            },
            _ => r == Err::<bool, Discard>(Discard::Mismatch(Mismatch::WrongKind)),
        },
{
    let r = match &response.payload {
        Payload::Response(r) => r,
        _ => return Err(Discard::Mismatch(Mismatch::WrongKind)),
    };
    if let Err(m) = message::accept(request, r) {
        return Err(Discard::Mismatch(m));
    }
    proves(request, response)
}

} // verus!
