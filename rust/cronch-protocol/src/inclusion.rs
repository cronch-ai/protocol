//! The `inclusion/v1` extension: proofs that an object is part of another object, and requests
//! for such proofs.
//!
//! Verified, with each proof compared by its view, a sequence of `SLink`:
//!
//! - `Proof::verify` accepts exactly the proofs that are valid for the subject
//!   (`valid_proof`, the verification of inclusion-v1), and returns their root. Each rejection
//!   names the last link, counting from the subject, whose check fails.
//! - `Proof::from_chain` returns a valid proof whose root is the content hash of the chain's first
//!   object, and returns `None` only if some object in the chain refers to the next through no
//!   field that admits it.
//! - `Proof` and `Request` decoders never panic, return only well-formed values whose encoding
//!   the bytes are, and return every well-formed value from its encoding.
//! - The root of a valid proof is the content hash of a well-formed object only if the proof's
//!   first header is that object's header, unless SHA-256 has a collision
//!   (`theorem_root_header`).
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
use crate::header::Header;
use crate::header::SHeader;
#[cfg(verus_only)]
use crate::header::{
    header_hash, header_of, header_sv, lemma_header_of, lemma_header_wf,
    theorem_header_hash_injective, wf_header,
};
#[cfg(verus_only)]
use crate::lemmas::*;
use crate::message::{self, Call, Envelope, Mismatch, Outcome, Payload};
#[cfg(verus_only)]
use crate::message::{extension_data, spec_accept, strings, SCall, SEnvelope, SOutcome, SPayload};
use crate::object::{decode_value, entry, Object};
#[cfg(verus_only)]
use crate::object::{
    header_entries_of, lemma_wf_entries_index, lemma_wf_items_all, lemma_wf_items_index,
    sha256_collides, wf_object, SObject,
};
use crate::trusted::string_map_insert;
#[cfg(verus_only)]
use crate::trusted::{spec_sha256, string_map_view};
use crate::wire::{self, Fields};
#[cfg(verus_only)]
use crate::wire::{
    entry_lt, first, hash_sv, lemma_entries_determined, lemma_entry_lt_strict,
    lemma_hash_sv_injective, lemma_short_key_lt, lemma_text_sv_injective, lemma_wf_entries_sorted,
    text_sv, utf8,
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

/// A header field that holds the content hashes of other objects.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Field {
    Context,
    Deps,
    Goal,
    Holes,
}

/// One step of a path: a header, and the field in it that holds the next object's hash.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    pub header: Header,
    pub field: Field,
}

/// A proof that a subject is part of a root: the headers from the root down to the subject's
/// parent. The subject's own header is not included.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Proof {
    pub path: Vec<Link>,
}

/// Asks the responder to a `fetch` to prove that the fetched object is part of `root`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Request {
    pub root: Hash,
}

/// Why `Proof::verify` rejects a proof. Each index is the position of the failing link.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rejection {
    FieldNotInHeader(usize),
    HashNotInField(usize),
    WrongKind(usize),
    WrongRoot,
}

/// A link as a value.
pub struct SLink {
    pub header: SHeader,
    pub field: Field,
}

impl View for Link {
    type V = SLink;

    open spec fn view(&self) -> SLink {
        SLink { header: self.header@, field: self.field }
    }
}

pub open spec fn links_view(links: Seq<Link>) -> Seq<SLink> {
    links.map_values(|l: Link| l@)
}

impl View for Proof {
    type V = Seq<SLink>;

    open spec fn view(&self) -> Seq<SLink> {
        links_view(self.path@)
    }
}

// ---------------------------------------------------------------------------------------
// Verification, as inclusion-v1 specifies it

/// The content hashes that `field` holds in `header`, or `None` if `header` has no such field.
pub open spec fn field_hashes(field: Field, header: SHeader) -> Option<Set<Hash>> {
    match (field, header) {
        (Field::Context, SHeader::Goal { context, .. }) => Some(context),
        (Field::Context, SHeader::Definition { context, .. }) => Some(context),
        (Field::Goal, SHeader::Construction { goal, .. }) => Some(set![goal]),
        (Field::Holes, SHeader::Construction { holes, .. }) => Some(holes),
        (Field::Deps, SHeader::Construction { deps, .. }) => Some(deps),
        _ => None,
    }
}

/// Whether `field` admits an object of `child`'s kind: the table of reference fields.
pub open spec fn admits(field: Field, child: SHeader) -> bool {
    match (field, child) {
        (Field::Context, SHeader::Definition { .. }) => true,
        (Field::Context, SHeader::Construction { .. }) => true,
        (Field::Goal, SHeader::Goal { .. }) => true,
        (Field::Holes, SHeader::Goal { .. }) => true,
        (Field::Deps, SHeader::Construction { .. }) => true,
        (Field::Deps, SHeader::Definition { .. }) => true,
        _ => false,
    }
}

/// The checks of one link against the header after it: its field holds that header's content
/// hash, and admits that header's kind.
pub open spec fn link_holds(link: SLink, child: SHeader) -> bool {
    &&& field_hashes(link.field, link.header) matches Some(s)
    &&& s.contains(header_hash(child))
    &&& admits(link.field, child)
}

/// Whether `parent` refers to `child` through some field that admits it.
pub open spec fn links_to(parent: SHeader, child: SHeader) -> bool {
    exists|f: Field| #[trigger] link_holds(SLink { header: parent, field: f }, child)
}

/// Whether the i-th object of a chain refers to the next through some field that admits it.
pub open spec fn chain_links(chain: Seq<&Object>, i: int) -> bool {
    links_to(header_of(chain[i]@), header_of(chain[i + 1]@))
}

/// H(i): the header of the i-th link, or of the subject for i equal to the number of links.
pub open spec fn path_header(path: Seq<SLink>, subject: SHeader, i: int) -> SHeader {
    if i < path.len() {
        path[i].header
    } else {
        subject
    }
}

/// Whether every link holds of the header after it.
pub open spec fn holds_from(path: Seq<SLink>, subject: SHeader, i: int) -> bool {
    forall|j: int| i <= j < path.len() ==> #[trigger] link_holds(path[j], path_header(path, subject, j + 1))
}

/// A proof is valid for a subject if each of its links holds.
pub open spec fn valid_proof(path: Seq<SLink>, subject: SHeader) -> bool {
    holds_from(path, subject, 0)
}

/// The root of a proof for a subject: D(0), the content hash of H(0).
pub open spec fn proof_root(path: Seq<SLink>, subject: SHeader) -> Hash {
    header_hash(path_header(path, subject, 0))
}

/// What a rejection says: the link it names fails the check it names, and every link after it
/// holds.
pub open spec fn rejected(path: Seq<SLink>, subject: SHeader, r: Rejection) -> bool {
    match r {
        Rejection::FieldNotInHeader(i) => {
            &&& i < path.len()
            &&& field_hashes(path[i as int].field, path[i as int].header) is None
            &&& holds_from(path, subject, i + 1)
        },
        Rejection::HashNotInField(i) => {
            &&& i < path.len()
            &&& field_hashes(path[i as int].field, path[i as int].header) matches Some(s)
            &&& !s.contains(header_hash(path_header(path, subject, i + 1)))
            &&& holds_from(path, subject, i + 1)
        },
        Rejection::WrongKind(i) => {
            &&& i < path.len()
            &&& field_hashes(path[i as int].field, path[i as int].header) matches Some(s)
            &&& s.contains(header_hash(path_header(path, subject, i + 1)))
            &&& !admits(path[i as int].field, path_header(path, subject, i + 1))
            &&& holds_from(path, subject, i + 1)
        },
        Rejection::WrongRoot => false,
    }
}

// ---------------------------------------------------------------------------------------
// Proofs and requests as values

pub open spec fn field_name(field: Field) -> Seq<char> {
    match field {
        Field::Context => "context"@,
        Field::Deps => "deps"@,
        Field::Goal => "goal"@,
        Field::Holes => "holes"@,
    }
}

pub open spec fn link_entries(l: SLink) -> Seq<(Seq<u8>, SValue)> {
    seq![(utf8("field"), text_sv(field_name(l.field))), (utf8("header"), header_sv(l.header))]
}

pub open spec fn link_sv(l: SLink) -> SValue {
    SValue::Map(link_entries(l))
}

pub open spec fn links_sv(path: Seq<SLink>) -> SValue {
    SValue::Array(path.map_values(|l: SLink| link_sv(l)))
}

pub open spec fn proof_entries(path: Seq<SLink>) -> Seq<(Seq<u8>, SValue)> {
    seq![(utf8("path"), links_sv(path)), (utf8("type"), text_sv("inclusion_proof"@))]
}

pub open spec fn proof_sv(path: Seq<SLink>) -> SValue {
    SValue::Map(proof_entries(path))
}

pub open spec fn request_entries(root: Hash) -> Seq<(Seq<u8>, SValue)> {
    seq![(utf8("root"), hash_sv(root)), (utf8("type"), text_sv("inclusion_request"@))]
}

pub open spec fn request_sv(root: Hash) -> SValue {
    SValue::Map(request_entries(root))
}

/// A link's header is well formed, and has its field.
pub open spec fn wf_link(l: SLink) -> bool {
    wf_header(l.header) && field_hashes(l.field, l.header) is Some
}

pub open spec fn wf_links(path: Seq<SLink>) -> bool {
    forall|i: int| 0 <= i < path.len() ==> #[trigger] wf_link(path[i])
}

pub open spec fn wf_proof(path: Seq<SLink>) -> bool {
    path.len() < limit() && wf_links(path)
}

proof fn lemma_keys()
    ensures
        utf8("path") == seq![112u8, 97, 116, 104],
        utf8("type") == seq![116u8, 121, 112, 101],
        utf8("field") == seq![102u8, 105, 101, 108, 100],
        utf8("header") == seq![104u8, 101, 97, 100, 101, 114],
        utf8("root") == seq![114u8, 111, 111, 116],
        key_lt(utf8("path"), utf8("type")),
        key_lt(utf8("field"), utf8("header")),
        key_lt(utf8("root"), utf8("type")),
        wf_text(utf8("path")),
        wf_text(utf8("type")),
        wf_text(utf8("field")),
        wf_text(utf8("header")),
        wf_text(utf8("root")),
        wf_text(encode_utf8("inclusion_proof"@)),
        wf_text(encode_utf8("inclusion_request"@)),
        forall|f: Field| #[trigger] wf_text(encode_utf8(field_name(f))),
        "context"@ != "deps"@ && "context"@ != "goal"@ && "context"@ != "holes"@,
        "deps"@ != "goal"@ && "deps"@ != "holes"@ && "goal"@ != "holes"@,
{
    broadcast use vstd::string::group_string_axioms;

    reveal_strlit("path");
    reveal_strlit("type");
    reveal_strlit("field");
    reveal_strlit("header");
    reveal_strlit("root");
    reveal_strlit("inclusion_proof");
    reveal_strlit("inclusion_request");
    reveal_strlit("context");
    reveal_strlit("deps");
    reveal_strlit("goal");
    reveal_strlit("holes");
    assert(is_ascii("path"));
    assert(is_ascii("type"));
    assert(is_ascii("field"));
    assert(is_ascii("header"));
    assert(is_ascii("root"));
    assert(is_ascii("inclusion_proof"));
    assert(is_ascii("inclusion_request"));
    assert(is_ascii("context"));
    assert(is_ascii("deps"));
    assert(is_ascii("goal"));
    assert(is_ascii("holes"));
    assert(utf8("path") =~= seq![112u8, 97, 116, 104]);
    assert(utf8("type") =~= seq![116u8, 121, 112, 101]);
    assert(utf8("field") =~= seq![102u8, 105, 101, 108, 100]);
    assert(utf8("header") =~= seq![104u8, 101, 97, 100, 101, 114]);
    assert(utf8("root") =~= seq![114u8, 111, 111, 116]);
    lemma_short_key_lt(utf8("path"), utf8("type"));
    lemma_short_key_lt(utf8("field"), utf8("header"));
    lemma_short_key_lt(utf8("root"), utf8("type"));
    lemma_encode_utf8_valid("path"@);
    lemma_encode_utf8_valid("type"@);
    lemma_encode_utf8_valid("field"@);
    lemma_encode_utf8_valid("header"@);
    lemma_encode_utf8_valid("root"@);
    lemma_encode_utf8_valid("inclusion_proof"@);
    lemma_encode_utf8_valid("inclusion_request"@);
    lemma_encode_utf8_valid("context"@);
    lemma_encode_utf8_valid("deps"@);
    lemma_encode_utf8_valid("goal"@);
    lemma_encode_utf8_valid("holes"@);
    assert(encode_utf8("path"@) == utf8("path"));
    assert(encode_utf8("type"@) == utf8("type"));
    assert(encode_utf8("field"@) == utf8("field"));
    assert(encode_utf8("header"@) == utf8("header"));
    assert(encode_utf8("root"@) == utf8("root"));
    assert(encode_utf8("inclusion_proof"@) == utf8("inclusion_proof"));
    assert(encode_utf8("inclusion_request"@) == utf8("inclusion_request"));
    assert(encode_utf8("context"@) == utf8("context"));
    assert(encode_utf8("deps"@) == utf8("deps"));
    assert(encode_utf8("goal"@) == utf8("goal"));
    assert(encode_utf8("holes"@) == utf8("holes"));
    assert("context"@.len() == 7 && "deps"@.len() == 4 && "goal"@.len() == 4 && "holes"@.len() == 5);
    assert("deps"@[0] != "goal"@[0]);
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

proof fn lemma_link_wf(l: SLink, d: nat)
    requires
        d >= 3,
        wf_link(l),
    ensures
        wf(link_sv(l), d),
{
    lemma_keys();
    lemma_header_wf(l.header, (d - 1) as nat);
    assert(wf_text(encode_utf8(field_name(l.field))));
    lemma_wf_entries_2(link_entries(l), (d - 1) as nat);
}

proof fn lemma_proof_wf(path: Seq<SLink>)
    requires
        wf_proof(path),
    ensures
        wf(proof_sv(path), MAX_DEPTH as nat),
{
    let d = MAX_DEPTH as nat;
    lemma_keys();
    let xs = path.map_values(|l: SLink| link_sv(l));
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] wf(xs[i], (d - 2) as nat) by {
        assert(wf_link(path[i]));
        lemma_link_wf(path[i], (d - 2) as nat);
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
// Fields

impl Field {
    pub fn as_str(self) -> (s: &'static str)
        ensures
            s@ == field_name(self),
    {
        match self {
            Field::Context => "context",
            Field::Deps => "deps",
            Field::Goal => "goal",
            Field::Holes => "holes",
        }
    }

    /// The field named `s`.
    fn named(s: &str) -> (r: Option<Field>)
        ensures
            r matches Some(f) ==> field_name(f) == s@,
            forall|f: Field| field_name(f) == s@ ==> r == Some(f),
    {
        proof {
            lemma_keys();
        }
        if wire::str_eq(s, "context") {
            Some(Field::Context)
        } else if wire::str_eq(s, "deps") {
            Some(Field::Deps)
        } else if wire::str_eq(s, "goal") {
            Some(Field::Goal)
        } else if wire::str_eq(s, "holes") {
            Some(Field::Holes)
        } else {
            None
        }
    }

    /// Whether `header` has this field.
    fn is_in(self, header: &Header) -> (r: bool)
        ensures
            r == field_hashes(self, header@) is Some,
    {
        match (self, header) {
            (Field::Context, Header::Goal { .. }) => true,
            (Field::Context, Header::Definition { .. }) => true,
            (Field::Goal, Header::Construction { .. }) => true,
            (Field::Holes, Header::Construction { .. }) => true,
            (Field::Deps, Header::Construction { .. }) => true,
            _ => false,
        }
    }

    /// Whether this field holds `hash` in `header`, or `None` if `header` has no such field.
    fn holds(self, header: &Header, hash: &Hash) -> (r: Option<bool>)
        ensures
            match field_hashes(self, header@) {
                Some(s) => r == Some(s.contains(*hash)),
                None => r is None,
            },
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;

        match (self, header) {
            (Field::Context, Header::Goal { context, .. }) => Some(context.contains(hash)),
            (Field::Context, Header::Definition { context, .. }) => Some(context.contains(hash)),
            (Field::Goal, Header::Construction { goal, .. }) => {
                let r = goal.eq(hash);
                assert(set![*goal].contains(*hash) == (*goal == *hash));
                Some(r)
            },
            (Field::Holes, Header::Construction { holes, .. }) => Some(holes.contains(hash)),
            (Field::Deps, Header::Construction { deps, .. }) => Some(deps.contains(hash)),
            _ => None,
        }
    }

    /// Whether this field can hold the hash of an object of `child`'s kind.
    fn can_hold(self, child: &Header) -> (r: bool)
        ensures
            r == admits(self, child@),
    {
        match (self, child) {
            (Field::Context, Header::Definition { .. }) => true,
            (Field::Context, Header::Construction { .. }) => true,
            (Field::Goal, Header::Goal { .. }) => true,
            (Field::Holes, Header::Goal { .. }) => true,
            (Field::Deps, Header::Construction { .. }) => true,
            (Field::Deps, Header::Definition { .. }) => true,
            _ => false,
        }
    }

    /// Whether a link of `parent` through this field holds of `child`, whose content hash is
    /// `child_hash`.
    fn links(self, parent: &Header, child: &Header, child_hash: &Hash) -> (r: bool)
        requires
            *child_hash == header_hash(child@),
        ensures
            r == link_holds(SLink { header: parent@, field: self }, child@),
    {
        self.can_hold(child) && self.holds(parent, child_hash) == Some(true)
    }

    /// The first of the fields, in the order `holes`, `goal`, `deps`, `context`, through which
    /// `parent` links to `child`.
    fn linking(parent: &Header, child: &Header, child_hash: &Hash) -> (r: Option<Field>)
        requires
            *child_hash == header_hash(child@),
        ensures
            r matches Some(f) ==> link_holds(SLink { header: parent@, field: f }, child@),
            r is None ==> !links_to(parent@, child@),
    {
        if Field::Holes.links(parent, child, child_hash) {
            Some(Field::Holes)
        } else if Field::Goal.links(parent, child, child_hash) {
            Some(Field::Goal)
        } else if Field::Deps.links(parent, child, child_hash) {
            Some(Field::Deps)
        } else if Field::Context.links(parent, child, child_hash) {
            Some(Field::Context)
        } else {
            proof {
                assert forall|f: Field| !link_holds(SLink { header: parent@, field: f }, child@) by {
                    match f {
                        Field::Holes => {},
                        Field::Goal => {},
                        Field::Deps => {},
                        Field::Context => {},
                    }
                }
            }
            None
        }
    }
}

// ---------------------------------------------------------------------------------------
// Proofs

impl Proof {
    /// Builds the proof for `chain`, which runs from the root to the subject. Returns `None` if
    /// some object in `chain` does not hold the hash of the object after it.
    pub fn from_chain(chain: &[&Object]) -> (r: Option<Proof>)
        ensures
            chain@.len() > 0 ==> match r {
                Some(p) => {
                    &&& p@.len() + 1 == chain@.len()
                    &&& forall|i: int|
                        0 <= i < p@.len() ==> #[trigger] p@[i].header == header_of(chain@[i]@)
                    &&& valid_proof(p@, header_of(chain@.last()@))
                    &&& proof_root(p@, header_of(chain@.last()@))@ == spec_sha256(
                        enc(SValue::Map(header_entries_of(chain@[0]@))),
                    )@
                },
                None => exists|i: int| 0 <= i < chain@.len() - 1 && !#[trigger] chain_links(chain@, i),
            },
    {
        let n = chain.len();
        if n == 0 {
            return Some(Proof { path: Vec::new() });
        }
        let mut path: Vec<Link> = Vec::new();
        let mut parent = Header::of_object(chain[0]);
        let mut i: usize = 1;
        while i < n
            invariant
                1 <= i <= n,
                n == chain@.len(),
                path@.len() == i - 1,
                parent@ == header_of(chain@[i - 1]@),
                forall|j: int| 0 <= j < i - 1 ==> #[trigger] path@[j].header@ == header_of(chain@[j]@),
                forall|j: int|
                    0 <= j < i - 1 ==> link_holds(
                        #[trigger] path@[j]@,
                        header_of(chain@[j + 1]@),
                    ),
            decreases n - i,
        {
            let child = Header::of_object(chain[i]);
            let child_hash = child.content_hash();
            let field = match Field::linking(&parent, &child, &child_hash) {
                Some(f) => f,
                None => {
                    proof {
                        let k = (i - 1) as int;
                        assert(!chain_links(chain@, k));
                    }
                    return None;
                },
            };
            path.push(Link { header: parent, field });
            parent = child;
            i = i + 1;
        }
        let r = Proof { path };
        proof {
            let s = header_of(chain@.last()@);
            assert forall|i: int| 0 <= i < r@.len() implies #[trigger] r@[i].header == header_of(
                chain@[i]@,
            ) by {
                assert(r@[i] == path@[i]@);
            }
            assert forall|j: int| 0 <= j < r@.len() implies #[trigger] link_holds(
                r@[j],
                path_header(r@, s, j + 1),
            ) by {
                assert(r@[j] == path@[j]@);
                if j + 1 < r@.len() {
                    assert(r@[j + 1] == path@[j + 1]@);
                }
            }
            lemma_header_of(chain@[0]@);
            if r@.len() > 0 {
                assert(r@[0] == path@[0]@);
            }
        }
        Some(r)
    }

    /// Checks the proof against `subject` and returns the content hash of the root.
    pub fn verify(&self, subject: &Header) -> (r: Result<Hash, Rejection>)
        ensures
            r matches Ok(h) ==> valid_proof(self@, subject@) && h == proof_root(self@, subject@),
            valid_proof(self@, subject@) ==> r is Ok,
            r matches Err(e) ==> rejected(self@, subject@, e),
    {
        let n = self.path.len();
        let mut i = n;
        let mut child: &Header = subject;
        while i > 0
            invariant
                i <= n,
                n == self@.len(),
                child@ == path_header(self@, subject@, i as int),
                holds_from(self@, subject@, i as int),
            decreases i,
        {
            let link = &self.path[i - 1];
            proof {
                assert(link@ == self@[i - 1]);
            }
            let hash = child.content_hash();
            proof {
                if valid_proof(self@, subject@) {
                    assert(link_holds(self@[i - 1], path_header(self@, subject@, (i - 1) + 1)));
                }
            }
            match link.field.holds(&link.header, &hash) {
                None => return Err(Rejection::FieldNotInHeader(i - 1)),
                Some(false) => return Err(Rejection::HashNotInField(i - 1)),
                Some(true) => {},
            }
            if !link.field.can_hold(child) {
                return Err(Rejection::WrongKind(i - 1));
            }
            proof {
                assert(link_holds(self@[i - 1], path_header(self@, subject@, i as int)));
                assert forall|j: int| i - 1 <= j < self@.len() implies #[trigger] link_holds(
                    self@[j],
                    path_header(self@, subject@, j + 1),
                ) by {
                    if j >= i {
                    }
                }
            }
            child = &link.header;
            i = i - 1;
        }
        Ok(child.content_hash())
    }

    /// Checks the proof against `subject` and the expected `root`.
    pub fn verify_root(&self, subject: &Header, root: &Hash) -> (r: Result<(), Rejection>)
        ensures
            r is Ok <==> valid_proof(self@, subject@) && proof_root(self@, subject@) == *root,
            r == Err::<(), Rejection>(Rejection::WrongRoot) ==> valid_proof(self@, subject@),
            r matches Err(e) ==> e == Rejection::WrongRoot || rejected(self@, subject@, e),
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
            forall|p: Seq<SLink>|
                wf_proof(p) && bytes@ == #[trigger] enc(proof_sv(p)) ==> (r matches Ok(x) && x@
                    == p),
    {
        proof {
            assert forall|p: Seq<SLink>| wf_proof(p) implies wf(proof_sv(p), MAX_DEPTH as nat) by {
                lemma_proof_wf(p);
            }
        }
        let value = decode_value(bytes)?;
        proof {
            assert forall|p: Seq<SLink>| wf_proof(p) && bytes@ == #[trigger] enc(proof_sv(p)) implies view_value(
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
        let mut links: Vec<Value> = Vec::new();
        let mut i: usize = 0;
        while i < self.path.len()
            invariant
                i <= self.path@.len(),
                links@.len() == i,
                forall|j: int| 0 <= j < i ==> view_value(#[trigger] links@[j]) == link_sv(self@[j]),
            decreases self.path@.len() - i,
        {
            links.push(link_value(&self.path[i]));
            i = i + 1;
        }
        proof {
            lemma_view_items_index(links@);
            assert(view_items(links@) =~= self@.map_values(|l: SLink| link_sv(l)));
        }
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("path", Value::Array(links)));
        entries.push(entry("type", wire::text("inclusion_proof")));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= proof_entries(self@));
        }
        Value::Map(entries)
    }

    fn from_value(value: Value) -> (r: Result<Proof, Error>)
        ensures
            r matches Ok(p) ==> forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> wf_proof(p@) && view_value(value) == proof_sv(p@),
            forall|p: Seq<SLink>|
                wf_links(p) && view_value(value) == #[trigger] proof_sv(p) ==> (r matches Ok(x) && x@
                    == p),
    {
        let ghost v = view_value(value);
        proof {
            lemma_keys();
            assert forall|p: Seq<SLink>| v == #[trigger] proof_sv(p) implies first(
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
        let path = links(items)?;
        f.finish()?;
        let r = Proof { path };
        proof {
            assert(orig.len() == 2);
            assert(orig.contains((utf8("path"), pv)));
            assert(orig.contains((utf8("type"), text_sv("inclusion_proof"@))));
            assert forall|d: nat| #[trigger] wf(v, d) implies wf_proof(r@) && v == proof_sv(r@) by {
                let e = proof_entries(r@);
                lemma_wf_entries_sorted(orig, (d - 1) as nat);
                lemma_wf_entries_index(orig, (d - 1) as nat);
                let k = choose|k: int| 0 <= k < orig.len() && orig[k] == (utf8("path"), pv);
                assert(wf(orig[k].1, (d - 1) as nat));
                assert(pv == links_sv(r@));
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

/// A link as a value.
fn link_value(link: &Link) -> (v: Value)
    ensures
        view_value(v) == link_sv(link@),
{
    let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
    entries.push(entry("field", wire::text(link.field.as_str())));
    entries.push(entry("header", link.header.to_value()));
    proof {
        lemma_view_entries_index(entries@);
        assert(view_entries(entries@) =~= link_entries(link@));
    }
    Value::Map(entries)
}

/// `x` is the value of `l`, and `l` is well formed, if `x` is well formed.
#[verifier::opaque]
spec fn reads_as(x: SValue, l: SLink) -> bool {
    forall|d: nat| #[trigger] wf(x, d) ==> wf_link(l) && x == link_sv(l)
}

proof fn lemma_item(xs: Seq<SValue>, p: Seq<SLink>, k: int)
    requires
        wf_links(p),
        SValue::Array(xs) == links_sv(p),
        0 <= k < xs.len(),
    ensures
        p.len() == xs.len(),
        wf_link(p[k]),
        xs[k] == link_sv(p[k]),
{
    assert(p.map_values(|l: SLink| link_sv(l))[k] == xs[k]);
}

proof fn lemma_link_sv_injective(a: SLink, b: SLink)
    requires
        link_sv(a) == link_sv(b),
    ensures
        a == b,
{
    lemma_keys();
    let (ea, eb) = (link_entries(a), link_entries(b));
    assert(ea[0] == eb[0] && ea[1] == eb[1]);
    lemma_text_sv_injective(field_name(a.field), field_name(b.field));
    crate::header::lemma_headers_injective(a.header, b.header);
}

/// The links of a path, in order.
fn links(items: Vec<Value>) -> (r: Result<Vec<Link>, Error>)
    ensures
        r matches Ok(ls) ==> forall|d: nat| #[trigger]
            wf(SValue::Array(view_items(items@)), d) ==> wf_proof(links_view(ls@))
                && SValue::Array(view_items(items@)) == links_sv(links_view(ls@)),
        forall|p: Seq<SLink>|
            wf_links(p) && SValue::Array(view_items(items@)) == #[trigger] links_sv(p) ==> (r matches Ok(
                x,
            ) && links_view(x@) == p),
{
    let ghost orig = items@;
    let ghost n = items@.len() as int;
    let ghost xs = view_items(items@);
    let ghost has = exists|p: Seq<SLink>| wf_links(p) && SValue::Array(xs) == #[trigger] links_sv(p);
    let ghost p0 = choose|p: Seq<SLink>| wf_links(p) && SValue::Array(xs) == #[trigger] links_sv(p);
    proof {
        lemma_view_items_index(items@);
        assert forall|p: Seq<SLink>| wf_links(p) && SValue::Array(xs) == #[trigger] links_sv(p) implies has by {}
        if has {
            assert forall|j: int| 0 <= j < n implies #[trigger] xs[j] == link_sv(p0[j]) && wf_link(p0[j]) by {
                lemma_item(xs, p0, j);
            }
            if n > 0 {
                lemma_item(xs, p0, 0);
            } else {
                assert(p0.map_values(|l: SLink| link_sv(l)).len() == 0);
            }
        }
    }
    let mut rest = wire::reversed(items);
    let mut out: Vec<Link> = Vec::new();
    loop
        invariant
            0 <= out@.len() <= n,
            orig.len() == n,
            xs.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] xs[j] == view_value(orig[j]),
            rest@ == orig.subrange(out@.len() as int, n).reverse(),
            orig == items@,
            forall|j: int| 0 <= j < out@.len() ==> reads_as(xs[j], #[trigger] out@[j]@),
            has ==> wf_links(p0) && SValue::Array(xs) == links_sv(p0),
            xs == view_items(orig),
            has <==> exists|p: Seq<SLink>| wf_links(p) && SValue::Array(xs) == #[trigger] links_sv(p),
            has ==> p0.len() == n,
            has ==> forall|j: int| 0 <= j < n ==> #[trigger] xs[j] == link_sv(p0[j]) && wf_link(p0[j]),
            has ==> forall|j: int| 0 <= j < out@.len() ==> #[trigger] out@[j]@ == p0[j],
        ensures
            out@.len() == n,
        decreases n - out@.len(),
    {
        let item = match rest.pop() {
            Some(item) => item,
            None => {
                proof {
                    assert(orig.subrange(out@.len() as int, n).len() == 0);
                }
                break;
            },
        };
        let ghost k = out@.len() as int;
        proof {
            assert(orig.subrange(k, n).reverse().last() == orig[k]);
            assert(rest@ =~= orig.subrange(k + 1, n).reverse());
            assert(item == orig[k]);
            assert(view_value(item) == xs[k]);
            if has {
                lemma_item(xs, p0, k);
            }
        }
        let ghost iv = view_value(item);
        let l = match link(item) {
            Ok(l) => l,
            Err(e) => {
                proof {
                    assert forall|p: Seq<SLink>|
                        !(wf_links(p) && SValue::Array(xs) == #[trigger] links_sv(p)) by {
                        if wf_links(p) && SValue::Array(xs) == links_sv(p) {
                            lemma_item(xs, p, k);
                        }
                    }
                }
                return Err(e);
            },
        };
        proof {
            reveal(reads_as);
            assert(reads_as(xs[k], l@));
            if has {
                assert(xs[k] == link_sv(p0[k]) && wf_link(p0[k]));
            }
        }
        let ghost before = out@;
        out.push(l);
        proof {
            assert forall|j: int| 0 <= j < out@.len() implies reads_as(xs[j], #[trigger] out@[j]@) by {
                if j < k {
                    assert(out@[j] == before[j]);
                }
            }
            if has {
                assert forall|j: int| 0 <= j < out@.len() implies #[trigger] out@[j]@ == p0[j] by {
                    if j < k {
                        assert(out@[j] == before[j]);
                    }
                }
            }
        }
    }
    proof {
        reveal(reads_as);
        assert forall|d: nat| #[trigger] wf(SValue::Array(xs), d) implies wf_proof(links_view(out@))
            && SValue::Array(xs) == links_sv(links_view(out@)) by {
            lemma_wf_items_index(xs, (d - 1) as nat);
            let lv = links_view(out@);
            let mv = lv.map_values(|l: SLink| link_sv(l));
            assert forall|j: int| 0 <= j < n implies wf_link(#[trigger] lv[j]) && mv[j] == xs[j] by {
                assert(wf(xs[j], (d - 1) as nat));
                assert(reads_as(xs[j], out@[j]@));
                assert(lv[j] == out@[j]@);
                assert(mv[j] == link_sv(lv[j]));
            }
            assert forall|j: int| 0 <= j < n implies #[trigger] mv[j] == xs[j] by {
                assert(lv[j] == lv[j]);
            }
            assert(mv.len() == xs.len());
            assert(mv =~= xs);
        }
        if has {
            assert(links_view(out@) =~= p0);
        }
        assert forall|p: Seq<SLink>|
            wf_links(p) && SValue::Array(xs) == #[trigger] links_sv(p) implies links_view(out@) == p by {
            assert(p.len() == n) by {
                assert(p.map_values(|l: SLink| link_sv(l)).len() == n);
            }
            assert forall|j: int| 0 <= j < n implies p[j] == p0[j] by {
                lemma_item(xs, p, j);
                lemma_link_sv_injective(p[j], p0[j]);
            }
            assert(p =~= p0);
        }
    }
    Ok(out)
}

// In a solver of its own: in the module's shared one it is unstable.
#[verifier::spinoff_prover]
fn link(value: Value) -> (r: Result<Link, Error>)
    ensures
        r matches Ok(l) ==> forall|d: nat| #[trigger]
            wf(view_value(value), d) ==> wf_link(l@) && view_value(value) == link_sv(l@),
        forall|l: SLink|
            wf_link(l) && view_value(value) == #[trigger] link_sv(l) ==> (r matches Ok(x) && x@ == l),
{
    let ghost v = view_value(value);
    let entries = match value {
        Value::Map(entries) => entries,
        _ => return Err(Error::Invalid("a link isn't a map")),
    };
    proof {
        lemma_keys();
        assert forall|l: SLink| v == #[trigger] link_sv(l) implies first(
            link_entries(l),
            utf8("header"),
            1,
        ) && link_entries(l).remove(1) == seq![link_entries(l)[0]] && first(
            seq![link_entries(l)[0]],
            utf8("field"),
            0,
        ) && seq![link_entries(l)[0]].remove(0) == Seq::<(Seq<u8>, SValue)>::empty() by {
            assert(link_entries(l).remove(1) =~= seq![link_entries(l)[0]]);
            assert(seq![link_entries(l)[0]].remove(0) =~= Seq::<(Seq<u8>, SValue)>::empty());
        }
    }
    let mut f = Fields::untyped(entries);
    let ghost orig = f.orig@;
    let header = f.required("header")?;
    let ghost hv = view_value(header);
    let field = f.required("field")?;
    let ghost fv = view_value(field);
    let rest = f.into_entries();
    proof {
        lemma_view_entries_index(rest@);
    }
    if !rest.is_empty() {
        return Err(Error::Invalid("a link has an unknown key"));
    }
    proof {
        assert forall|d: nat| #[trigger] wf(v, d) implies wf(hv, (d - 1) as nat) by {
            lemma_wf_entries_index(orig, (d - 1) as nat);
            let k = choose|k: int| 0 <= k < orig.len() && orig[k] == (utf8("header"), hv);
            assert(wf(orig[k].1, (d - 1) as nat));
        }
        assert forall|l: SLink| wf_link(l) && v == #[trigger] link_sv(l) implies hv == header_sv(
            l.header,
        ) && fv == text_sv(field_name(l.field)) by {}
    }
    let header = Header::from_value(header)?;
    let name = wire::to_text(field)?;
    let field = match Field::named(name.as_str()) {
        Some(field) => field,
        None => return Err(Error::Invalid("unknown link field")),
    };
    if !field.is_in(&header) {
        return Err(Error::Invalid("link field not in its header"));
    }
    let r = Link { header, field };
    proof {
        assert forall|d: nat| #[trigger] wf(v, d) implies wf_link(r@) && v == link_sv(r@) by {
            assert(wf(hv, (d - 1) as nat));
            let e = link_entries(r@);
            assert(orig.len() == 2);
            assert(orig.contains(e[0]));
            assert(orig.contains(e[1]));
            lemma_wf_entries_sorted(orig, (d - 1) as nat);
            lemma_entry_lt_strict();
            assert(entry_lt()(e[0], e[1]));
            assert(sorted_by(e, entry_lt()));
            lemma_entries_determined(orig, e);
        }
    }
    Ok(r)
}

// ---------------------------------------------------------------------------------------
// Requests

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
// What a proof shows

/// If the root of a valid proof is the content hash of a well-formed object, the proof's first
/// header (the subject's, if the proof is empty) is that object's header, unless SHA-256 has a
/// collision. Each link then holds the content hash of the header after it, so the object
/// refers, through the proof's fields, to an object whose header is the next, and so down to
/// the subject.
pub proof fn theorem_root_header(path: Seq<SLink>, subject: SHeader, root: SObject)
    requires
        valid_proof(path, subject),
        wf_links(path),
        wf_header(subject),
        wf_object(root),
        proof_root(path, subject)@ == spec_sha256(enc(SValue::Map(header_entries_of(root))))@,
    ensures
        path_header(path, subject, 0) == header_of(root) || sha256_collides(),
{
    lemma_header_of(root);
    let h0 = path_header(path, subject, 0);
    if path.len() > 0 {
        assert(wf_link(path[0]));
    }
    theorem_header_hash_injective(h0, header_of(root));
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
    Proof(Seq<SLink>, Hash),
    /// The message is discarded: its data is malformed, or on a message that cannot carry it.
    Invalid,
    /// The message is discarded: its proof does not hold for its subject.
    Unproven,
}

/// The subject of a message: a `solve`'s goal, a response's object, or a delivered object.
pub open spec fn spec_subject(p: SPayload) -> Option<SHeader> {
    match p {
        SPayload::Call(SCall::Solve(g)) => Some(header_of(SObject::Goal(g))),
        SPayload::Response(r) => match r.result {
            SOutcome::Object(o) => Some(header_of(o)),
            _ => None,
        },
        SPayload::Object(o) => Some(header_of(o)),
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
                Some(s) => if exists|p: Seq<SLink>| wf_proof(p) && b == #[trigger] enc(proof_sv(p)) {
                    let p = choose|p: Seq<SLink>| wf_proof(p) && b == #[trigger] enc(proof_sv(p));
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

/// The header of the object a message carries: a solve's goal, a response's object, or a
/// delivered object. `None` for a fetch or a response without an object.
pub fn subject(envelope: &Envelope) -> (r: Option<Header>)
    ensures
        match spec_subject(envelope@.payload) {
            Some(s) => r matches Some(h) && h@ == s,
            None => r is None,
        },
{
    match &envelope.payload {
        Payload::Call(Call::Solve(goal)) => Some(Header::of_goal(goal)),
        Payload::Call(Call::Fetch(_)) => None,
        Payload::Call(Call::Extension(_)) => None,
        Payload::Response(r) => match &r.result {
            Outcome::Object(o) => Some(Header::of_object(o)),
            Outcome::NotFound => None,
            Outcome::Failure(_) => None,
            Outcome::Extension(_) => None,
        },
        Payload::Object(o) => Some(Header::of_object(o)),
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
        let c = choose|p: Seq<SLink>| wf_proof(p) && b == #[trigger] enc(proof_sv(p));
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
