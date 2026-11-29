//! Headers. A header is an object with each byte-string part replaced by its hash and each hole
//! by its content hash. An object's content hash is the hash of its header's encoding.
//!
//! Verified, with each header compared by its view (`SHeader`):
//!
//! - `encode` gives the header's canonical value, `header_sv`.
//! - `decode` never panics, returns only well-formed headers whose encoding the bytes are, and
//!   returns every well-formed header from its encoding.
//! - `Header::from(&o)` is the header that `o.content_hash()` hashes, so the two content hashes
//!   are equal (`Header::of_object`).
//! - Distinct well-formed headers have distinct content hashes, unless SHA-256 has a collision
//!   (`theorem_header_hash_injective`).

#[cfg(verus_only)]
use crate::cbor::spec::*;
use crate::cbor::{self, Value};
#[cfg(verus_only)]
use crate::cbor::{theorems::theorem_injective, value::*};
use crate::error::Error;
use crate::hash::Hash;
#[cfg(verus_only)]
use crate::hash::{multihash, spec_hash_of};
#[cfg(verus_only)]
use crate::lemmas::*;
use crate::object::{decode_value, entry, object_fields, Construction, Definition, Goal, Object};
#[cfg(verus_only)]
use crate::object::{
    header_entries_of, lemma_construction_keys, lemma_keys, lemma_multihash_injective,
    lemma_object_bounds, lemma_object_entries_injective, lemma_object_rest, lemma_object_wf,
    lemma_wf_entries_5, object_entries, sha256_collides, sha256_collision, wf_object, SObject,
};
#[cfg(verus_only)]
use crate::trusted::spec_sha256;
use crate::wire::{self, Fields};
#[cfg(verus_only)]
use crate::wire::{
    entry_lt, first, hash_set_sv, hash_sv, lemma_entries_determined, lemma_entry_lt_strict,
    lemma_hash_set_sv_injective, lemma_hash_set_wf, lemma_hash_sv_injective,
    lemma_wf_entries_sorted, text_sv, utf8,
};
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::encode_utf8;

verus! {

broadcast use {
    crate::hash::lemma_hash_obeys_cmp,
    crate::hash::lemma_hash_view_injective,
    crate::hash::lemma_hash_len,
    crate::hash::lemma_spec_hash_of,
};

/// The header of a goal, a construction or a definition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Header {
    Goal {
        spec_lang: String,
        /// The digest of the goal's `spec`.
        spec: Hash,
        context: BTreeSet<Hash>,
    },
    Construction {
        goal: Hash,
        /// The digest of the construction's `term`.
        term: Hash,
        /// The content hashes of the construction's holes.
        holes: BTreeSet<Hash>,
        deps: BTreeSet<Hash>,
    },
    Definition {
        spec_lang: String,
        /// The digest of the definition's `body`.
        body: Hash,
        context: BTreeSet<Hash>,
    },
}

/// A header as a value.
pub enum SHeader {
    Goal { spec_lang: Seq<char>, spec: Hash, context: Set<Hash> },
    Construction { goal: Hash, term: Hash, holes: Set<Hash>, deps: Set<Hash> },
    Definition { spec_lang: Seq<char>, body: Hash, context: Set<Hash> },
}

impl View for Header {
    type V = SHeader;

    open spec fn view(&self) -> SHeader {
        match self {
            Header::Goal { spec_lang, spec, context } => SHeader::Goal {
                spec_lang: spec_lang@,
                spec: *spec,
                context: context@,
            },
            Header::Construction { goal, term, holes, deps } => SHeader::Construction {
                goal: *goal,
                term: *term,
                holes: holes@,
                deps: deps@,
            },
            Header::Definition { spec_lang, body, context } => SHeader::Definition {
                spec_lang: spec_lang@,
                body: *body,
                context: context@,
            },
        }
    }
}

/// A header's entries, in canonical key order.
pub open spec fn header_entries(h: SHeader) -> Seq<(Seq<u8>, SValue)> {
    match h {
        SHeader::Goal { spec_lang, spec, context } => object_entries(
            (utf8("spec"), hash_sv(spec)),
            "goal"@,
            context,
            spec_lang,
        ),
        SHeader::Construction { goal, term, holes, deps } => construction_header(
            goal,
            term,
            holes,
            deps,
        ),
        SHeader::Definition { spec_lang, body, context } => object_entries(
            (utf8("body"), hash_sv(body)),
            "definition"@,
            context,
            spec_lang,
        ),
    }
}

pub open spec fn construction_header(
    goal: Hash,
    term: Hash,
    holes: Set<Hash>,
    deps: Set<Hash>,
) -> Seq<(Seq<u8>, SValue)> {
    seq![
        (utf8("deps"), hash_set_sv(deps)),
        (utf8("goal"), hash_sv(goal)),
        (utf8("term"), hash_sv(term)),
        (utf8("type"), text_sv("construction"@)),
        (utf8("holes"), hash_set_sv(holes)),
    ]
}

pub open spec fn header_sv(h: SHeader) -> SValue {
    SValue::Map(header_entries(h))
}

/// The digest of a header's content hash.
pub open spec fn header_digest(h: SHeader) -> Seq<u8> {
    spec_sha256(enc(header_sv(h)))@
}

/// A header's content hash.
pub open spec fn header_hash(h: SHeader) -> Hash {
    spec_hash_of(enc(header_sv(h)))
}

pub open spec fn header_kind(h: SHeader) -> Seq<char> {
    match h {
        SHeader::Goal { .. } => "goal"@,
        SHeader::Construction { .. } => "construction"@,
        SHeader::Definition { .. } => "definition"@,
    }
}

/// Where `"type"` is among a header's entries.
pub open spec fn header_type_index(h: SHeader) -> int {
    match h {
        SHeader::Construction { .. } => 3,
        _ => 1,
    }
}

/// A `spec_lang` is not empty, and no length reaches 2^64.
pub open spec fn wf_header(h: SHeader) -> bool {
    match h {
        SHeader::Goal { spec_lang, context, .. } | SHeader::Definition {
            spec_lang,
            context,
            ..
        } => {
            &&& spec_lang.len() > 0
            &&& encode_utf8(spec_lang).len() < limit()
            &&& context.len() < limit()
        },
        SHeader::Construction { holes, deps, .. } => holes.len() < limit() && deps.len() < limit(),
    }
}

/// The header of an object.
pub open spec fn header_of(o: SObject) -> SHeader {
    match o {
        SObject::Goal(g) => SHeader::Goal {
            spec_lang: g.spec_lang,
            spec: spec_hash_of(g.spec),
            context: g.context,
        },
        SObject::Construction(c) => SHeader::Construction {
            goal: c.goal,
            term: spec_hash_of(c.term),
            holes: c.holes.dom(),
            deps: c.deps,
        },
        SObject::Definition(d) => SHeader::Definition {
            spec_lang: d.spec_lang,
            body: spec_hash_of(d.body),
            context: d.context,
        },
    }
}

/// `header_of(o)` is the header whose encoding `o.header()` is, and is well formed if `o` is.
pub proof fn lemma_header_of(o: SObject)
    ensures
        header_entries(header_of(o)) == header_entries_of(o),
        wf_object(o) ==> wf_header(header_of(o)),
{
    match o {
        SObject::Construction(c) => {
            assert(header_entries(header_of(o)) =~= header_entries_of(o));
        },
        _ => {},
    }
}

pub(crate) proof fn lemma_header_wf(h: SHeader, d: nat)
    requires
        d >= 2,
        wf_header(h),
    ensures
        wf(header_sv(h), d),
{
    match h {
        SHeader::Goal { spec_lang, spec, context } => {
            lemma_object_wf((utf8("spec"), hash_sv(spec)), "goal"@, context, spec_lang, d);
        },
        SHeader::Construction { goal, term, holes, deps } => {
            lemma_construction_keys();
            lemma_hash_set_wf(deps, (d - 1) as nat);
            lemma_hash_set_wf(holes, (d - 1) as nat);
            let es = header_entries(h);
            lemma_wf_entries_5(es, (d - 1) as nat);
            assert(wf(es[1].1, (d - 1) as nat));
            assert(wf(es[2].1, (d - 1) as nat));
            assert(wf_text(es[3].1->Text_0));
        },
        SHeader::Definition { spec_lang, body, context } => {
            lemma_object_wf((utf8("body"), hash_sv(body)), "definition"@, context, spec_lang, d);
        },
    }
}

proof fn lemma_type_entry(h: SHeader)
    ensures
        first(header_entries(h), utf8("type"), header_type_index(h)),
        header_entries(h)[header_type_index(h)].1 == text_sv(header_kind(h)),
{
    match h {
        SHeader::Goal { spec_lang, spec, context } => {
            lemma_object_rest((utf8("spec"), hash_sv(spec)), "goal"@, context, spec_lang)
        },
        SHeader::Construction { goal, term, holes, deps } => lemma_construction_rest(
            goal,
            term,
            holes,
            deps,
        ),
        SHeader::Definition { spec_lang, body, context } => {
            lemma_object_rest((utf8("body"), hash_sv(body)), "definition"@, context, spec_lang)
        },
    }
}

/// The rest of a construction header's entries, once `"type"` is taken, and the order the
/// reader takes them in.
proof fn lemma_construction_rest(goal: Hash, term: Hash, holes: Set<Hash>, deps: Set<Hash>)
    ensures
        ({
            let es = construction_header(goal, term, holes, deps);
            let rest = es.remove(3);
            &&& first(es, utf8("type"), 3)
            &&& rest == seq![es[0], es[1], es[2], es[4]]
            &&& first(rest, utf8("goal"), 1)
            &&& rest.remove(1) == seq![es[0], es[2], es[4]]
            &&& first(seq![es[0], es[2], es[4]], utf8("term"), 1)
            &&& seq![es[0], es[2], es[4]].remove(1) == seq![es[0], es[4]]
            &&& first(seq![es[0], es[4]], utf8("holes"), 1)
            &&& seq![es[0], es[4]].remove(1) == seq![es[0]]
            &&& first(seq![es[0]], utf8("deps"), 0)
            &&& seq![es[0]].remove(0) == Seq::<(Seq<u8>, SValue)>::empty()
        }),
{
    lemma_keys();
    let es = construction_header(goal, term, holes, deps);
    let rest = es.remove(3);
    assert(rest =~= seq![es[0], es[1], es[2], es[4]]);
    assert(rest.remove(1) =~= seq![es[0], es[2], es[4]]);
    assert(seq![es[0], es[2], es[4]].remove(1) =~= seq![es[0], es[4]]);
    assert(seq![es[0], es[4]].remove(1) =~= seq![es[0]]);
    assert(seq![es[0]].remove(0) =~= Seq::<(Seq<u8>, SValue)>::empty());
    assert(utf8("deps") != utf8("type"));
    assert(utf8("goal") != utf8("type"));
    assert(utf8("term") != utf8("type"));
    assert(utf8("deps") != utf8("goal"));
    assert(utf8("deps") != utf8("term"));
    assert(utf8("deps") != utf8("holes"));
}

impl Header {
    /// The header's `type`: `"goal"`, `"construction"` or `"definition"`.
    pub fn kind(&self) -> &'static str {
        match self {
            Header::Goal { .. } => "goal",
            Header::Construction { .. } => "construction",
            Header::Definition { .. } => "definition",
        }
    }

    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(header_sv(self@)),
            wf_header(self@) ==> wf(header_sv(self@), MAX_DEPTH as nat),
    {
        proof {
            if wf_header(self@) {
                lemma_header_wf(self@, MAX_DEPTH as nat);
            }
        }
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> (r: Result<Header, Error>)
        ensures
            r matches Ok(h) ==> wf_header(h@) && bytes@ == enc(header_sv(h@)),
            forall|h: SHeader|
                wf_header(h) && bytes@ == #[trigger] enc(header_sv(h)) ==> (r matches Ok(x) && x@
                    == h),
    {
        proof {
            assert forall|h: SHeader| wf_header(h) implies wf(header_sv(h), MAX_DEPTH as nat) by {
                lemma_header_wf(h, MAX_DEPTH as nat);
            }
        }
        let value = decode_value(bytes)?;
        proof {
            assert forall|h: SHeader| wf_header(h) && bytes@ == #[trigger] enc(header_sv(h)) implies view_value(
                value,
            ) == header_sv(h) by {
                theorem_injective(view_value(value), header_sv(h));
            }
        }
        Header::from_value(value)
    }

    pub fn content_hash(&self) -> (h: Hash)
        ensures
            h@ == header_digest(self@),
            h == header_hash(self@),
    {
        let h = Hash::of(self.encode().as_slice());
        assert(h@ == header_hash(self@)@);
        h
    }

    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == header_sv(self@),
    {
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        match self {
            Header::Goal { spec_lang, spec, context } => {
                entries.push(entry("spec", wire::hash(spec)));
                entries.push(entry("type", wire::text("goal")));
                entries.push(entry("context", wire::hash_set(context)));
                entries.push(entry("spec_lang", wire::text(spec_lang.as_str())));
                proof {
                    lemma_view_entries_index(entries@);
                    assert(view_entries(entries@) =~= header_entries(self@));
                }
            },
            Header::Construction { goal, term, holes, deps } => {
                entries.push(entry("deps", wire::hash_set(deps)));
                entries.push(entry("goal", wire::hash(goal)));
                entries.push(entry("term", wire::hash(term)));
                entries.push(entry("type", wire::text("construction")));
                entries.push(entry("holes", wire::hash_set(holes)));
                proof {
                    lemma_view_entries_index(entries@);
                    assert(view_entries(entries@) =~= header_entries(self@));
                }
            },
            Header::Definition { spec_lang, body, context } => {
                entries.push(entry("body", wire::hash(body)));
                entries.push(entry("type", wire::text("definition")));
                entries.push(entry("context", wire::hash_set(context)));
                entries.push(entry("spec_lang", wire::text(spec_lang.as_str())));
                proof {
                    lemma_view_entries_index(entries@);
                    assert(view_entries(entries@) =~= header_entries(self@));
                }
            },
        }
        Value::Map(entries)
    }

    pub(crate) fn from_value(value: Value) -> (r: Result<Header, Error>)
        ensures
            r matches Ok(h) ==> forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> wf_header(h@) && view_value(value) == header_sv(h@),
            forall|h: SHeader|
                wf_header(h) && view_value(value) == #[trigger] header_sv(h) ==> (r matches Ok(x)
                    && x@ == h),
    {
        let ghost v = view_value(value);
        proof {
            assert forall|h: SHeader| v == #[trigger] header_sv(h) implies first(
                header_entries(h),
                utf8("type"),
                header_type_index(h),
            ) && header_entries(h)[header_type_index(h)].1 == text_sv(header_kind(h)) by {
                lemma_type_entry(h);
            }
        }
        let (kind, fields) = Fields::any(value)?;
        proof {
            assert forall|d: nat| #[trigger] wf(v, d) implies wf(SValue::Map(fields.orig@), d) by {}
        }
        Header::from_kind(kind.as_str(), fields)
    }

    /// The header of this kind.
    fn from_kind(kind: &str, fields: Fields) -> (r: Result<Header, Error>)
        requires
            fields.inv(),
            fields.taken@ == 1,
            fields.orig@.contains((utf8("type"), text_sv(kind@))),
        ensures
            r matches Ok(h) ==> forall|d: nat| #[trigger]
                wf(SValue::Map(fields.orig@), d) ==> wf_header(h@) && fields.orig@ == header_entries(
                    h@,
                ),
            forall|h: SHeader|
                wf_header(h) && kind@ == header_kind(h) && fields@ == (#[trigger] header_entries(
                    h,
                )).remove(header_type_index(h)) ==> (r matches Ok(x) && x@ == h),
    {
        proof {
            lemma_keys();
            assert("goal"@ != "construction"@ && "goal"@ != "definition"@ && "construction"@
                != "definition"@) by {
                assert(utf8("goal").len() != utf8("construction").len());
                assert(utf8("goal").len() != utf8("definition").len());
                assert(utf8("construction").len() != utf8("definition").len());
            }
            assert forall|d: nat| #[trigger] wf(SValue::Map(fields.orig@), d) implies sorted_by(
                fields.orig@,
                entry_lt(),
            ) by {
                lemma_wf_entries_sorted(fields.orig@, (d - 1) as nat);
            }
        }
        if wire::str_eq(kind, "goal") {
            let (spec_lang, spec, context) = header_fields(fields, "spec", Ghost("goal"@))?;
            return Ok(Header::Goal { spec_lang, spec, context });
        }
        if wire::str_eq(kind, "construction") {
            let (goal, term, holes, deps) = construction_fields(fields)?;
            return Ok(Header::Construction { goal, term, holes, deps });
        }
        if wire::str_eq(kind, "definition") {
            let (spec_lang, body, context) = header_fields(fields, "body", Ghost("definition"@))?;
            return Ok(Header::Definition { spec_lang, body, context });
        }
        Err(Error::Invalid("not a header"))
    }

    pub(crate) fn of_goal(g: &Goal) -> (h: Header)
        ensures
            h@ == header_of(SObject::Goal(g@)),
    {
        let spec = Hash::of(g.spec.as_slice());
        assert(spec@ == spec_hash_of(g.spec@)@);
        Header::Goal { spec_lang: g.spec_lang.clone(), spec, context: g.context.clone() }
    }

    pub(crate) fn of_construction(c: &Construction) -> (h: Header)
        ensures
            h@ == header_of(SObject::Construction(c@)),
    {
        let term = Hash::of(c.term.as_slice());
        assert(term@ == spec_hash_of(c.term@)@);
        Header::Construction { goal: c.goal, term, holes: c.hole_hashes(), deps: c.deps.clone() }
    }

    pub(crate) fn of_definition(d: &Definition) -> (h: Header)
        ensures
            h@ == header_of(SObject::Definition(d@)),
    {
        let body = Hash::of(d.body.as_slice());
        assert(body@ == spec_hash_of(d.body@)@);
        Header::Definition { spec_lang: d.spec_lang.clone(), body, context: d.context.clone() }
    }

    /// The header of `o`: the one whose encoding `o.header()` is, so that its content hash is
    /// `o.content_hash()`.
    pub(crate) fn of_object(o: &Object) -> (h: Header)
        ensures
            h@ == header_of(o@),
            header_sv(h@) == SValue::Map(header_entries_of(o@)),
            wf_object(o@) ==> wf_header(h@),
    {
        proof {
            lemma_header_of(o@);
        }
        match o {
            Object::Goal(g) => Header::of_goal(g),
            Object::Construction(c) => Header::of_construction(c),
            Object::Definition(d) => Header::of_definition(d),
        }
    }
}

/// The `spec_lang`, the hash under `key` and the `context` of a goal or definition header: the
/// map entries left in `f`, besides its `"type"`.
fn header_fields(f: Fields, key: &'static str, Ghost(kind): Ghost<Seq<char>>) -> (r: Result<
    (String, Hash, BTreeSet<Hash>),
    Error,
>)
    requires
        f.inv(),
        f.taken@ == 1,
        f.orig@.contains((utf8("type"), text_sv(kind))),
        utf8(key) == utf8("spec") || utf8(key) == utf8("body"),
        kind == "goal"@ || kind == "definition"@,
    ensures
        r matches Ok((s, h, c)) ==> forall|d: nat| #[trigger]
            wf(SValue::Map(f.orig@), d) ==> {
                &&& s@.len() > 0
                &&& encode_utf8(s@).len() < limit()
                &&& c@.len() < limit()
                &&& f.orig@ == object_entries((utf8(key), hash_sv(h)), kind, c@, s@)
            },
        forall|s: Seq<char>, h: Hash, c: Set<Hash>|
            f@ == (#[trigger] object_entries((utf8(key), hash_sv(h)), kind, c, s)).remove(1)
                && s.len() > 0 ==> (r matches Ok((x, y, z)) && x@ == s && y == h && z@ == c),
{
    let ghost orig = f.orig@;
    let ghost rest = f@;
    let (spec_lang, bytes, context) = object_fields(f, key, Ghost(kind))?;
    let hash = match Hash::from_multihash(bytes.as_slice()) {
        Some(h) => h,
        None => {
            proof {
                assert forall|s: Seq<char>, h: Hash, c: Set<Hash>|
                    !(rest == (#[trigger] object_entries((utf8(key), hash_sv(h)), kind, c, s)).remove(
                        1,
                    ) && s.len() > 0) by {
                    if rest == object_entries((utf8(key), hash_sv(h)), kind, c, s).remove(1) && s.len()
                        > 0 {
                        assert(object_entries((utf8(key), SValue::Bytes(multihash(h@))), kind, c, s)
                            == object_entries((utf8(key), hash_sv(h)), kind, c, s));
                        assert(bytes@ == multihash(h@));
                    }
                }
            }
            return Err(Error::Invalid("not a SHA2-256 multihash"));
        },
    };
    proof {
        assert(SValue::Bytes(bytes@) == hash_sv(hash));
        assert(object_entries((utf8(key), SValue::Bytes(bytes@)), kind, context@, spec_lang@)
            == object_entries((utf8(key), hash_sv(hash)), kind, context@, spec_lang@));
        assert forall|d: nat| #[trigger] wf(SValue::Map(orig), d) implies encode_utf8(spec_lang@).len()
            < limit() && context@.len() < limit() && orig == object_entries(
            (utf8(key), hash_sv(hash)),
            kind,
            context@,
            spec_lang@,
        ) by {
            lemma_wf_entries_sorted(orig, (d - 1) as nat);
            lemma_object_bounds((utf8(key), hash_sv(hash)), kind, context@, spec_lang@, d);
        }
        assert forall|s: Seq<char>, h: Hash, c: Set<Hash>|
            rest == (#[trigger] object_entries((utf8(key), hash_sv(h)), kind, c, s)).remove(1)
                && s.len() > 0 implies spec_lang@ == s && hash == h && context@ == c by {
            assert(object_entries((utf8(key), SValue::Bytes(multihash(h@))), kind, c, s)
                == object_entries((utf8(key), hash_sv(h)), kind, c, s));
            assert(bytes@ == multihash(h@));
            lemma_multihash_injective(hash@, h@);
        }
    }
    Ok((spec_lang, hash, context))
}

/// The `goal`, `term`, `holes` and `deps` of a construction header: the map entries left in `f`,
/// besides its `"type"`.
fn construction_fields(f: Fields) -> (r: Result<(Hash, Hash, BTreeSet<Hash>, BTreeSet<Hash>), Error>)
    requires
        f.inv(),
        f.taken@ == 1,
        f.orig@.contains((utf8("type"), text_sv("construction"@))),
    ensures
        r matches Ok((g, t, h, d)) ==> forall|n: nat| #[trigger]
            wf(SValue::Map(f.orig@), n) ==> {
                &&& h@.len() < limit()
                &&& d@.len() < limit()
                &&& f.orig@ == construction_header(g, t, h@, d@)
            },
        forall|g: Hash, t: Hash, h: Set<Hash>, d: Set<Hash>|
            f@ == (#[trigger] construction_header(g, t, h, d)).remove(3) ==> (r matches Ok(
                (w, x, y, z),
            ) && w == g && x == t && y@ == h && z@ == d),
{
    let mut f = f;
    let ghost orig = f.orig@;
    let ghost rest = f@;
    let ghost has = exists|q: (Hash, Hash, Set<Hash>, Set<Hash>)|
        rest == #[trigger] construction_header(q.0, q.1, q.2, q.3).remove(3);
    let ghost q0 = choose|q: (Hash, Hash, Set<Hash>, Set<Hash>)|
        rest == #[trigger] construction_header(q.0, q.1, q.2, q.3).remove(3);
    let ghost e0 = construction_header(q0.0, q0.1, q0.2, q0.3);
    proof {
        lemma_construction_rest(q0.0, q0.1, q0.2, q0.3);
        assert forall|g: Hash, t: Hash, h: Set<Hash>, d: Set<Hash>|
            rest == (#[trigger] construction_header(g, t, h, d)).remove(3) implies has by {
            let q = (g, t, h, d);
            assert(rest == construction_header(q.0, q.1, q.2, q.3).remove(3));
        }
    }
    let v = f.required("goal")?;
    let ghost gv = view_value(v);
    proof {
        if has {
            assert(f@ == seq![e0[0], e0[2], e0[4]]);
        }
    }
    let goal = wire::to_hash(&v)?;
    let v = f.required("term")?;
    let ghost tv = view_value(v);
    proof {
        if has {
            assert(f@ == seq![e0[0], e0[4]]);
        }
    }
    let term = wire::to_hash(&v)?;
    let v = f.required("holes")?;
    let ghost hv = view_value(v);
    proof {
        if has {
            assert(f@ == seq![e0[0]]);
        }
    }
    let holes = wire::to_hash_set(v)?;
    let v = f.required("deps")?;
    let ghost dv = view_value(v);
    proof {
        if has {
            assert(f@ == Seq::<(Seq<u8>, SValue)>::empty());
        }
    }
    let deps = wire::to_hash_set(v)?;
    f.finish()?;
    proof {
        assert(orig.len() == 5);
        assert(orig.contains((utf8("goal"), gv)));
        assert(orig.contains((utf8("term"), tv)));
        assert(orig.contains((utf8("holes"), hv)));
        assert(orig.contains((utf8("deps"), dv)));
        assert forall|n: nat| #[trigger] wf(SValue::Map(orig), n) implies holes@.len() < limit()
            && deps@.len() < limit() && orig == construction_header(goal, term, holes@, deps@) by {
            let e = construction_header(goal, term, holes@, deps@);
            assert(orig.contains(e[0]));
            assert(orig.contains(e[1]));
            assert(orig.contains(e[2]));
            assert(orig.contains(e[3]));
            assert(orig.contains(e[4]));
            lemma_wf_entries_sorted(orig, (n - 1) as nat);
            lemma_construction_keys();
            lemma_entry_lt_strict();
            assert(entry_lt()(e[0], e[1]) && entry_lt()(e[1], e[2]) && entry_lt()(e[2], e[3])
                && entry_lt()(e[3], e[4]));
            lemma_sorted_by_chain(e, entry_lt());
            lemma_entries_determined(orig, e);
            lemma_wf_entries_5(orig, (n - 1) as nat);
            lemma_listing_len(deps@);
            lemma_listing_len(holes@);
        }
        assert forall|g: Hash, t: Hash, h: Set<Hash>, d: Set<Hash>|
            rest == (#[trigger] construction_header(g, t, h, d)).remove(3) implies goal == g && term
            == t && holes@ == h && deps@ == d by {
            lemma_construction_rest(g, t, h, d);
            let eh = construction_header(g, t, h, d);
            assert(rest[1] == eh[1] && rest[2] == eh[2] && rest[3] == eh[4] && rest[0] == eh[0]);
            assert(rest[1] == e0[1] && rest[2] == e0[2] && rest[3] == e0[4] && rest[0] == e0[0]);
        }
    }
    Ok((goal, term, holes, deps))
}

// ---------------------------------------------------------------------------------------
// Distinct headers have distinct content hashes

pub(crate) proof fn lemma_headers_injective(a: SHeader, b: SHeader)
    requires
        header_entries(a) == header_entries(b),
    ensures
        a == b,
{
    lemma_keys();
    let (ea, eb) = (header_entries(a), header_entries(b));
    match (a, b) {
        (
            SHeader::Goal { spec_lang: sa, spec: ha, context: ca },
            SHeader::Goal { spec_lang: sb, spec: hb, context: cb },
        ) => {
            lemma_object_entries_injective(
                (utf8("spec"), hash_sv(ha)),
                (utf8("spec"), hash_sv(hb)),
                "goal"@,
                ca,
                cb,
                sa,
                sb,
            );
            lemma_hash_sv_injective(ha, hb);
        },
        (
            SHeader::Definition { spec_lang: sa, body: ha, context: ca },
            SHeader::Definition { spec_lang: sb, body: hb, context: cb },
        ) => {
            lemma_object_entries_injective(
                (utf8("body"), hash_sv(ha)),
                (utf8("body"), hash_sv(hb)),
                "definition"@,
                ca,
                cb,
                sa,
                sb,
            );
            lemma_hash_sv_injective(ha, hb);
        },
        (
            SHeader::Construction { goal: ga, term: ta, holes: ha, deps: da },
            SHeader::Construction { goal: gb, term: tb, holes: hb, deps: db },
        ) => {
            assert(ea[0] == eb[0] && ea[1] == eb[1] && ea[2] == eb[2] && ea[4] == eb[4]);
            lemma_hash_set_sv_injective(da, db);
            lemma_hash_sv_injective(ga, gb);
            lemma_hash_sv_injective(ta, tb);
            lemma_hash_set_sv_injective(ha, hb);
        },
        (SHeader::Goal { .. }, SHeader::Definition { .. }) | (
            SHeader::Definition { .. },
            SHeader::Goal { .. },
        ) => {
            assert(ea[0].0[0] != eb[0].0[0]);
        },
        _ => assert(ea.len() != eb.len()),
    }
}

/// Distinct well-formed headers have distinct content hashes, unless SHA-256 has a collision.
pub proof fn theorem_header_hash_injective(a: SHeader, b: SHeader)
    requires
        wf_header(a),
        wf_header(b),
        header_digest(a) == header_digest(b),
    ensures
        a == b || sha256_collides(),
{
    let (ea, eb) = (enc(header_sv(a)), enc(header_sv(b)));
    if ea != eb {
        assert(sha256_collision(ea, eb));
    } else {
        lemma_header_wf(a, MAX_DEPTH as nat);
        lemma_header_wf(b, MAX_DEPTH as nat);
        theorem_injective(header_sv(a), header_sv(b));
        lemma_headers_injective(a, b);
    }
}

} // verus!

impl From<&Goal> for Header {
    fn from(g: &Goal) -> Header {
        Header::of_goal(g)
    }
}

impl From<&Construction> for Header {
    fn from(c: &Construction) -> Header {
        Header::of_construction(c)
    }
}

impl From<&Definition> for Header {
    fn from(d: &Definition) -> Header {
        Header::of_definition(d)
    }
}

impl From<&Object> for Header {
    fn from(o: &Object) -> Header {
        Header::of_object(o)
    }
}
