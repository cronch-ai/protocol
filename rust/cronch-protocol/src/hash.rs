//! Hashes: SHA-256 digests, encoded as multihashes.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(clippy::assign_op_pattern)]

#[cfg(verus_only)]
use crate::cbor::lemmas::*;
#[cfg(verus_only)]
use crate::cbor::spec::seq_lt;
use crate::trusted::sha256;
#[cfg(verus_only)]
use crate::trusted::spec_sha256;
use core::cmp::Ordering;
use core::fmt;
use core::str::FromStr;
#[cfg(verus_only)]
use vstd::laws_cmp::*;
#[cfg(verus_only)]
use vstd::laws_eq::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec, PartialOrdSpec};

verus! {

/// The multihash code for SHA2-256.
pub const SHA2_256: u8 = 0x12;

/// A hash's length on the wire: its code, its length and its digest.
pub const MULTIHASH_LEN: usize = 34;

/// A SHA-256 content hash. Ordered as its multihash bytes are, which is the order `context`
/// and `deps` must be in.
#[derive(Clone, Copy)]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(feature = "tsify", tsify(type = "string"))]
pub struct Hash([u8; 32]);

impl View for Hash {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        self.0@
    }
}

/// A hash's digest is 32 bytes.
pub broadcast proof fn lemma_hash_len(a: Hash)
    ensures
        #[trigger] a@.len() == 32,
{
}

/// A hash is its digest, and nothing else.
pub broadcast proof fn lemma_hash_view_injective(a: Hash, b: Hash)
    ensures
        #![trigger a@, b@]
        (a@ == b@) == (a == b),
{
    assert(a@ == b@ ==> a.0 =~= b.0);
}

/// The order of hashes: bytewise, by digest.
pub open spec fn digest_cmp(a: Seq<u8>, b: Seq<u8>) -> Ordering {
    if seq_lt(a, b) {
        Ordering::Less
    } else if seq_lt(b, a) {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

// The specification traits exist only while verifying. These impls hold only spec functions.
#[cfg(verus_only)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Hash {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Hash) -> bool {
        self@ == other@
    }
}

#[cfg(verus_only)]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Hash {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &Hash) -> Option<Ordering> {
        Some(digest_cmp(self@, other@))
    }
}

#[cfg(verus_only)]
impl vstd::std_specs::cmp::OrdSpecImpl for Hash {
    open spec fn obeys_cmp_spec() -> bool {
        true
    }

    open spec fn cmp_spec(&self, other: &Hash) -> Ordering {
        digest_cmp(self@, other@)
    }
}

/// Hashes are totally ordered, as `BTreeSet` and `BTreeMap` need.
pub broadcast proof fn lemma_hash_obeys_cmp()
    ensures
        #[trigger] obeys_cmp::<Hash>(),
{
    broadcast use lemma_hash_view_injective;

    reveal(obeys_eq_spec_properties);
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_cmp_ord);
    assert forall|x: Hash, y: Hash| #[trigger]
        x.partial_cmp_spec(&y) == Some(Ordering::Equal) <==> x.eq_spec(&y) by {
        lemma_seq_lt_total(x@, y@);
        lemma_seq_lt_irreflexive(x@);
    }
    assert forall|x: Hash, y: Hash| #[trigger]
        x.partial_cmp_spec(&y) == Some(Ordering::Less) <==> y.partial_cmp_spec(&x) == Some(
            Ordering::Greater,
        ) by {
        lemma_seq_lt_asymmetric(x@, y@);
    }
    assert forall|x: Hash, y: Hash, z: Hash|
        x.partial_cmp_spec(&y) == Some(Ordering::Less) && #[trigger] y.partial_cmp_spec(&z) == Some(
            Ordering::Less,
        ) implies #[trigger] x.partial_cmp_spec(&z) == Some(Ordering::Less) by {
        lemma_seq_lt_transitive(x@, y@, z@);
        lemma_seq_lt_asymmetric(x@, z@);
    }
    assert forall|x: Hash, y: Hash, z: Hash|
        x.partial_cmp_spec(&y) == Some(Ordering::Greater) && #[trigger] y.partial_cmp_spec(&z)
            == Some(Ordering::Greater) implies #[trigger] x.partial_cmp_spec(&z) == Some(
            Ordering::Greater,
        ) by {
        lemma_seq_lt_asymmetric(x@, y@);
        lemma_seq_lt_asymmetric(y@, z@);
        lemma_seq_lt_transitive(z@, y@, x@);
        lemma_seq_lt_asymmetric(x@, z@);
    }
}

impl PartialEq for Hash {
    fn eq(&self, other: &Hash) -> (r: bool)
        ensures
            r == (self@ == other@),
    {
        let mut i: usize = 0;
        while i < 32
            invariant
                i <= 32,
                self@.len() == 32,
                other@.len() == 32,
                forall|j: int| 0 <= j < i ==> self@[j] == other@[j],
            decreases 32 - i,
        {
            if self.0[i] != other.0[i] {
                return false;
            }
            i = i + 1;
        }
        assert(self@ =~= other@);
        true
    }
}

impl Eq for Hash {

}

impl PartialOrd for Hash {
    fn partial_cmp(&self, other: &Hash) -> (r: Option<Ordering>)
        ensures
            r == Some(digest_cmp(self@, other@)),
    {
        Some(self.cmp(other))
    }
}

impl Ord for Hash {
    fn cmp(&self, other: &Hash) -> (r: Ordering)
        ensures
            r == digest_cmp(self@, other@),
    {
        let ghost a = self@;
        let ghost b = other@;
        let mut i: usize = 0;
        while i < 32
            invariant
                i <= 32,
                a == self@,
                b == other@,
                a.len() == 32,
                b.len() == 32,
                a.subrange(0, i as int) == b.subrange(0, i as int),
            decreases 32 - i,
        {
            let x = self.0[i];
            let y = other.0[i];
            if x != y {
                proof {
                    let p = a.subrange(0, i as int);
                    let ra = a.subrange(i as int, 32);
                    let rb = b.subrange(i as int, 32);
                    assert(a =~= p + ra);
                    assert(b =~= p + rb);
                    lemma_seq_lt_prefix(p, ra, rb);
                    lemma_seq_lt_prefix(p, rb, ra);
                    assert(ra[0] == x && rb[0] == y);
                }
                return if x < y {
                    Ordering::Less
                } else {
                    Ordering::Greater
                };
            }
            assert(a.subrange(0, i + 1) =~= a.subrange(0, i as int).push(x));
            assert(b.subrange(0, i + 1) =~= b.subrange(0, i as int).push(y));
            i = i + 1;
        }
        assert(a =~= a.subrange(0, 32));
        assert(b =~= b.subrange(0, 32));
        proof {
            lemma_seq_lt_irreflexive(a);
        }
        Ordering::Equal
    }
}

/// The multihash of a digest: `0x12`, `0x20` and the digest.
pub open spec fn multihash(digest: Seq<u8>) -> Seq<u8> {
    seq![SHA2_256, 32u8] + digest
}

/// The hash whose digest is the SHA-256 digest of `bytes`.
pub closed spec fn spec_hash_of(bytes: Seq<u8>) -> Hash {
    Hash(spec_sha256(bytes))
}

pub broadcast proof fn lemma_spec_hash_of(bytes: Seq<u8>)
    ensures
        #[trigger] spec_hash_of(bytes)@ == spec_sha256(bytes)@,
{
}

impl Hash {
    /// The SHA-256 digest of `bytes`. An object's content hash is the digest of its header
    /// (`Object::header`); a call's request hash is the digest of its envelope's encoding.
    pub fn of(bytes: &[u8]) -> (h: Hash)
        ensures
            h@ == spec_sha256(bytes@)@,
    {
        Hash(sha256(bytes))
    }

    pub const fn from_digest(digest: [u8; 32]) -> (h: Hash)
        ensures
            h@ == digest@,
    {
        Hash(digest)
    }

    pub const fn digest(&self) -> (d: &[u8; 32])
        ensures
            d@ == self@,
    {
        &self.0
    }

    /// The hash as a multihash: `0x12`, `0x20` and the digest.
    pub fn to_multihash(&self) -> (out: [u8; MULTIHASH_LEN])
        ensures
            out@ == multihash(self@),
    {
        let mut out = [0u8; MULTIHASH_LEN];
        out[0] = SHA2_256;
        out[1] = 32;
        let mut i: usize = 0;
        while i < 32
            invariant
                i <= 32,
                out@.len() == MULTIHASH_LEN,
                out@[0] == SHA2_256,
                out@[1] == 32u8,
                forall|j: int| 0 <= j < i ==> out@[j + 2] == self@[j],
            decreases 32 - i,
        {
            out[i + 2] = self.0[i];
            i = i + 1;
        }
        assert(out@ =~= multihash(self@));
        out
    }

    /// Reads a multihash, refusing any algorithm but SHA2-256 and any other length.
    pub fn from_multihash(bytes: &[u8]) -> (r: Option<Hash>)
        ensures
            match r {
                Some(h) => bytes@ == multihash(h@),
                None => forall|h: Hash| bytes@ != multihash(#[trigger] h@),
            },
    {
        if bytes.len() != MULTIHASH_LEN || bytes[0] != SHA2_256 || bytes[1] != 32 {
            proof {
                assert forall|h: Hash| bytes@ != multihash(#[trigger] h@) by {
                    if bytes@ == multihash(h@) {
                        assert(bytes@[0] == multihash(h@)[0]);
                        assert(bytes@[1] == multihash(h@)[1]);
                    }
                }
            }
            return None;
        }
        let mut digest = [0u8; 32];
        let mut i: usize = 0;
        while i < 32
            invariant
                i <= 32,
                bytes@.len() == MULTIHASH_LEN,
                digest@.len() == 32,
                forall|j: int| 0 <= j < i ==> digest@[j] == bytes@[j + 2],
            decreases 32 - i,
        {
            digest[i] = bytes[i + 2];
            i = i + 1;
        }
        assert(bytes@ =~= multihash(digest@));
        Some(Hash(digest))
    }
}

} // verus!

impl core::hash::Hash for Hash {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// The text form: `sha256:` and 64 lowercase hex digits.
impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("sha256:")?;
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseHashError;

impl fmt::Display for ParseHashError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("not a hash's text form: `sha256:` and 64 lowercase hex digits")
    }
}

/// Reads the text form. Only lowercase hex is accepted, so a hash has one text form too.
impl FromStr for Hash {
    type Err = ParseHashError;

    fn from_str(s: &str) -> Result<Hash, ParseHashError> {
        let hex = s.strip_prefix("sha256:").ok_or(ParseHashError)?.as_bytes();
        if hex.len() != 64 {
            return Err(ParseHashError);
        }
        let (pairs, _) = hex.as_chunks::<2>();
        let mut digest = [0u8; 32];
        for (byte, [hi, lo]) in digest.iter_mut().zip(pairs) {
            *byte = (nibble(*hi)? << 4) | nibble(*lo)?;
        }
        Ok(Hash(digest))
    }
}

fn nibble(c: u8) -> Result<u8, ParseHashError> {
    match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        _ => Err(ParseHashError),
    }
}
