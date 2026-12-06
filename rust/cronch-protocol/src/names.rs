//! The names by which an object refers to holes, constructions and definitions, from their content
//! hashes, and the references found in an object's bytes, which `dafny`, `lean4`, `rocq` and `verus` share.

use crate::error::Error;
use crate::hash::Hash;
use alloc::collections::BTreeSet;
use alloc::string::String;

const CITATION: &[u8] = b"sha256_";
const HOLE: &[u8] = b"hole_";

fn digest_hex(hash: &Hash) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    hash.digest()
        .iter()
        .flat_map(|byte| {
            [
                DIGITS[usize::from(byte >> 4)],
                DIGITS[usize::from(byte & 0xf)],
            ]
        })
        .map(char::from)
        .collect()
}

/// The name by which an object cites the construction or definition with this content hash.
pub fn citation_name(construction: &Hash) -> String {
    let mut name = String::from("sha256_");
    name.push_str(&digest_hex(construction));
    name
}

/// The name by which a term refers to the hole whose goal has this content hash.
pub fn hole_name(goal: &Hash) -> String {
    let mut name = String::from("hole_sha256_");
    name.push_str(&digest_hex(goal));
    name
}

/// The digests that a term refers to: its holes' goals, and the constructions it cites.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct References {
    pub holes: BTreeSet<Hash>,
    pub citations: BTreeSet<Hash>,
}

pub fn references(term: &[u8]) -> Result<References, Error> {
    let mut found = References::default();
    let mut at = 0;
    while let Some(offset) = find(&term[at..], CITATION) {
        let start = at + offset;
        let digits = start + CITATION.len();
        let digest = term
            .get(digits..digits + 64)
            .and_then(parse_digest)
            .ok_or(Error::Invalid(
                "a reference that isn't followed by a digest",
            ))?;
        let hash = Hash::from_digest(digest);
        if term[..start].ends_with(HOLE) {
            found.holes.insert(hash);
        } else {
            found.citations.insert(hash);
        }
        at = digits;
    }
    Ok(found)
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn parse_digest(hex: &[u8]) -> Option<[u8; 32]> {
    let nibble = |c: &u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let mut digest = [0u8; 32];
    if hex.len() != 2 * digest.len() {
        return None;
    }
    for (byte, [high, low]) in digest.iter_mut().zip(hex.as_chunks::<2>().0) {
        *byte = nibble(high)? << 4 | nibble(low)?;
    }
    Some(digest)
}

/// What a composition forms, and the holes it leaves open: the content hash of each hole's goal
/// that the filling assigns no construction (spec/core.md, Section 7, relative acceptance).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Composed<T> {
    pub formed: T,
    pub open: BTreeSet<Hash>,
}

impl<T> Composed<T> {
    /// What composition without open holes forms: `formed`, if no hole is open.
    pub fn complete(self) -> Result<T, Error> {
        if self.open.is_empty() {
            Ok(self.formed)
        } else {
            Err(Error::Invalid("a hole the filling doesn't fill"))
        }
    }
}
