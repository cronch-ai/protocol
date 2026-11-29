//! The Lean 4 language definition (spec/languages/lean4.md): the rules of its specifications and
//! terms that bytes can show, the names by which a term refers to holes and cited constructions,
//! and composition. Acceptance needs Lean itself, and is not here.

use crate::error::Error;
use crate::hash::Hash;
use crate::object::{Construction, Goal, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

pub const PREFIX: &str = "lean4@";

/// The axioms that an accepted construction may assume.
pub const AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

const CITATION: &[u8] = b"sha256_";
const HOLE: &[u8] = b"hole_";

pub fn is_lean4(spec_lang: &str) -> bool {
    spec_lang.len() > PREFIX.len() && spec_lang.starts_with(PREFIX)
}

pub fn check_text(text: &[u8]) -> Result<(), Error> {
    let text =
        core::str::from_utf8(text).map_err(|_| Error::Invalid("Lean text that isn't UTF-8"))?;
    if text.is_empty() {
        return Err(Error::Invalid("empty Lean text"));
    }
    if text
        .chars()
        .any(|c| c.is_ascii_control() && c != '\t' && c != '\n')
    {
        return Err(Error::Invalid("a control character in Lean text"));
    }
    let blank = |c: char| c == '\t' || c == '\n' || c == ' ';
    if text.starts_with(blank) || text.ends_with(blank) {
        return Err(Error::Invalid(
            "Lean text that begins or ends with whitespace",
        ));
    }
    Ok(())
}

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

/// The name by which a term cites the construction with this content hash.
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

pub fn check_goal(goal: &Goal) -> Result<(), Error> {
    if !is_lean4(&goal.spec_lang) {
        return Err(Error::Invalid("a goal that isn't in lean4"));
    }
    check_text(&goal.spec)?;
    if find(&goal.spec, CITATION).is_some() {
        return Err(Error::Invalid(
            "a spec that refers to a construction or a hole",
        ));
    }
    if !goal.context.is_empty() {
        return Err(Error::Invalid("a lean4 goal with a context"));
    }
    Ok(())
}

/// Whether `construction` is well-formed as a construction for `goal`.
pub fn check_construction(construction: &Construction, goal: &Goal) -> Result<(), Error> {
    check_goal(goal)?;
    if construction.goal != goal.content_hash() {
        return Err(Error::Invalid("a construction for another goal"));
    }
    check_text(&construction.term)?;
    for (_, hole) in construction.holes.iter() {
        check_goal(hole)?;
        if hole.spec_lang != goal.spec_lang {
            return Err(Error::Invalid("a hole in another language"));
        }
    }
    let refs = references(&construction.term)?;
    let holes: BTreeSet<Hash> = construction.holes.iter().map(|(h, _)| *h).collect();
    if refs.holes != holes {
        return Err(Error::Invalid(
            "a term whose holes aren't its construction's",
        ));
    }
    if refs.citations != construction.deps {
        return Err(Error::Invalid(
            "a term whose citations aren't its construction's deps",
        ));
    }
    Ok(())
}

struct Declaration {
    name: String,
    needs: BTreeSet<String>,
    text: String,
}

fn declaration(
    name: String,
    spec: &[u8],
    construction: &Construction,
) -> Result<Declaration, Error> {
    let refs = references(&construction.term)?;
    let needs = refs
        .holes
        .iter()
        .map(hole_name)
        .chain(refs.citations.iter().map(citation_name))
        .collect();
    let text = |bytes: &[u8]| {
        String::from_utf8(bytes.to_vec()).map_err(|_| Error::Invalid("Lean text that isn't UTF-8"))
    };
    let mut out = String::from("theorem ");
    out.push_str(&name);
    out.push_str(" : ");
    out.push_str(&text(spec)?);
    out.push_str(" :=\n");
    out.push_str(&text(&construction.term)?);
    out.push_str("\n\n");
    Ok(Declaration {
        name,
        needs,
        text: out,
    })
}

/// The module that composition forms for `construction`: `objects` holds the cited constructions
/// and the goal of each construction, by content hash, and `filling` the content hash of the
/// construction that fills each hole, by its goal's content hash.
pub fn module(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<String, Error> {
    let goal_of = |c: &Construction| match objects.get(&c.goal) {
        Some(Object::Goal(g)) => Ok(g.clone()),
        _ => Err(Error::Invalid("a construction whose goal is missing")),
    };
    let construction_at = |h: &Hash| match objects.get(h) {
        Some(Object::Construction(c)) => Ok(c.clone()),
        _ => Err(Error::Invalid("a construction that is missing")),
    };
    let root_goal = goal_of(construction)?;
    let mut declarations: BTreeMap<String, Declaration> = BTreeMap::new();
    let mut pending: Vec<(String, Construction, Goal)> = alloc::vec![(
        citation_name(&construction.content_hash()),
        construction.clone(),
        root_goal.clone(),
    )];
    while let Some((name, c, goal)) = pending.pop() {
        if declarations.contains_key(&name) {
            continue;
        }
        check_construction(&c, &goal)?;
        if goal.spec_lang != root_goal.spec_lang {
            return Err(Error::Invalid("a construction in another language"));
        }
        for dep in &c.deps {
            let cited = construction_at(dep)?;
            let cited_goal = goal_of(&cited)?;
            pending.push((citation_name(dep), cited, cited_goal));
        }
        for (hole, hole_goal) in c.holes.iter() {
            let filler = filling
                .get(hole)
                .ok_or(Error::Invalid("a hole the filling doesn't fill"))?;
            pending.push((hole_name(hole), construction_at(filler)?, hole_goal.clone()));
        }
        declarations.insert(name.clone(), declaration(name, &goal.spec, &c)?);
    }
    let mut placed: BTreeSet<String> = BTreeSet::new();
    let mut out = String::new();
    while placed.len() < declarations.len() {
        let next = declarations
            .values()
            .find(|d| !placed.contains(&d.name) && d.needs.is_subset(&placed))
            .ok_or(Error::Invalid("a composition whose needs form a cycle"))?;
        out.push_str(&next.text);
        placed.insert(next.name.clone());
    }
    Ok(out)
}
