//! Source form (spec/languages/lean4.md, "Source Form"): Lean text and the release that
//! elaborates it, and source composition, which forms the module that the release elaborates.

use super::{read, Form, OpenHoles, Version};
use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
use crate::names::{citation_name, hole_name, references};
use crate::object::{Construction, Goal, Object};
use crate::wire::map;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    pub release: String,
    pub text: String,
}

impl Source {
    pub fn to_value(&self) -> Value {
        let text = |s: &str| Value::Text(s.as_bytes().to_vec());
        map(vec![
            ("type", text("lean4/source")),
            ("release", text(&self.release)),
            ("text", text(&self.text)),
        ])
    }

    pub fn encode(&self) -> Vec<u8> {
        crate::cbor::encode(&self.to_value())
    }

    pub fn from_value(value: &Value) -> Result<Source, Error> {
        let Value::Map(entries) = value else {
            return Err(Error::Invalid("a source form that isn't a map"));
        };
        let mut release = None;
        let mut text = None;
        for (k, v) in entries {
            let Value::Text(t) = v else {
                return Err(Error::Invalid("a source form whose fields aren't text"));
            };
            let t = String::from_utf8(t.clone()).map_err(|_| Error::NotCanonical)?;
            match k.as_slice() {
                b"type" => {}
                b"release" => release = Some(t),
                b"text" => text = Some(t),
                _ => return Err(Error::Invalid("a source form with a key it doesn't have")),
            }
        }
        Ok(Source {
            release: release.ok_or(Error::Missing("release"))?,
            text: text.ok_or(Error::Missing("text"))?,
        })
    }
}

pub fn check_text(text: &str) -> Result<(), Error> {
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

fn check(v: &Version, s: &Source) -> Result<(), Error> {
    if v.release(&s.release).is_none() {
        return Err(Error::Invalid("a release that the version doesn't list"));
    }
    check_text(&s.text)
}

pub(crate) fn check_goal(v: &Version, s: &Source, goal: &Goal) -> Result<(), Error> {
    check(v, s)?;
    let refs = references(s.text.as_bytes())?;
    if !refs.holes.is_empty() {
        return Err(Error::Invalid("a spec that refers to a hole"));
    }
    if refs.citations != goal.context {
        return Err(Error::Invalid(
            "a spec whose citations aren't its goal's context",
        ));
    }
    Ok(())
}

pub(crate) fn check_construction(
    v: &Version,
    _goal: &Source,
    term: &Source,
    construction: &Construction,
) -> Result<(), Error> {
    check(v, term)?;
    for (_, hole) in construction.holes.iter() {
        if !matches!(read(&hole.spec)?, Form::Source(_)) {
            return Err(Error::Invalid("a kernel-form hole in a source-form term"));
        }
    }
    let refs = references(term.text.as_bytes())?;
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

fn source(bytes: &[u8]) -> Result<Source, Error> {
    match read(bytes)? {
        Form::Source(s) => Ok(s),
        Form::Kernel(_) => Err(Error::Invalid("a kernel-form object in source composition")),
    }
}

struct Declaration {
    name: String,
    needs: BTreeSet<String>,
    text: String,
}

fn declaration(
    name: String,
    goal: &Goal,
    construction: &Construction,
    release: &str,
) -> Result<Declaration, Error> {
    let (spec, term) = (source(&goal.spec)?, source(&construction.term)?);
    if spec.release != release || term.release != release {
        return Err(Error::Invalid("an object for another release"));
    }
    let refs = references(term.text.as_bytes())?;
    let needs = refs
        .holes
        .iter()
        .map(hole_name)
        .chain(
            refs.citations
                .iter()
                .chain(&goal.context)
                .map(citation_name),
        )
        .collect();
    let mut out = String::from("def ");
    out.push_str(&name);
    out.push_str(" : ");
    out.push_str(&spec.text);
    out.push_str(" :=\n");
    out.push_str(&term.text);
    out.push_str("\n\n");
    Ok(Declaration {
        name,
        needs,
        text: out,
    })
}

/// The declaration of an open hole: an axiom of its goal's type.
fn axiom(name: String, goal: &Goal, release: &str) -> Result<Declaration, Error> {
    let spec = source(&goal.spec)?;
    if spec.release != release {
        return Err(Error::Invalid("an object for another release"));
    }
    let mut out = String::from("axiom ");
    out.push_str(&name);
    out.push_str(" : ");
    out.push_str(&spec.text);
    out.push_str("\n\n");
    Ok(Declaration {
        name,
        needs: goal.context.iter().map(citation_name).collect(),
        text: out,
    })
}

/// The module that source composition forms for `construction`: `objects` holds the cited
/// constructions and the goal of each construction, by content hash, and `filling` the content
/// hash of the construction that fills each hole, by its goal's content hash.
pub fn module(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<String, Error> {
    module_with_holes(construction, objects, filling, OpenHoles::Refused)
}

/// The module that source composition with open holes forms for `construction`: as `module`, but
/// a hole that `filling` doesn't fill is open, and declared as an axiom of its goal.
pub fn module_with_open_holes(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<String, Error> {
    module_with_holes(construction, objects, filling, OpenHoles::Assumed)
}

fn module_with_holes(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    holes: OpenHoles,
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
    let release = source(&root_goal.spec)?.release;
    let mut declarations: BTreeMap<String, Declaration> = BTreeMap::new();
    let mut pending: Vec<(String, Construction, Goal)> = vec![(
        citation_name(&construction.content_hash()),
        construction.clone(),
        root_goal.clone(),
    )];
    while let Some((name, c, goal)) = pending.pop() {
        if declarations.contains_key(&name) {
            continue;
        }
        super::check_construction(&c, &goal)?;
        if goal.spec_lang != root_goal.spec_lang {
            return Err(Error::Invalid("a construction in another language"));
        }
        for dep in c.deps.iter().chain(&goal.context) {
            let cited = construction_at(dep)?;
            let cited_goal = goal_of(&cited)?;
            pending.push((citation_name(dep), cited, cited_goal));
        }
        for (hole, hole_goal) in c.holes.iter() {
            match (filling.get(hole), holes) {
                (Some(filler), _) => {
                    pending.push((hole_name(hole), construction_at(filler)?, hole_goal.clone()))
                }
                (None, OpenHoles::Assumed) => {
                    let name = hole_name(hole);
                    if !declarations.contains_key(&name) {
                        if hole_goal.spec_lang != root_goal.spec_lang {
                            return Err(Error::Invalid("a construction in another language"));
                        }
                        for dep in &hole_goal.context {
                            let cited = construction_at(dep)?;
                            let cited_goal = goal_of(&cited)?;
                            pending.push((citation_name(dep), cited, cited_goal));
                        }
                        declarations.insert(name.clone(), axiom(name, hole_goal, &release)?);
                    }
                }
                (None, OpenHoles::Refused) => {
                    return Err(Error::Invalid("a hole the filling doesn't fill"))
                }
            }
        }
        declarations.insert(name.clone(), declaration(name, &goal, &c, &release)?);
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
