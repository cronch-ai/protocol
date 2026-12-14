//! Source form (spec/languages/lean4.md, "Source Form"): Lean text, the release that elaborates
//! it and the links its names stand for, and source composition, which forms the module that the
//! release elaborates.

use super::{read, Form, Version};
use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
use crate::names::{
    check_links, def_name, goal_name, links_value, names, read_links, Composed, Names, Reference,
};
use crate::object::{Construction, Goal, Object};
use crate::wire::{self, map, Fields};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

pub const SOURCE: &str = "lean4/source";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    pub release: String,
    pub text: String,
    pub links: Vec<Reference>,
}

impl Source {
    pub fn to_value(&self) -> Value {
        map(vec![
            ("type", wire::text(SOURCE)),
            ("release", wire::text(&self.release)),
            ("text", wire::text(&self.text)),
            ("links", links_value(&self.links)),
        ])
    }

    pub fn from_value(value: &Value) -> Result<Source, Error> {
        let mut f = Fields::of(value.clone(), SOURCE)?;
        let release = wire::to_text(f.required("release")?)?;
        let text = wire::to_text(f.required("text")?)?;
        let links = read_links(f.required("links")?)?;
        f.finish()?;
        Ok(Source {
            release,
            text,
            links,
        })
    }

    /// The source of `text` for `release`, with the links its names call for: `["goal", g]` for
    /// each name after `goal_`, and `["value", c, goal_of(c)]` for each other.
    pub fn of_text(
        release: &str,
        text: &str,
        goal_of: impl Fn(&Hash) -> Option<Hash>,
    ) -> Result<Source, Error> {
        let found = names(text.as_bytes(), b"goal_")?;
        let mut links: Vec<Reference> = found.goals.iter().map(|g| Reference::Goal(*g)).collect();
        for c in &found.others {
            let g = goal_of(c).ok_or(Error::Invalid("a construction whose goal is unknown"))?;
            links.push(Reference::Value(*c, g));
        }
        Ok(Source {
            release: String::from(release),
            text: String::from(text),
            links: read_links(links_value(&links))?,
        })
    }

    /// The names of its text, if its `links` hold exactly one reference for each.
    pub fn names(&self) -> Result<Names, Error> {
        let found = names(self.text.as_bytes(), b"goal_")?;
        check_links(&found, &self.links, |r| matches!(r, Reference::Value(..)))?;
        Ok(found)
    }

    /// The constructions it cites by value, each with its goal.
    pub fn values(&self) -> impl Iterator<Item = (Hash, Hash)> + '_ {
        self.links.iter().filter_map(|r| match r {
            Reference::Value(c, g) => Some((*c, *g)),
            _ => None,
        })
    }

    /// The goals it cites.
    pub fn goals(&self) -> impl Iterator<Item = Hash> + '_ {
        self.links.iter().filter_map(|r| match r {
            Reference::Goal(g) => Some(*g),
            _ => None,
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

/// Whether `s` is well-formed source of version `v`.
pub(crate) fn check(v: &Version, s: &Source) -> Result<(), Error> {
    if v.release(&s.release).is_none() {
        return Err(Error::Invalid("a release that the version doesn't list"));
    }
    check_text(&s.text)?;
    s.names().map(|_| ())
}

fn source(form: &Value) -> Result<Source, Error> {
    match read(form)? {
        Form::Source(s) => Ok(s),
        Form::Kernel(_) => Err(Error::Invalid("a kernel-form object in source composition")),
    }
}

struct Declaration {
    name: String,
    needs: BTreeSet<String>,
    text: String,
}

fn needs(sources: &[&Source]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in sources {
        out.extend(s.goals().map(|g| goal_name(&g)));
        out.extend(s.values().map(|(c, _)| def_name(&c)));
    }
    out
}

fn declaration(name: String, spec: &Source, term: &Source) -> Declaration {
    let mut out = String::from("def ");
    out.push_str(&name);
    out.push_str(" : ");
    out.push_str(&spec.text);
    out.push_str(" :=\n");
    out.push_str(&term.text);
    out.push_str("\n\n");
    Declaration {
        needs: needs(&[spec, term]),
        name,
        text: out,
    }
}

/// The declaration of an open cited goal: an axiom of its type.
fn axiom(name: String, spec: &Source) -> Declaration {
    let mut out = String::from("axiom ");
    out.push_str(&name);
    out.push_str(" : ");
    out.push_str(&spec.text);
    out.push_str("\n\n");
    Declaration {
        needs: needs(&[spec]),
        name,
        text: out,
    }
}

/// The module that source composition forms for `construction` checked against `goal`, with a
/// closed filling: `objects` holds the goals and constructions that the objects involved link
/// to, by content hash, and `filling` the content hash of the construction assigned to each cited
/// goal, by the goal's content hash. Fails if a cited goal is open.
pub fn module(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<String, Error> {
    module_with_open_goals(construction, goal, objects, filling)?.complete()
}

/// The module that source composition forms for `construction` checked against `goal`, and the
/// cited goals it leaves open: as `module`, but a cited goal that `filling` assigns no
/// construction is open, and declared as an axiom of its type. With an empty filling, this is the
/// module of acceptance.
pub fn module_with_open_goals<'o>(
    construction: &'o Construction,
    goal: &'o Goal,
    objects: &'o BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<Composed<String>, Error> {
    fn goal_at<'a>(objects: &'a BTreeMap<Hash, Object>, h: &Hash) -> Result<&'a Goal, Error> {
        match objects.get(h) {
            Some(Object::Goal(g)) => Ok(g),
            _ => Err(Error::Invalid("a goal that is missing")),
        }
    }
    fn construction_at<'a>(
        objects: &'a BTreeMap<Hash, Object>,
        h: &Hash,
    ) -> Result<&'a Construction, Error> {
        match objects.get(h) {
            Some(Object::Construction(c)) => Ok(c),
            _ => Err(Error::Invalid("a construction that is missing")),
        }
    }
    let v = super::known(&goal.language)?;
    let release = source(&goal.spec)?.release;
    let checked = |g: &Goal| -> Result<Source, Error> {
        if g.language != goal.language {
            return Err(Error::Invalid("a goal in another language"));
        }
        let s = source(&g.spec)?;
        check(v, &s)?;
        if s.release != release {
            return Err(Error::Invalid("an object for another release"));
        }
        Ok(s)
    };
    enum Pending<'a> {
        /// A definition of a goal's type, with a construction's term as its value.
        Def(String, &'a Construction, &'a Goal),
        /// A cited goal: filled, or open.
        Cited(Hash),
    }
    let mut declarations: BTreeMap<String, Declaration> = BTreeMap::new();
    let mut open: BTreeSet<Hash> = BTreeSet::new();
    let mut pending: Vec<Pending> = vec![Pending::Def(
        def_name(&construction.content_hash()),
        construction,
        goal,
    )];
    let refer = |pending: &mut Vec<Pending<'o>>, s: &Source| -> Result<(), Error> {
        for (c, g) in s.values() {
            pending.push(Pending::Def(
                def_name(&c),
                construction_at(objects, &c)?,
                goal_at(objects, &g)?,
            ));
        }
        pending.extend(s.goals().map(Pending::Cited));
        Ok(())
    };
    while let Some(next) = pending.pop() {
        match next {
            Pending::Def(name, c, g) => {
                if declarations.contains_key(&name) {
                    continue;
                }
                let spec = checked(g)?;
                let term = source(&c.term)?;
                check(v, &term)?;
                if term.release != release {
                    return Err(Error::Invalid("an object for another release"));
                }
                refer(&mut pending, &spec)?;
                refer(&mut pending, &term)?;
                declarations.insert(name.clone(), declaration(name, &spec, &term));
            }
            Pending::Cited(h) => {
                let cited_goal = goal_at(objects, &h)?;
                let name = goal_name(&h);
                match filling.get(&h) {
                    Some(filler) => pending.push(Pending::Def(
                        name,
                        construction_at(objects, filler)?,
                        cited_goal,
                    )),
                    None if !declarations.contains_key(&name) => {
                        let spec = checked(cited_goal)?;
                        refer(&mut pending, &spec)?;
                        open.insert(h);
                        declarations.insert(name.clone(), axiom(name, &spec));
                    }
                    None => {}
                }
            }
        }
    }
    let mut placed: BTreeSet<String> = BTreeSet::new();
    let mut out = String::new();
    while placed.len() < declarations.len() {
        let next = declarations
            .values()
            .find(|d| !placed.contains(&d.name) && d.needs.is_subset(&placed))
            .ok_or(Error::Invalid(
                "a composition whose needs form a cycle, or that is missing a cited goal",
            ))?;
        out.push_str(&next.text);
        placed.insert(next.name.clone());
    }
    Ok(Composed { formed: out, open })
}
