//! The Verus language definition (spec/languages/verus.md): the rules of its specifications, terms
//! and definitions that bytes can show, and composition. Acceptance needs Verus itself, and is not
//! here.

use crate::error::Error;
use crate::hash::Hash;
pub use crate::names::{citation_name, hole_name, references, Composed, References};
use crate::object::{Construction, Definition, Goal, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

pub const PREFIX: &str = "verus@";

/// The words that Verus text may not contain.
pub const EXCLUDED: [&str; 16] = [
    "admit",
    "asm",
    "assume",
    "assume_specification",
    "env",
    "extern",
    "global_asm",
    "include",
    "include_bytes",
    "include_str",
    "macro_rules",
    "mod",
    "naked_asm",
    "option_env",
    "unsafe",
    "verus",
];

/// The bytes before the declarations of a module, and after them.
pub const MODULE_START: &str =
    "#![no_std]\nextern crate alloc;\nuse alloc::vec::Vec;\nuse vstd::prelude::*;\n\nverus! {\n\n";
pub const MODULE_END: &str = "}\n";

/// The kinds of function a `spec` or a definition's `body` declares, by the keyword it begins with.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `fn`: an executable function, whose construction is a program.
    Exec,
    /// `proof fn`: a proof function, whose construction is a lemma.
    Proof,
    /// `spec fn`: a specification function, which is a definition.
    Spec,
}

impl Kind {
    fn keyword(self) -> &'static str {
        match self {
            Kind::Exec => "fn",
            Kind::Proof => "proof fn",
            Kind::Spec => "spec fn",
        }
    }
}

pub fn is_verus(spec_lang: &str) -> bool {
    spec_lang.len() > PREFIX.len() && spec_lang.starts_with(PREFIX)
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub fn check_text(text: &[u8]) -> Result<(), Error> {
    let text =
        core::str::from_utf8(text).map_err(|_| Error::Invalid("Verus text that isn't UTF-8"))?;
    if text.is_empty() {
        return Err(Error::Invalid("empty Verus text"));
    }
    if text
        .chars()
        .any(|c| c.is_ascii_control() && c != '\t' && c != '\n')
    {
        return Err(Error::Invalid("a control character in Verus text"));
    }
    let blank = |c: char| c == '\t' || c == '\n' || c == ' ';
    if text.starts_with(blank) || text.ends_with(blank) {
        return Err(Error::Invalid(
            "Verus text that begins or ends with whitespace",
        ));
    }
    if text.contains('#') {
        return Err(Error::Invalid("Verus text with `#`"));
    }
    if text
        .as_bytes()
        .split(|b| !is_word_byte(*b))
        .any(|word| EXCLUDED.iter().any(|x| x.as_bytes() == word))
    {
        return Err(Error::Invalid("Verus text with an excluded word"));
    }
    Ok(())
}

/// The kind of function that `text` declares, if it begins with a keyword followed directly by
/// `(`: this version has no generic parameters.
fn kind_of(text: &[u8]) -> Option<Kind> {
    [Kind::Exec, Kind::Proof, Kind::Spec].into_iter().find(|k| {
        text.strip_prefix(k.keyword().as_bytes())
            .is_some_and(|rest| rest.starts_with(b"("))
    })
}

fn check_cites_only(text: &[u8], context: &BTreeSet<Hash>) -> Result<(), Error> {
    let refs = references(text)?;
    if !refs.holes.is_empty() {
        return Err(Error::Invalid("a spec or body that refers to a hole"));
    }
    if refs.citations != *context {
        return Err(Error::Invalid("citations that aren't the object's context"));
    }
    Ok(())
}

pub const FALSUM_SPEC: &[u8] = b"proof fn() ensures false";

pub fn is_falsum(goal: &Goal) -> bool {
    is_verus(&goal.spec_lang) && goal.spec == FALSUM_SPEC && goal.context.is_empty()
}

pub fn check_goal(goal: &Goal) -> Result<(), Error> {
    if !is_verus(&goal.spec_lang) {
        return Err(Error::Invalid("a goal that isn't in verus"));
    }
    check_text(&goal.spec)?;
    match kind_of(&goal.spec) {
        Some(Kind::Exec | Kind::Proof) => {}
        _ => {
            return Err(Error::Invalid(
                "a spec that doesn't begin with `fn(` or `proof fn(`",
            ))
        }
    }
    check_cites_only(&goal.spec, &goal.context)
}

pub fn check_definition(definition: &Definition) -> Result<(), Error> {
    if !is_verus(&definition.spec_lang) {
        return Err(Error::Invalid("a definition that isn't in verus"));
    }
    check_text(&definition.body)?;
    if kind_of(&definition.body) != Some(Kind::Spec) {
        return Err(Error::Invalid("a body that doesn't begin with `spec fn(`"));
    }
    check_cites_only(&definition.body, &definition.context)
}

/// Whether `construction` is well-formed as a construction for `goal`.
pub fn check_construction(construction: &Construction, goal: &Goal) -> Result<(), Error> {
    check_goal(goal)?;
    if construction.goal != goal.content_hash() {
        return Err(Error::Invalid("a construction for another goal"));
    }
    check_text(&construction.term)?;
    if !construction.term.starts_with(b"{") || !construction.term.ends_with(b"}") {
        return Err(Error::Invalid("a term that isn't a block"));
    }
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
    if !construction.deps.is_subset(&refs.citations) {
        return Err(Error::Invalid("deps that the term doesn't cite"));
    }
    if !refs
        .citations
        .iter()
        .all(|h| construction.deps.contains(h) || goal.context.contains(h))
    {
        return Err(Error::Invalid(
            "a term that cites what is neither in deps nor in its goal's context",
        ));
    }
    Ok(())
}

struct Declaration {
    name: String,
    needs: BTreeSet<String>,
    text: String,
}

fn utf8(bytes: &[u8]) -> Result<&str, Error> {
    core::str::from_utf8(bytes).map_err(|_| Error::Invalid("Verus text that isn't UTF-8"))
}

/// The named form of `text`: its keyword, a space, `name`, and the rest of it.
fn named(text: &[u8], name: &str) -> Result<String, Error> {
    let kind = kind_of(text).ok_or(Error::Invalid("a spec or body with no keyword"))?;
    let keyword = kind.keyword();
    let rest = utf8(text.get(keyword.len()..).unwrap_or_default())?;
    let mut out = String::from(keyword);
    out.push(' ');
    out.push_str(name);
    out.push_str(rest);
    Ok(out)
}

fn needs_of(texts: &[&[u8]]) -> Result<BTreeSet<String>, Error> {
    let mut needs = BTreeSet::new();
    for text in texts {
        let refs = references(text)?;
        needs.extend(refs.holes.iter().map(hole_name));
        needs.extend(refs.citations.iter().map(citation_name));
    }
    Ok(needs)
}

fn function(name: String, goal: &Goal, construction: &Construction) -> Result<Declaration, Error> {
    let mut text = named(&goal.spec, &name)?;
    text.push('\n');
    text.push_str(utf8(&construction.term)?);
    text.push_str("\n\n");
    Ok(Declaration {
        needs: needs_of(&[&goal.spec, &construction.term])?,
        name,
        text,
    })
}

/// The declaration of an open hole: a function whose contract Verus assumes.
fn assumed(name: String, goal: &Goal) -> Result<Declaration, Error> {
    let mut text = String::from("#[verifier::external_body]\n");
    text.push_str(&named(&goal.spec, &name)?);
    text.push_str("\n{ unimplemented!() }\n\n");
    Ok(Declaration {
        needs: needs_of(&[&goal.spec])?,
        name,
        text,
    })
}

fn definition(name: String, d: &Definition) -> Result<Declaration, Error> {
    let mut text = named(&d.body, &name)?;
    text.push_str("\n\n");
    Ok(Declaration {
        needs: needs_of(&[&d.body])?,
        name,
        text,
    })
}

/// The module that composition forms for `construction`: `objects` holds the cited constructions
/// and definitions and the goal of each construction, by content hash, and `filling` the content
/// hash of the construction that fills each hole, by its goal's content hash. Fails if a hole is
/// open.
pub fn module(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<String, Error> {
    module_with_open_holes(construction, objects, filling)?.complete()
}

/// The module that composition with open holes forms for `construction`, and the holes it leaves
/// open: as `module`, but a hole that `filling` doesn't fill is open, and declared as a function
/// whose contract Verus assumes.
pub fn module_with_open_holes(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<Composed<String>, Error> {
    let goal_of = |c: &Construction| match objects.get(&c.goal) {
        Some(Object::Goal(g)) => Ok(g.clone()),
        _ => Err(Error::Invalid("a construction whose goal is missing")),
    };
    let construction_at = |h: &Hash| match objects.get(h) {
        Some(Object::Construction(c)) => Ok(c.clone()),
        _ => Err(Error::Invalid("a construction that is missing")),
    };
    let root_goal = goal_of(construction)?;
    let language = &root_goal.spec_lang;
    let mut declarations: BTreeMap<String, Declaration> = BTreeMap::new();
    let mut functions: Vec<(String, Construction, Goal)> = alloc::vec![(
        citation_name(&construction.content_hash()),
        construction.clone(),
        root_goal.clone(),
    )];
    let mut definitions: Vec<Hash> = Vec::new();
    let mut open: BTreeSet<Hash> = BTreeSet::new();
    while let Some((name, c, goal)) = functions.pop() {
        if declarations.contains_key(&name) {
            continue;
        }
        check_construction(&c, &goal)?;
        if &goal.spec_lang != language {
            return Err(Error::Invalid("a construction in another language"));
        }
        for dep in c.deps.iter() {
            if let Some(Object::Definition(_)) = objects.get(dep) {
                definitions.push(*dep);
                continue;
            }
            let cited = construction_at(dep)?;
            let cited_goal = goal_of(&cited)?;
            functions.push((citation_name(dep), cited, cited_goal));
        }
        definitions.extend(goal.context.iter().copied());
        for (hole, hole_goal) in c.holes.iter() {
            definitions.extend(hole_goal.context.iter().copied());
            match filling.get(hole) {
                Some(filler) => {
                    functions.push((hole_name(hole), construction_at(filler)?, hole_goal.clone()))
                }
                None => {
                    open.insert(*hole);
                    let name = hole_name(hole);
                    if !declarations.contains_key(&name) {
                        declarations.insert(name.clone(), assumed(name, hole_goal)?);
                    }
                }
            }
        }
        declarations.insert(name.clone(), function(name, &goal, &c)?);
    }
    declare_definitions(&mut declarations, definitions, objects, language)?;
    Ok(Composed {
        formed: place(&declarations)?,
        open,
    })
}

/// The module that composition forms for `definition` alone: `objects` holds the definitions it
/// cites, by content hash.
pub fn definition_module(
    definition: &Definition,
    objects: &BTreeMap<Hash, Object>,
) -> Result<String, Error> {
    check_definition(definition)?;
    let mut declarations: BTreeMap<String, Declaration> = BTreeMap::new();
    let name = citation_name(&definition.content_hash());
    declarations.insert(name.clone(), self::definition(name, definition)?);
    declare_definitions(
        &mut declarations,
        definition.context.iter().copied().collect(),
        objects,
        &definition.spec_lang,
    )?;
    place(&declarations)
}

fn declare_definitions(
    declarations: &mut BTreeMap<String, Declaration>,
    mut definitions: Vec<Hash>,
    objects: &BTreeMap<Hash, Object>,
    language: &str,
) -> Result<(), Error> {
    while let Some(h) = definitions.pop() {
        let name = citation_name(&h);
        if declarations.contains_key(&name) {
            continue;
        }
        let d = match objects.get(&h) {
            Some(Object::Definition(d)) => d,
            _ => return Err(Error::Invalid("a definition that is missing")),
        };
        check_definition(d)?;
        if d.spec_lang != language {
            return Err(Error::Invalid("a definition in another language"));
        }
        definitions.extend(d.context.iter().copied());
        declarations.insert(name.clone(), definition(name, d)?);
    }
    Ok(())
}

fn place(declarations: &BTreeMap<String, Declaration>) -> Result<String, Error> {
    let mut placed: BTreeSet<String> = BTreeSet::new();
    let mut out = String::from(MODULE_START);
    while placed.len() < declarations.len() {
        let next = declarations
            .values()
            .find(|d| !placed.contains(&d.name) && d.needs.is_subset(&placed))
            .ok_or(Error::Invalid("a composition whose needs form a cycle"))?;
        out.push_str(&next.text);
        placed.insert(next.name.clone());
    }
    out.push_str(MODULE_END);
    Ok(out)
}
