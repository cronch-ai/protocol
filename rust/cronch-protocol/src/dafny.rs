//! The Dafny language definition (spec/languages/dafny.md): the rules of its specifications, terms
//! and definitions that bytes can show, and composition. Acceptance needs Dafny itself, and is not
//! here.

use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
pub use crate::names::{name, Composed, Names, Reference, Source};
use crate::object::{Construction, Definition, Goal, Language, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

/// The words that Dafny text may not contain.
pub const EXCLUDED: [&str; 6] = ["assume", "expect", "import", "include", "module", "print"];

/// The kinds of declaration a `spec` or a definition's `body` begins, by its keyword.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `method`: a method, whose construction is a program.
    Method,
    /// `lemma`: a lemma, whose construction is a proof.
    Lemma,
    /// `function`, `predicate`, `ghost function` or `ghost predicate`: a definition.
    Function(&'static str),
}

const FUNCTIONS: [&str; 4] = ["function", "predicate", "ghost function", "ghost predicate"];

impl Kind {
    fn keyword(self) -> &'static str {
        match self {
            Kind::Method => "method",
            Kind::Lemma => "lemma",
            Kind::Function(keyword) => keyword,
        }
    }
}

/// The `dafny` language: a statement names no library.
pub fn language() -> Language {
    use crate::language::{dafny, form, language};
    language(&dafny(), form("dafny/prelude", alloc::vec![]))
}

/// The content hash of the `dafny` language.
pub fn language_hash() -> Hash {
    Object::Language(language()).content_hash()
}

/// The type of a `dafny` form.
pub const SOURCE: &str = "dafny/source";

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_blank(b: u8) -> bool {
    b == b'\t' || b == b'\n' || b == b' '
}

fn words(text: &[u8]) -> impl Iterator<Item = &[u8]> {
    text.split(|b| !is_word_byte(*b)).filter(|w| !w.is_empty())
}

/// The bytes after `at` that aren't tabs, line feeds or spaces.
fn after_blanks(text: &[u8], at: usize) -> &[u8] {
    let rest = text.get(at..).unwrap_or_default();
    let skip = rest.iter().take_while(|b| is_blank(**b)).count();
    &rest[skip..]
}

/// Whether `text` has the word `word` followed, after any blanks, by `then`.
fn word_then(text: &[u8], word: &[u8], then: u8) -> bool {
    text.windows(word.len()).enumerate().any(|(at, w)| {
        w == word
            && (at == 0 || !is_word_byte(text[at - 1]))
            && after_blanks(text, at + word.len()).first() == Some(&then)
    })
}

pub fn check_text(text: &[u8]) -> Result<(), Error> {
    let text =
        core::str::from_utf8(text).map_err(|_| Error::Invalid("Dafny text that isn't UTF-8"))?;
    if text.is_empty() {
        return Err(Error::Invalid("empty Dafny text"));
    }
    if text
        .chars()
        .any(|c| c.is_ascii_control() && c != '\t' && c != '\n')
    {
        return Err(Error::Invalid("a control character in Dafny text"));
    }
    let bytes = text.as_bytes();
    if bytes.first().copied().is_some_and(is_blank) || bytes.last().copied().is_some_and(is_blank) {
        return Err(Error::Invalid(
            "Dafny text that begins or ends with whitespace",
        ));
    }
    if text.contains('@') {
        return Err(Error::Invalid("Dafny text with `@`"));
    }
    if text.contains("//") || text.contains("/*") {
        return Err(Error::Invalid("Dafny text with a comment"));
    }
    if (0..bytes.len())
        .any(|at| bytes[at] == b'{' && after_blanks(bytes, at + 1).first() == Some(&b':'))
    {
        return Err(Error::Invalid("Dafny text with an attribute"));
    }
    if words(bytes).any(|word| EXCLUDED.iter().any(|x| x.as_bytes() == word)) {
        return Err(Error::Invalid("Dafny text with an excluded word"));
    }
    if word_then(bytes, b"decreases", b'*') {
        return Err(Error::Invalid("Dafny text with `decreases *`"));
    }
    Ok(())
}

/// The kind of declaration that `text` begins, if it begins with a keyword followed directly by
/// `(`: this version has no type parameters.
fn kind_of(text: &[u8]) -> Option<Kind> {
    [Kind::Method, Kind::Lemma]
        .into_iter()
        .chain(FUNCTIONS.into_iter().map(Kind::Function))
        .find(|k| {
            text.strip_prefix(k.keyword().as_bytes())
                .is_some_and(|rest| rest.starts_with(b"("))
        })
}

/// The source of a form, if it is Dafny text whose `links` are its names.
pub fn source(form: &Value) -> Result<(Source, Names), Error> {
    let source = Source::read(form, SOURCE)?;
    check_text(source.text.as_bytes())?;
    let names = source.checked()?;
    Ok((source, names))
}

fn check_language(language: &Hash) -> Result<(), Error> {
    if *language != language_hash() {
        return Err(Error::Invalid("an object that isn't in dafny"));
    }
    Ok(())
}

/// The goal's `spec`, if the goal is well-formed.
pub fn check_goal(goal: &Goal) -> Result<(Source, Names), Error> {
    check_language(&goal.language)?;
    let (spec, names) = source(&goal.spec)?;
    match kind_of(spec.text.as_bytes()) {
        Some(Kind::Method | Kind::Lemma) => {}
        _ => {
            return Err(Error::Invalid(
                "a spec that doesn't begin with `method(` or `lemma(`",
            ))
        }
    }
    if words(spec.text.as_bytes()).any(|w| w == b"modifies") {
        return Err(Error::Invalid("a spec with `modifies`"));
    }
    if !names.goals.is_empty() {
        return Err(Error::Invalid("a spec that cites a goal"));
    }
    Ok((spec, names))
}

/// The definition's `body`, if the definition is well-formed.
pub fn check_definition(definition: &Definition) -> Result<(Source, Names), Error> {
    check_language(&definition.language)?;
    let (body, names) = source(&definition.body)?;
    if !matches!(kind_of(body.text.as_bytes()), Some(Kind::Function(_))) {
        return Err(Error::Invalid(
            "a body that doesn't begin with `function(`, `predicate(`, `ghost function(` or `ghost predicate(`",
        ));
    }
    if !names.goals.is_empty() {
        return Err(Error::Invalid("a body that cites a goal"));
    }
    Ok((body, names))
}

/// The construction's `term`, if the construction is well-formed.
pub fn check_construction(construction: &Construction) -> Result<(Source, Names), Error> {
    let (term, names) = source(&construction.term)?;
    let text = term.text.as_bytes();
    if !text.starts_with(b"{") || !text.ends_with(b"}") {
        return Err(Error::Invalid("a term that isn't a block"));
    }
    Ok((term, names))
}

struct Declaration {
    name: String,
    needs: BTreeSet<String>,
    text: String,
}

fn utf8(bytes: &[u8]) -> Result<&str, Error> {
    core::str::from_utf8(bytes).map_err(|_| Error::Invalid("Dafny text that isn't UTF-8"))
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

fn needs_of(names: &[&Names]) -> BTreeSet<String> {
    let mut needs = BTreeSet::new();
    for n in names {
        needs.extend(n.goals.iter().map(crate::names::name));
        needs.extend(n.others.iter().map(crate::names::name));
    }
    needs
}

/// A method or lemma: a goal's named `spec` and a construction's term.
fn function(
    name: String,
    spec: &(Source, Names),
    term: &(Source, Names),
) -> Result<Declaration, Error> {
    let mut text = named(spec.0.text.as_bytes(), &name)?;
    text.push('\n');
    text.push_str(&term.0.text);
    text.push_str("\n\n");
    Ok(Declaration {
        needs: needs_of(&[&spec.1, &term.1]),
        name,
        text,
    })
}

/// The declaration of an open cited goal: a method or lemma with no body, whose contract Dafny
/// assumes.
fn assumed(name: String, spec: &(Source, Names)) -> Result<Declaration, Error> {
    let mut attributed = String::from("{:axiom} ");
    attributed.push_str(&name);
    let mut text = named(spec.0.text.as_bytes(), &attributed)?;
    text.push_str("\n\n");
    Ok(Declaration {
        needs: needs_of(&[&spec.1]),
        name,
        text,
    })
}

fn definition(name: String, body: &(Source, Names)) -> Result<Declaration, Error> {
    let mut text = named(body.0.text.as_bytes(), &name)?;
    text.push_str("\n\n");
    Ok(Declaration {
        needs: needs_of(&[&body.1]),
        name,
        text,
    })
}

/// The module that composition forms for `construction` checked against `goal`, with a closed
/// filling: `objects` holds the cited goals, the definitions and the constructions of the filling,
/// by content hash, and `filling` the content hash of the construction assigned to each cited
/// goal, by the goal's content hash. Fails if a cited goal is open.
pub fn module(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<String, Error> {
    module_with_open_goals(construction, goal, objects, filling)?.complete()
}

/// The module that composition forms for `construction` checked against `goal`, and the cited
/// goals it leaves open: as `module`, but a cited goal that `filling` assigns no construction is
/// open, and declared as a method or lemma whose contract Dafny assumes. With an empty filling,
/// this is the module of acceptance.
pub fn module_with_open_goals(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<Composed<String>, Error> {
    let goal_at = |h: &Hash| match objects.get(h) {
        Some(Object::Goal(g)) => Ok(g),
        _ => Err(Error::Invalid("a cited goal that is missing")),
    };
    let construction_at = |h: &Hash| match objects.get(h) {
        Some(Object::Construction(c)) => Ok(c),
        _ => Err(Error::Invalid("a construction that is missing")),
    };
    let mut declarations: BTreeMap<String, Declaration> = BTreeMap::new();
    let mut functions: Vec<(String, &Construction, &Goal)> = alloc::vec![(
        crate::names::name(&construction.content_hash()),
        construction,
        goal
    )];
    let mut definitions: Vec<Hash> = Vec::new();
    let mut open: BTreeSet<Hash> = BTreeSet::new();
    while let Some((name, c, g)) = functions.pop() {
        if declarations.contains_key(&name) {
            continue;
        }
        let spec = check_goal(g)?;
        let term = check_construction(c)?;
        definitions.extend(spec.1.others.iter().copied());
        definitions.extend(term.1.others.iter().copied());
        for cited in term.1.goals.iter() {
            let cited_goal = goal_at(cited)?;
            if cited_goal.language != goal.language {
                return Err(Error::Invalid("a cited goal in another language"));
            }
            match filling.get(cited) {
                Some(filler) => functions.push((
                    crate::names::name(cited),
                    construction_at(filler)?,
                    cited_goal,
                )),
                None => {
                    let name = crate::names::name(cited);
                    if !declarations.contains_key(&name) {
                        let spec = check_goal(cited_goal)?;
                        definitions.extend(spec.1.others.iter().copied());
                        open.insert(*cited);
                        declarations.insert(name.clone(), assumed(name, &spec)?);
                    }
                }
            }
        }
        declarations.insert(name.clone(), function(name, &spec, &term)?);
    }
    declare_definitions(&mut declarations, definitions, objects, &goal.language)?;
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
    let body = check_definition(definition)?;
    let mut declarations: BTreeMap<String, Declaration> = BTreeMap::new();
    let name = crate::names::name(&definition.content_hash());
    let cited: Vec<Hash> = body.1.others.iter().copied().collect();
    declarations.insert(name.clone(), self::definition(name, &body)?);
    declare_definitions(&mut declarations, cited, objects, &definition.language)?;
    place(&declarations)
}

fn declare_definitions(
    declarations: &mut BTreeMap<String, Declaration>,
    mut definitions: Vec<Hash>,
    objects: &BTreeMap<Hash, Object>,
    language: &Hash,
) -> Result<(), Error> {
    while let Some(h) = definitions.pop() {
        let name = crate::names::name(&h);
        if declarations.contains_key(&name) {
            continue;
        }
        let d = match objects.get(&h) {
            Some(Object::Definition(d)) => d,
            _ => return Err(Error::Invalid("a definition that is missing")),
        };
        if d.language != *language {
            return Err(Error::Invalid("a definition in another language"));
        }
        let body = check_definition(d)?;
        definitions.extend(body.1.others.iter().copied());
        declarations.insert(name.clone(), definition(name, &body)?);
    }
    Ok(())
}

fn place(declarations: &BTreeMap<String, Declaration>) -> Result<String, Error> {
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
