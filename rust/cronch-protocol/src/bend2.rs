//! The Bend 2 language definition (spec/languages/bend2.md): the rules of its specifications, terms
//! and definitions that bytes can show, and composition. Acceptance needs Bend itself, and is not
//! here.

use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
pub use crate::names::{name, Composed, Names, Reference, Source};
use crate::object::{Construction, Definition, Goal, Language, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

/// The words that Bend text may not contain.
pub const EXCLUDED: [&str; 2] = ["import", "unsafe"];

/// The SHA-256 of the `base.bend` of Bend 2.0.41: the prelude of the language of the vectors.
pub const BASE_2_0_41: &str = "bf00428ba6320fc92de5db11d2c2efd59ebbea8716b0ff8406b19e6f0a97676a";

/// The `bend2` language whose prelude is the Base library with SHA-256 `base`, in lowercase hex.
pub fn language_of(base: &str) -> Language {
    use crate::language::{bend2, form, language};
    language(
        &bend2(),
        form(
            "bend2/prelude",
            alloc::vec![("base", crate::wire::text(base))],
        ),
    )
}

/// The language of Bend 2.0.41's Base library.
pub fn language() -> Language {
    language_of(BASE_2_0_41)
}

/// The content hash of the language of Bend 2.0.41's Base library.
pub fn language_hash() -> Hash {
    Object::Language(language()).content_hash()
}

/// The word by which a term or a definition's body names its own declaration.
pub const SELF: &str = "self";

/// The type of a `bend2` form.
pub const SOURCE: &str = "bend2/source";

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn words(text: &[u8]) -> impl Iterator<Item = &[u8]> {
    text.split(|b| !is_word_byte(*b)).filter(|w| !w.is_empty())
}

pub fn check_text(text: &[u8]) -> Result<(), Error> {
    let text =
        core::str::from_utf8(text).map_err(|_| Error::Invalid("Bend text that isn't UTF-8"))?;
    if text.is_empty() {
        return Err(Error::Invalid("empty Bend text"));
    }
    if text.chars().any(|c| c.is_ascii_control() && c != '\n') {
        return Err(Error::Invalid("a control character in Bend text"));
    }
    let bytes = text.as_bytes();
    let blank = |b: Option<&u8>| matches!(b, Some(b' ' | b'\n'));
    if blank(bytes.first()) || blank(bytes.last()) {
        return Err(Error::Invalid("Bend text that begins or ends with a blank"));
    }
    if text.contains('#') {
        return Err(Error::Invalid("Bend text with a comment"));
    }
    if text.contains('?') {
        return Err(Error::Invalid("Bend text with `?`"));
    }
    if words(bytes).any(|word| EXCLUDED.iter().any(|x| x.as_bytes() == word)) {
        return Err(Error::Invalid("Bend text with an excluded word"));
    }
    Ok(())
}

/// The head and the body of a term or a definition's text: its first line, which begins with `(`,
/// and the rest, which is not empty.
fn split(text: &str) -> Result<(&str, &str), Error> {
    match text.split_once('\n') {
        Some((head, body)) if head.starts_with('(') && !body.is_empty() => Ok((head, body)),
        _ => Err(Error::Invalid(
            "a text whose first line doesn't begin with `(`, or with no line after it",
        )),
    }
}

/// The source of a form, if it is Bend text whose `links` are its names.
pub fn source(form: &Value) -> Result<(Source, Names), Error> {
    let source = Source::read(form, SOURCE)?;
    check_text(source.text.as_bytes())?;
    let names = source.checked()?;
    Ok((source, names))
}

fn check_language(language: &Hash) -> Result<(), Error> {
    if *language != language_hash() {
        return Err(Error::Invalid(
            "an object that isn't in this bend2 language",
        ));
    }
    Ok(())
}

/// The goal's `spec`, if the goal is well-formed.
pub fn check_goal(goal: &Goal) -> Result<(Source, Names), Error> {
    check_language(&goal.language)?;
    let (spec, names) = source(&goal.spec)?;
    if !names.goals.is_empty() {
        return Err(Error::Invalid("a spec that cites a goal"));
    }
    if words(spec.text.as_bytes()).any(|w| w == SELF.as_bytes()) {
        return Err(Error::Invalid("a spec with the word `self`"));
    }
    Ok((spec, names))
}

/// The definition's `body`, if the definition is well-formed.
pub fn check_definition(definition: &Definition) -> Result<(Source, Names), Error> {
    check_language(&definition.language)?;
    let (body, names) = source(&definition.body)?;
    split(&body.text)?;
    if !names.goals.is_empty() {
        return Err(Error::Invalid("a body that cites a goal"));
    }
    Ok((body, names))
}

/// The construction's `term`, if the construction is well-formed.
pub fn check_construction(construction: &Construction) -> Result<(Source, Names), Error> {
    let (term, names) = source(&construction.term)?;
    let (head, _) = split(&term.text)?;
    if !head.ends_with(')') {
        return Err(Error::Invalid(
            "a term whose first line doesn't end with `)`",
        ));
    }
    Ok((term, names))
}

struct Declaration {
    name: String,
    needs: BTreeSet<String>,
    text: String,
}

/// `text` with two spaces before each line that isn't empty.
fn indented(text: &str) -> String {
    let mut out = String::new();
    for (i, line) in text.split('\n').enumerate() {
        if i > 0 {
            out.push('\n');
        }
        if !line.is_empty() {
            out.push_str("  ");
            out.push_str(line);
        }
    }
    out
}

/// `text` with each word `self` replaced by `name`.
fn named(text: &str, name: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in text.chars().chain(core::iter::once('\n')) {
        if c.is_ascii() && is_word_byte(c as u8) {
            word.push(c);
            continue;
        }
        out.push_str(if word == SELF { name } else { &word });
        word.clear();
        out.push(c);
    }
    out.pop();
    out
}

/// `def <name><head>:`, a line feed, and the body, indented, with `self` replaced by `name`.
fn def(name: &str, text: &str) -> Result<String, Error> {
    let text = named(text, name);
    let (head, body) = split(&text)?;
    let mut out = String::from("def ");
    out.push_str(name);
    out.push_str(head);
    out.push_str(":\n");
    out.push_str(&indented(body));
    out.push_str("\n\n");
    Ok(out)
}

/// `law <name>:`, a line feed, and the spec, indented.
fn law(name: &str, spec: &str) -> String {
    let mut out = String::from("law ");
    out.push_str(name);
    out.push_str(":\n");
    out.push_str(&indented(spec));
    out.push_str("\n\n");
    out
}

fn needs_of(names: &[&Names]) -> BTreeSet<String> {
    let mut needs = BTreeSet::new();
    for n in names {
        needs.extend(n.goals.iter().map(crate::names::name));
        needs.extend(n.others.iter().map(crate::names::name));
    }
    needs
}

/// A law and the def that proves it: a goal's `spec` and a construction's term, named `name`.
fn proved(
    name: String,
    spec: &(Source, Names),
    term: &(Source, Names),
) -> Result<Declaration, Error> {
    let mut text = law(&name, &spec.0.text);
    text.push_str(&def(&name, &term.0.text)?);
    Ok(Declaration {
        needs: needs_of(&[&spec.1, &term.1]),
        name,
        text,
    })
}

/// The declaration of an open cited goal: its law, and an `@unsafe` def that calls itself, which
/// Bend takes as given and names, with every declaration that uses it.
fn assumed(name: String, spec: &(Source, Names)) -> Declaration {
    let mut text = law(&name, &spec.0.text);
    text.push_str("@unsafe def ");
    text.push_str(&name);
    text.push_str("():\n  ");
    text.push_str(&name);
    text.push_str("()\n\n");
    Declaration {
        needs: needs_of(&[&spec.1]),
        name,
        text,
    }
}

fn definition(name: String, body: &(Source, Names)) -> Result<Declaration, Error> {
    Ok(Declaration {
        text: def(&name, &body.0.text)?,
        needs: needs_of(&[&body.1]),
        name,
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
/// open, and declared as a law whose def is `@unsafe`. With an empty filling, this is the module of
/// acceptance relative to the holes.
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
    let mut laws: Vec<(String, &Construction, &Goal)> = alloc::vec![(
        crate::names::name(&construction.content_hash()),
        construction,
        goal
    )];
    let mut definitions: Vec<Hash> = Vec::new();
    let mut open: BTreeSet<Hash> = BTreeSet::new();
    while let Some((name, c, g)) = laws.pop() {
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
                Some(filler) => laws.push((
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
                        declarations.insert(name.clone(), assumed(name, &spec));
                    }
                }
            }
        }
        declarations.insert(name.clone(), proved(name, &spec, &term)?);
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

/// `import Base`, then each declaration once its needs are placed, the least name first.
fn place(declarations: &BTreeMap<String, Declaration>) -> Result<String, Error> {
    let mut placed: BTreeSet<String> = BTreeSet::new();
    let mut out = String::from("import Base\n\n");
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
