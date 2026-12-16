//! The Rocq language definition (spec/languages/rocq.md): the rules of its specifications, terms
//! and definitions that bytes can show, and composition. Acceptance needs Rocq itself, and is not
//! here.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::names::{check_links, links_value, names, read_links};
pub use crate::names::{name, Composed, Names, Reference};
use crate::object::{Construction, Definition, Goal, Language, Object};
use crate::wire::{self, map, Fields};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

pub const SOURCE: &str = "rocq/source";
pub const FILE: &str = "rocq/file";

/// The first identifiers of the libraries that a release ships.
pub const RESERVED: [&str; 2] = ["Corelib", "Ltac2"];

/// The git tree ids of `theories` (`Corelib` and `Ltac2`) and `plugins` in the commit of release
/// `9.3.0`.
pub const THEORIES: &str = "ee16b4a05d720d9f8a8a358507d545d94c777284";
pub const PLUGINS: &str = "012a36b0080080ff17f24c2b2690a0e307b2f56d";

/// The `rocq` language whose prelude is the libraries and plugins with these git tree ids.
pub fn language_of(theories: &str, plugins: &str) -> Language {
    use crate::language::{form, language, rocq};
    language(
        &rocq(),
        form(
            "rocq/prelude",
            alloc::vec![
                ("theories", crate::wire::text(theories)),
                ("plugins", crate::wire::text(plugins)),
            ],
        ),
    )
}

/// The `rocq` language of release `9.3.0`.
pub fn language() -> Language {
    language_of(THEORIES, PLUGINS)
}

/// The content hash of the `rocq` language.
pub fn language_hash() -> Hash {
    Object::Language(language()).content_hash()
}

/// A `spec` or `term`: Rocq text, the library files it imports, in order, and its references.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    pub imports: Vec<Hash>,
    pub text: String,
    pub links: Vec<Reference>,
}

/// A definition's `body`: a library file, and the library files it requires.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct File {
    pub path: String,
    pub text: String,
    pub requires: Vec<Hash>,
}

fn has_control(text: &str) -> bool {
    text.chars()
        .any(|c| c.is_control() && c != '\t' && c != '\n')
}

/// Whether `text` holds `.` followed by a tab, a line feed or a space: the end of a sentence.
pub fn has_full_stop(text: &str) -> bool {
    text.as_bytes()
        .windows(2)
        .any(|w| w[0] == b'.' && matches!(w[1], b'\t' | b'\n' | b' '))
}

pub fn check_text(text: &str) -> Result<(), Error> {
    if text.is_empty() {
        return Err(Error::Invalid("empty Rocq text"));
    }
    if has_control(text) {
        return Err(Error::Invalid("a control character in Rocq text"));
    }
    let blank = |c: char| c == '\t' || c == '\n' || c == ' ';
    if text.starts_with(blank) || text.ends_with(blank) {
        return Err(Error::Invalid(
            "Rocq text that begins or ends with whitespace",
        ));
    }
    if has_full_stop(text) || text.ends_with('.') {
        return Err(Error::Invalid("Rocq text that ends a sentence"));
    }
    Ok(())
}

fn to_links(value: Value) -> Result<Vec<Hash>, Error> {
    wire::to_array(value)?
        .iter()
        .map(|item| match item {
            Value::Link(b) => Hash::from_link(b).ok_or(Error::Invalid("a link that isn't a hash")),
            _ => Err(Error::Invalid("an item that isn't a link")),
        })
        .collect()
}

fn links_of(hashes: &[Hash]) -> Value {
    Value::Array(hashes.iter().map(Hash::to_link).collect())
}

impl Source {
    pub fn to_value(&self) -> Value {
        map(vec![
            ("type", wire::text(SOURCE)),
            ("imports", links_of(&self.imports)),
            ("text", wire::text(&self.text)),
            ("links", links_value(&self.links)),
        ])
    }

    /// A well-formed `spec` or `term`, and the names in its text.
    pub fn read(form: &Value) -> Result<(Source, Names), Error> {
        let mut f = Fields::of(form.clone(), SOURCE)?;
        let imports = to_links(f.required("imports")?)?;
        let text = wire::to_text(f.required("text")?)?;
        let links = read_links(f.required("links")?)?;
        f.finish()?;
        if imports.iter().collect::<BTreeSet<_>>().len() != imports.len() {
            return Err(Error::Invalid("a source form that repeats an import"));
        }
        check_text(&text)?;
        let found = check_links(&names(text.as_bytes())?, &links, |r| {
            matches!(r, Reference::Value(..))
        })?;
        Ok((
            Source {
                imports,
                text,
                links,
            },
            found,
        ))
    }

    /// The constructions it cites by value, each with the goal it is cited as a construction of.
    fn values(&self) -> impl Iterator<Item = (Hash, Hash)> + '_ {
        self.links.iter().filter_map(|r| match r {
            Reference::Value(c, g) => Some((*c, *g)),
            _ => None,
        })
    }

    /// The goals it cites.
    fn goals(&self) -> impl Iterator<Item = Hash> + '_ {
        self.links.iter().filter_map(|r| match r {
            Reference::Goal(g) => Some(*g),
            _ => None,
        })
    }
}

/// Whether `path` is a logical path that a library file may have.
pub fn check_path(path: &str) -> Result<(), Error> {
    let parts: Vec<&str> = path.split('.').collect();
    let identifier = |p: &&str| {
        p.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
            && p.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    };
    if parts.len() < 2 || !parts.iter().all(identifier) {
        return Err(Error::Invalid("a path that isn't two or more identifiers"));
    }
    if RESERVED.contains(&parts[0]) {
        return Err(Error::Invalid("a path in a library that the release ships"));
    }
    Ok(())
}

impl File {
    pub fn to_value(&self) -> Value {
        map(vec![
            ("type", wire::text(FILE)),
            ("path", wire::text(&self.path)),
            ("text", wire::text(&self.text)),
            ("requires", links_of(&self.requires)),
        ])
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    /// A well-formed definition's `body`.
    pub fn read(form: &Value) -> Result<File, Error> {
        let mut f = Fields::of(form.clone(), FILE)?;
        let path = wire::to_text(f.required("path")?)?;
        let text = wire::to_text(f.required("text")?)?;
        let requires = to_links(f.required("requires")?)?;
        f.finish()?;
        check_path(&path)?;
        if text.is_empty() || has_control(&text) {
            return Err(Error::Invalid(
                "a file whose text is empty or has a control character",
            ));
        }
        if text.contains("bafyrei") {
            return Err(Error::Invalid("a file whose text holds `bafyrei`"));
        }
        if !requires.windows(2).all(|w| w[0] < w[1]) {
            return Err(Error::Invalid("requires not in strictly ascending order"));
        }
        Ok(File {
            path,
            text,
            requires,
        })
    }

    /// The file's path in the directory that composition forms.
    pub fn file_path(&self) -> String {
        let mut out = self.path.replace('.', "/");
        out.push_str(".v");
        out
    }
}

fn check_language(language: &Hash) -> Result<(), Error> {
    if *language != language_hash() {
        return Err(Error::Invalid("an object that isn't in rocq"));
    }
    Ok(())
}

/// The goal's `spec`, if the goal is well-formed.
pub fn check_goal(goal: &Goal) -> Result<Source, Error> {
    check_language(&goal.language)?;
    let (spec, found) = Source::read(&goal.spec)?;
    if !found.goals.is_empty() {
        return Err(Error::Invalid("a spec that cites a goal"));
    }
    Ok(spec)
}

/// The definition's file, if the definition is well-formed.
pub fn check_definition(definition: &Definition) -> Result<File, Error> {
    check_language(&definition.language)?;
    File::read(&definition.body)
}

/// The construction's `term`, if the construction is well-formed.
pub fn check_construction(construction: &Construction) -> Result<Source, Error> {
    Source::read(&construction.term).map(|(term, _)| term)
}

/// A file that composition forms: its path, the logical paths it needs, and its contents.
struct Formed {
    path: String,
    needs: BTreeSet<String>,
    contents: String,
}

fn logical(path: &str) -> String {
    path.strip_suffix(".v").unwrap_or(path).replace('/', ".")
}

/// The objects that a composition reads, and the files it has formed so far.
struct Composer<'a> {
    objects: &'a BTreeMap<Hash, Object>,
    filling: &'a BTreeMap<Hash, Hash>,
    language: Hash,
    open: BTreeSet<Hash>,
    files: BTreeMap<String, Formed>,
    paths: BTreeMap<String, Hash>,
}

impl Composer<'_> {
    fn object(&self, h: &Hash) -> Result<&Object, Error> {
        self.objects
            .get(h)
            .ok_or(Error::Invalid("an object that is missing"))
    }

    fn goal(&self, h: &Hash) -> Result<Goal, Error> {
        match self.object(h)? {
            Object::Goal(g) => Ok(g.clone()),
            _ => Err(Error::Invalid(
                "a link that names no goal where a goal belongs",
            )),
        }
    }

    fn construction(&self, h: &Hash) -> Result<Construction, Error> {
        match self.object(h)? {
            Object::Construction(c) => Ok(c.clone()),
            _ => Err(Error::Invalid(
                "a link that names no construction where a construction belongs",
            )),
        }
    }

    fn insert(&mut self, path: String, needs: BTreeSet<String>, contents: String) {
        self.files.insert(
            path.clone(),
            Formed {
                path,
                needs,
                contents,
            },
        );
    }

    /// The logical path of the library file `h`, whose file and those it requires are formed.
    fn library(&mut self, h: &Hash) -> Result<String, Error> {
        let d = match self.object(h)? {
            Object::Definition(d) => d.clone(),
            _ => {
                return Err(Error::Invalid(
                    "a link that names no definition where a definition belongs",
                ))
            }
        };
        if d.language != self.language {
            return Err(Error::Invalid("a definition in another language"));
        }
        let file = check_definition(&d)?;
        match self.paths.get(&file.path) {
            Some(other) if other == h => return Ok(file.path),
            Some(_) => return Err(Error::Invalid("two definitions with the same path")),
            None => {}
        }
        self.paths.insert(file.path.clone(), *h);
        let mut needs = BTreeSet::new();
        for required in file.requires.iter() {
            needs.insert(self.library(required)?);
        }
        self.insert(file.file_path(), needs, file.text.clone());
        Ok(file.path)
    }

    /// The `Require Import` lines of `paths`, which are added to `needs`.
    fn requires(paths: &[String], needs: &mut BTreeSet<String>) -> String {
        let mut out = String::new();
        for p in paths {
            out.push_str("Require Import ");
            out.push_str(p);
            out.push_str(".\n");
            needs.insert(p.clone());
        }
        out
    }

    fn imports(&mut self, source: &Source) -> Result<Vec<String>, Error> {
        source.imports.iter().map(|h| self.library(h)).collect()
    }

    /// The files of the constructions that `source` cites by value, and of the goals it cites.
    fn referred(&mut self, source: &Source) -> Result<Vec<String>, Error> {
        let mut referred = Vec::new();
        for (c, g) in source.values().collect::<Vec<_>>() {
            let cited = self.construction(&c)?;
            let goal = self.goal(&g)?;
            referred.push(self.construction_file(crate::names::name(&c), &cited, &goal)?);
        }
        for g in source.goals().collect::<Vec<_>>() {
            let goal = self.goal(&g)?;
            referred.push(self.hole_file(&g, &goal)?);
        }
        referred.sort();
        Ok(referred)
    }

    /// The file `goal_<g>.v` of `goal`, and those it needs.
    fn goal_file(&mut self, goal: &Goal) -> Result<String, Error> {
        let name = type_name(&goal.content_hash());
        if self.files.contains_key(&(name.clone() + ".v")) {
            return Ok(name);
        }
        if goal.language != self.language {
            return Err(Error::Invalid("a goal in another language"));
        }
        let spec = check_goal(goal)?;
        self.insert(name.clone() + ".v", BTreeSet::new(), String::new());
        let mut needs = BTreeSet::new();
        let mut contents = Self::requires(&self.imports(&spec)?, &mut needs);
        let referred = self.referred(&spec)?;
        contents.push_str(&Self::requires(&referred, &mut needs));
        contents.push_str("Definition ");
        contents.push_str(&name);
        contents.push_str(" :=\n");
        contents.push_str(&spec.text);
        contents.push_str(".\n");
        self.insert(name.clone() + ".v", needs, contents);
        Ok(name)
    }

    /// The file `<name>.v` that defines `name` as `c`'s term, of the type that `goal` states.
    fn construction_file(
        &mut self,
        name: String,
        c: &Construction,
        goal: &Goal,
    ) -> Result<String, Error> {
        if self.files.contains_key(&(name.clone() + ".v")) {
            return Ok(name);
        }
        let term = check_construction(c)?;
        self.insert(name.clone() + ".v", BTreeSet::new(), String::new());
        let type_name = self.goal_file(goal)?;
        let spec = check_goal(goal)?;
        let mut needs = BTreeSet::new();
        let mut imports = self.imports(&spec)?;
        imports.extend(self.imports(&term)?);
        let mut contents = Self::requires(&imports, &mut needs);
        contents.push_str(&Self::requires(
            core::slice::from_ref(&type_name),
            &mut needs,
        ));
        let referred = self.referred(&term)?;
        contents.push_str(&Self::requires(&referred, &mut needs));
        contents.push_str("Definition ");
        contents.push_str(&name);
        contents.push_str(" : ");
        contents.push_str(&type_name);
        contents.push_str(" :=\n");
        contents.push_str(&term.text);
        contents.push_str(".\n");
        self.insert(name.clone() + ".v", needs, contents);
        Ok(name)
    }

    /// The file `<h>.v` of the cited goal `h`: its construction in the filling, or an
    /// axiom if it is open.
    fn hole_file(&mut self, h: &Hash, goal: &Goal) -> Result<String, Error> {
        let name = crate::names::name(h);
        if self.files.contains_key(&(name.clone() + ".v")) {
            return Ok(name);
        }
        match self.filling.get(h).copied() {
            Some(filler) => {
                let c = self.construction(&filler)?;
                self.construction_file(name, &c, goal)
            }
            None => {
                self.open.insert(*h);
                let type_name = self.goal_file(goal)?;
                let mut needs = BTreeSet::new();
                let mut contents = Self::requires(core::slice::from_ref(&type_name), &mut needs);
                contents.push_str("Axiom ");
                contents.push_str(&name);
                contents.push_str(" : ");
                contents.push_str(&type_name);
                contents.push_str(".\n");
                self.insert(name.clone() + ".v", needs, contents);
                Ok(name)
            }
        }
    }

    fn place(self) -> Result<Vec<(String, String)>, Error> {
        let mut placed: BTreeSet<String> = BTreeSet::new();
        let mut out = Vec::new();
        while out.len() < self.files.len() {
            let next = self
                .files
                .values()
                .find(|f| !placed.contains(&logical(&f.path)) && f.needs.is_subset(&placed))
                .ok_or(Error::Invalid("a composition whose needs form a cycle"))?;
            placed.insert(logical(&next.path));
            out.push((next.path.clone(), next.contents.clone()));
        }
        Ok(out)
    }
}

fn composer<'a>(
    language: Hash,
    objects: &'a BTreeMap<Hash, Object>,
    filling: &'a BTreeMap<Hash, Hash>,
) -> Composer<'a> {
    Composer {
        objects,
        filling,
        language,
        open: BTreeSet::new(),
        files: BTreeMap::new(),
        paths: BTreeMap::new(),
    }
}

/// The files that composition forms for `construction` checked against `goal`, with a closed
/// filling, by path, in order: `objects` holds the goals, constructions and definitions that the
/// objects involved link to, by content hash, and `filling` the content hash of the construction
/// assigned to each cited goal, by the goal's content hash. Fails if a cited goal is open.
pub fn files(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<Vec<(String, String)>, Error> {
    files_with_open_goals(construction, goal, objects, filling)?.complete()
}

/// The files that composition forms for `construction` checked against `goal`, and the cited
/// goals it leaves open: as `files`, but a cited goal that `filling` assigns no construction is
/// open, and declared as an axiom. With an empty filling, these are the files of acceptance.
pub fn files_with_open_goals(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<Composed<Vec<(String, String)>>, Error> {
    let mut c = composer(goal.language, objects, filling);
    c.construction_file(
        crate::names::name(&construction.content_hash()),
        construction,
        goal,
    )?;
    let open = core::mem::take(&mut c.open);
    Ok(Composed {
        formed: c.place()?,
        open,
    })
}

/// The files that composition forms for `definition` alone: `objects` holds the definitions it
/// requires, by content hash.
pub fn definition_files(
    definition: &Definition,
    objects: &BTreeMap<Hash, Object>,
) -> Result<Vec<(String, String)>, Error> {
    check_definition(definition)?;
    let mut with_it = objects.clone();
    let h = definition.content_hash();
    with_it.insert(h, Object::Definition(definition.clone()));
    let none = BTreeMap::new();
    let mut c = composer(definition.language, &with_it, &none);
    c.library(&h)?;
    c.place()
}

/// `goal_bafyrei...`: the name composition gives the type that a goal states, which no text
/// can name, since a name in a text can't continue an identifier.
pub fn type_name(goal: &Hash) -> String {
    let mut out = String::from("goal_");
    out.push_str(&crate::names::name(goal));
    out
}
