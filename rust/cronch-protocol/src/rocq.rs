//! The Rocq language definition (spec/languages/rocq.md): the rules of its specifications, terms
//! and definitions that bytes can show, and composition. Acceptance needs Rocq itself, and is not
//! here.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::form::{self, Form};
use crate::hash::Hash;
pub use crate::names::{citation_name, hole_name, references, Composed, References};
use crate::object::{Construction, Definition, Goal, Object};
use crate::wire::map;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

pub const PREFIX: &str = "rocq@";
pub const SOURCE: &str = "rocq/source";
pub const FILE: &str = "rocq/file";

/// The first identifiers of the libraries that a release ships.
pub const RESERVED: [&str; 2] = ["Corelib", "Ltac2"];

pub fn is_rocq(spec_lang: &str) -> bool {
    spec_lang.len() > PREFIX.len() && spec_lang.starts_with(PREFIX)
}

/// The name of the definition that states a goal's type.
pub fn goal_name(goal: &Hash) -> String {
    let mut name = String::from("goal_");
    name.push_str(&citation_name(goal));
    name
}

/// A `spec` or `term`: Rocq text and the library files it imports, in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    pub imports: Vec<Hash>,
    pub text: String,
}

/// A definition's `body`: a library file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct File {
    pub path: String,
    pub text: String,
}

fn utf8(bytes: &[u8]) -> Result<String, Error> {
    String::from_utf8(bytes.to_vec()).map_err(|_| Error::Invalid("Rocq text that isn't UTF-8"))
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

fn fields<'a>(value: &'a Value, keys: &[&'static str]) -> Result<Vec<&'a Value>, Error> {
    let Value::Map(entries) = value else {
        return Err(Error::Invalid("a typed form that isn't a map"));
    };
    if entries
        .iter()
        .any(|(k, _)| k != b"type" && !keys.iter().any(|key| key.as_bytes() == k))
    {
        return Err(Error::Invalid("a typed form with a key it doesn't have"));
    }
    keys.iter()
        .map(|key| {
            entries
                .iter()
                .find(|(k, _)| k == key.as_bytes())
                .map(|(_, v)| v)
                .ok_or(Error::Missing(key))
        })
        .collect()
}

fn text_of(value: &Value) -> Result<String, Error> {
    match value {
        Value::Text(t) => String::from_utf8(t.clone()).map_err(|_| Error::NotCanonical),
        _ => Err(Error::Invalid("a field that isn't text")),
    }
}

impl Source {
    pub fn to_value(&self) -> Value {
        map(vec![
            ("type", Value::Text(SOURCE.as_bytes().to_vec())),
            (
                "imports",
                Value::Array(self.imports.iter().map(crate::wire::hash).collect()),
            ),
            ("text", Value::Text(self.text.as_bytes().to_vec())),
        ])
    }

    /// The bytes of the item: Rocq text alone where it imports nothing.
    pub fn encode(&self) -> Vec<u8> {
        if self.imports.is_empty() {
            self.text.as_bytes().to_vec()
        } else {
            cbor::encode(&self.to_value())
        }
    }

    /// A well-formed `spec` or `term`.
    pub fn read(bytes: &[u8]) -> Result<Source, Error> {
        let source = match form::form(bytes)? {
            Form::Text => Source {
                imports: Vec::new(),
                text: utf8(bytes)?,
            },
            Form::Typed { name, value } if name == SOURCE => {
                let found = fields(&value, &["imports", "text"])?;
                let [imports, text] = found.as_slice() else {
                    return Err(Error::Invalid("a source form without its fields"));
                };
                let Value::Array(items) = imports else {
                    return Err(Error::Invalid("imports that aren't an array"));
                };
                let imports = items
                    .iter()
                    .map(|item| match item {
                        Value::Bytes(b) => Hash::from_multihash(b)
                            .ok_or(Error::Invalid("an import that isn't a hash")),
                        _ => Err(Error::Invalid("an import that isn't a hash")),
                    })
                    .collect::<Result<Vec<Hash>, Error>>()?;
                if imports.is_empty() {
                    return Err(Error::Invalid("a source form with no imports"));
                }
                if imports.iter().collect::<BTreeSet<_>>().len() != imports.len() {
                    return Err(Error::Invalid("a source form that repeats an import"));
                }
                Source {
                    imports,
                    text: text_of(text)?,
                }
            }
            Form::Typed { .. } => {
                return Err(Error::Invalid("a typed form that isn't rocq/source"))
            }
        };
        check_text(&source.text)?;
        Ok(source)
    }

    fn import_set(&self) -> BTreeSet<Hash> {
        self.imports.iter().copied().collect()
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
            ("type", Value::Text(FILE.as_bytes().to_vec())),
            ("path", Value::Text(self.path.as_bytes().to_vec())),
            ("text", Value::Text(self.text.as_bytes().to_vec())),
        ])
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    /// A well-formed definition's `body`.
    pub fn read(bytes: &[u8]) -> Result<File, Error> {
        let Form::Typed { name, value } = form::form(bytes)? else {
            return Err(Error::Invalid("a body that isn't rocq/file"));
        };
        if name != FILE {
            return Err(Error::Invalid("a body that isn't rocq/file"));
        }
        let found = fields(&value, &["path", "text"])?;
        let [path, text] = found.as_slice() else {
            return Err(Error::Invalid("a file without its fields"));
        };
        let file = File {
            path: text_of(path)?,
            text: text_of(text)?,
        };
        check_path(&file.path)?;
        if file.text.is_empty() || has_control(&file.text) {
            return Err(Error::Invalid(
                "a file whose text is empty or has a control character",
            ));
        }
        if file.text.contains("sha256_") {
            return Err(Error::Invalid("a file whose text holds `sha256_`"));
        }
        Ok(file)
    }

    /// The file's path in the directory that composition forms.
    pub fn file_path(&self) -> String {
        let mut out = self.path.replace('.', "/");
        out.push_str(".v");
        out
    }
}

pub fn check_goal(goal: &Goal) -> Result<(), Error> {
    if !is_rocq(&goal.spec_lang) {
        return Err(Error::Invalid("a goal that isn't in rocq"));
    }
    let spec = Source::read(&goal.spec)?;
    let refs = references(spec.text.as_bytes())?;
    if !refs.holes.is_empty() {
        return Err(Error::Invalid("a spec that refers to a hole"));
    }
    let imports = spec.import_set();
    if !imports.is_disjoint(&refs.citations) {
        return Err(Error::Invalid("a spec that imports what it cites"));
    }
    if imports
        .union(&refs.citations)
        .copied()
        .collect::<BTreeSet<_>>()
        != goal.context
    {
        return Err(Error::Invalid(
            "a context that isn't the spec's imports and citations",
        ));
    }
    Ok(())
}

pub fn check_definition(definition: &Definition) -> Result<(), Error> {
    if !is_rocq(&definition.spec_lang) {
        return Err(Error::Invalid("a definition that isn't in rocq"));
    }
    File::read(&definition.body).map(|_| ())
}

/// Whether `construction` is well-formed as a construction for `goal`.
pub fn check_construction(construction: &Construction, goal: &Goal) -> Result<(), Error> {
    check_goal(goal)?;
    if construction.goal != goal.content_hash() {
        return Err(Error::Invalid("a construction for another goal"));
    }
    let term = Source::read(&construction.term)?;
    for (_, hole) in construction.holes.iter() {
        check_goal(hole)?;
        if hole.spec_lang != goal.spec_lang {
            return Err(Error::Invalid("a hole in another language"));
        }
    }
    let refs = references(term.text.as_bytes())?;
    let holes: BTreeSet<Hash> = construction.holes.iter().map(|(h, _)| *h).collect();
    if refs.holes != holes {
        return Err(Error::Invalid(
            "a term whose holes aren't its construction's",
        ));
    }
    let imports = term.import_set();
    if !imports.is_subset(&construction.deps) {
        return Err(Error::Invalid("an import that isn't in deps"));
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
    if !construction
        .deps
        .iter()
        .all(|h| imports.contains(h) || refs.citations.contains(h))
    {
        return Err(Error::Invalid(
            "deps that the term neither imports nor cites",
        ));
    }
    Ok(())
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
    language: String,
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
            _ => Err(Error::Invalid("a goal that is missing")),
        }
    }

    fn construction(&self, h: &Hash) -> Result<Construction, Error> {
        match self.object(h)? {
            Object::Construction(c) => Ok(c.clone()),
            _ => Err(Error::Invalid(
                "a hash that names a definition where a construction belongs",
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
                    "a hash that names a construction where a definition belongs",
                ))
            }
        };
        check_definition(&d)?;
        if d.spec_lang != self.language {
            return Err(Error::Invalid("a definition in another language"));
        }
        let file = File::read(&d.body)?;
        match self.paths.get(&file.path) {
            Some(other) if other == h => return Ok(file.path),
            Some(_) => return Err(Error::Invalid("two definitions with the same path")),
            None => {}
        }
        self.paths.insert(file.path.clone(), *h);
        let mut needs = BTreeSet::new();
        for cited in d.context.iter() {
            needs.insert(self.library(cited)?);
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

    /// The file `goal_sha256_<g>.v` of `goal`, and those it needs.
    fn goal_file(&mut self, goal: &Goal) -> Result<String, Error> {
        let name = goal_name(&goal.content_hash());
        if self.files.contains_key(&(name.clone() + ".v")) {
            return Ok(name);
        }
        check_goal(goal)?;
        if goal.spec_lang != self.language {
            return Err(Error::Invalid("a goal in another language"));
        }
        self.insert(name.clone() + ".v", BTreeSet::new(), String::new());
        let spec = Source::read(&goal.spec)?;
        let mut needs = BTreeSet::new();
        let mut contents = Self::requires(&self.imports(&spec)?, &mut needs);
        let mut cited = Vec::new();
        for h in references(spec.text.as_bytes())?.citations.iter() {
            let c = self.construction(h)?;
            cited.push(self.construction_file(citation_name(h), &c, None)?);
        }
        contents.push_str(&Self::requires(&cited, &mut needs));
        contents.push_str("Definition ");
        contents.push_str(&name);
        contents.push_str(" :=\n");
        contents.push_str(&spec.text);
        contents.push_str(".\n");
        self.insert(name.clone() + ".v", needs, contents);
        Ok(name)
    }

    /// The file `<name>.v` that defines `name` as `c`'s term, of the type of `c`'s goal, or of
    /// `hole` where `c` fills it.
    fn construction_file(
        &mut self,
        name: String,
        c: &Construction,
        hole: Option<&Goal>,
    ) -> Result<String, Error> {
        if self.files.contains_key(&(name.clone() + ".v")) {
            return Ok(name);
        }
        let goal = match hole {
            Some(h) if h.content_hash() != c.goal => {
                return Err(Error::Invalid(
                    "a filling with a construction for another goal",
                ))
            }
            Some(h) => h.clone(),
            None => self.goal(&c.goal)?,
        };
        check_construction(c, &goal)?;
        self.insert(name.clone() + ".v", BTreeSet::new(), String::new());
        let type_name = self.goal_file(&goal)?;
        let spec = Source::read(&goal.spec)?;
        let term = Source::read(&c.term)?;
        let mut needs = BTreeSet::new();
        let mut imports = self.imports(&spec)?;
        imports.extend(self.imports(&term)?);
        let mut contents = Self::requires(&imports, &mut needs);
        contents.push_str(&Self::requires(
            core::slice::from_ref(&type_name),
            &mut needs,
        ));
        let refs = references(term.text.as_bytes())?;
        let mut referred = Vec::new();
        for h in refs.citations.iter() {
            let cited = self.construction(h)?;
            referred.push(self.construction_file(citation_name(h), &cited, None)?);
        }
        for (h, hole_goal) in c.holes.iter() {
            referred.push(self.hole_file(h, hole_goal)?);
        }
        referred.sort();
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

    fn hole_file(&mut self, h: &Hash, goal: &Goal) -> Result<String, Error> {
        let name = hole_name(h);
        if self.files.contains_key(&(name.clone() + ".v")) {
            return Ok(name);
        }
        match self.filling.get(h).copied() {
            Some(filler) => {
                let c = self.construction(&filler)?;
                self.construction_file(name, &c, Some(goal))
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
    language: &str,
    objects: &'a BTreeMap<Hash, Object>,
    filling: &'a BTreeMap<Hash, Hash>,
) -> Composer<'a> {
    Composer {
        objects,
        filling,
        language: String::from(language),
        open: BTreeSet::new(),
        files: BTreeMap::new(),
        paths: BTreeMap::new(),
    }
}

/// The files that composition forms for `construction`, by path, in order: `objects` holds the
/// cited constructions and definitions and the goal of each construction, by content hash, and
/// `filling` the content hash of the construction that fills each hole, by its goal's content
/// hash. Fails if a hole is open.
pub fn files(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<Vec<(String, String)>, Error> {
    files_with_open_holes(construction, objects, filling)?.complete()
}

/// The files that composition with open holes forms for `construction`, and the holes it leaves
/// open: as `files`, but a hole that `filling` doesn't fill is open, and declared as an axiom.
pub fn files_with_open_holes(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<Composed<Vec<(String, String)>>, Error> {
    let goal = match objects.get(&construction.goal) {
        Some(Object::Goal(g)) => g,
        _ => return Err(Error::Invalid("a construction whose goal is missing")),
    };
    let mut c = composer(&goal.spec_lang, objects, filling);
    c.construction_file(
        citation_name(&construction.content_hash()),
        construction,
        None,
    )?;
    let open = core::mem::take(&mut c.open);
    Ok(Composed {
        formed: c.place()?,
        open,
    })
}

/// The files that composition forms for `definition` alone: `objects` holds the definitions it
/// cites, by content hash.
pub fn definition_files(
    definition: &Definition,
    objects: &BTreeMap<Hash, Object>,
) -> Result<Vec<(String, String)>, Error> {
    check_definition(definition)?;
    let mut with_it = objects.clone();
    let h = definition.content_hash();
    with_it.insert(h, Object::Definition(definition.clone()));
    let none = BTreeMap::new();
    let mut c = composer(&definition.spec_lang, &with_it, &none);
    c.library(&h)?;
    c.place()
}
