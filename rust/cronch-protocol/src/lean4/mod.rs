//! The Lean 4 language definition (spec/languages/lean4.md): source and kernel forms, the rules
//! that bytes can show, identity, composition, and the translation of Lean's declarations into
//! kernel form. Acceptance needs Lean itself, and is not here.

pub mod builtins;
mod compose;
mod identity;
mod json;
pub mod kernel;
pub mod programs;
mod recursors;
pub mod source;
pub mod translate;

use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
pub use crate::names::{name, Composed, Reference};
use crate::object::{Construction, Definition, Goal, Language, LanguageFamily, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use builtins::Builtin;
use kernel::{Item, Kernel, Ref};
pub use source::Source;

/// A release of Lean, and the commit it was built from: what an export names in its header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Release {
    pub name: String,
    pub commit: String,
}

/// The `lean4` family.
pub fn family() -> LanguageFamily {
    crate::language::lean4()
}

/// The language of `lean4` with this built-in table: empty, or the built-ins of
/// `builtins::NAMES`, each with its reference.
pub fn language(table: &[Builtin]) -> Language {
    crate::language::language(&family(), builtins::prelude(table))
}

/// The base language: the one whose table is empty, in which every built-in is declared.
pub fn base() -> Language {
    language(&[])
}

/// The built-in table of `language`, if it is a language of `lean4`.
pub fn table_of(language: &Language) -> Result<Vec<Builtin>, Error> {
    if language.family != Object::LanguageFamily(family()).content_hash() {
        return Err(Error::Invalid("a language that isn't one of lean4's"));
    }
    builtins::table(&language.prelude)
}

/// The built-in table of the language with content hash `h`, which `objects` holds.
pub fn table_in(objects: &BTreeMap<Hash, Object>, h: &Hash) -> Result<Vec<Builtin>, Error> {
    match objects.get(h) {
        Some(Object::Language(l)) => table_of(l),
        _ => Err(Error::Invalid("a language that is missing")),
    }
}

/// A component of a Lean name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum NamePart {
    Str(String),
    Num(u64),
}

/// A Lean name, by its components from the root. The anonymous name has none.
pub type Name = Vec<NamePart>;

/// A `spec`, `term` or `body` of this language.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Form {
    Source(Source),
    Kernel(Kernel),
}

/// The `type` of a form.
fn form_type(form: &Value) -> Option<&[u8]> {
    match form {
        Value::Map(entries) => entries.iter().find_map(|(k, v)| match v {
            Value::Text(t) if k.as_slice() == b"type" => Some(t.as_slice()),
            _ => None,
        }),
        _ => None,
    }
}

pub fn read(form: &Value) -> Result<Form, Error> {
    if form_type(form) == Some(source::SOURCE.as_bytes()) {
        Source::from_value(form).map(Form::Source)
    } else {
        Kernel::from_value(form).map(Form::Kernel)
    }
}

pub(crate) fn kernel_form(form: &Value) -> Result<Kernel, Error> {
    match read(form)? {
        Form::Kernel(k) => Ok(k),
        Form::Source(_) => Err(Error::Invalid(
            "a source-form item where kernel form belongs",
        )),
    }
}

fn expression(k: &Kernel) -> Result<(), Error> {
    if !matches!(k.item, Item::Expr) {
        return Err(Error::Invalid("a kernel form that isn't an expression"));
    }
    k.check()
}

/// The goal's `spec`, if the goal is well-formed. That its language is one of `lean4`'s needs the
/// language object: `table_of`.
pub fn check_goal(goal: &Goal) -> Result<Form, Error> {
    let spec = read(&goal.spec)?;
    match &spec {
        Form::Source(s) => source::check(s)?,
        Form::Kernel(k) => expression(k)?,
    }
    Ok(spec)
}

/// The construction's `term`, if the construction is well-formed as a construction for `goal`.
pub fn check_construction(construction: &Construction, goal: &Goal) -> Result<Form, Error> {
    let term = read(&construction.term)?;
    match (check_goal(goal)?, &term) {
        (Form::Source(_), Form::Source(t)) => source::check(t)?,
        (_, Form::Source(_)) => {
            return Err(Error::Invalid("a source-form term for a kernel-form goal"))
        }
        (g, Form::Kernel(t)) => {
            expression(t)?;
            if let Form::Kernel(g) = g {
                if g.table.uparams != t.table.uparams {
                    return Err(Error::Invalid("a term with other universe parameters"));
                }
            }
        }
    }
    Ok(term)
}

/// The definition's `body`, if the definition is well-formed.
pub fn check_definition(definition: &Definition) -> Result<Kernel, Error> {
    let k = kernel_form(&definition.body)?;
    if matches!(k.item, Item::Expr) {
        return Err(Error::Invalid("a definition that is an expression"));
    }
    k.check()?;
    if k.refs().iter().any(|r| matches!(r, Ref::Goal(_))) {
        return Err(Error::Invalid("a definition that cites a goal"));
    }
    Ok(k)
}

/// The identity key of a goal in `language` that states the type `t`, a `lean4/expr`: a
/// kernel-form goal's `spec`, or a source-form goal's elaborated type.
pub fn identity_key_of(language: &Language, t: &Kernel) -> Option<Vec<u8>> {
    let table = table_of(language).ok()?;
    expression(t).ok()?;
    let h = Object::Language(language.clone()).content_hash();
    identity::identity_key(&h, &table, &t.table, t.root()?)
}

/// The identity key of a kernel-form goal in `language`, the object its `language` links, or
/// `None` if it isn't one.
pub fn identity_key(goal: &Goal, language: &Language) -> Option<Vec<u8>> {
    if Object::Language(language.clone()).content_hash() != goal.language {
        return None;
    }
    match check_goal(goal).ok()? {
        Form::Kernel(k) => identity_key_of(language, &k),
        Form::Source(_) => None,
    }
}

pub fn identity(goal: &Goal, language: &Language) -> Option<Hash> {
    identity_key(goal, language).map(|k| Hash::of(&k))
}

/// The export that kernel composition forms for `construction` checked against `goal`, with a
/// closed filling, to be checked by `release`, whose language is `language`: `objects` holds
/// every object they reach and that language, and `filling` the content hash of the construction
/// assigned to each cited goal, by the goal's content hash. The goal is in `language` or in the
/// base language. Fails if a cited goal is open.
pub fn export(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    release: &Release,
    language: &Hash,
) -> Result<String, Error> {
    export_with_open_goals(construction, goal, objects, filling, release, language)?.complete()
}

/// The export that kernel composition forms for `construction` checked against `goal`, and the
/// cited goals it leaves open: as `export`, but a cited goal that `filling` assigns no
/// construction is open, and an axiom of its type named for it. With an empty filling, this is
/// the export of acceptance.
pub fn export_with_open_goals(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    release: &Release,
    language: &Hash,
) -> Result<Composed<String>, Error> {
    Ok(export_and_axioms(construction, goal, objects, filling, release, language)?.0)
}

/// What `export_with_open_goals` and `axioms_with_open_goals` give, for the work of one: the
/// export with the cited goals left open, and the axioms.
pub fn export_and_axioms(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    release: &Release,
    language: &Hash,
) -> Result<(Composed<String>, BTreeSet<Hash>), Error> {
    let table = checked_table(objects, &goal.language, language)?;
    compose::export(
        compose::Root::Construction(construction, goal),
        objects,
        filling,
        release,
        &table,
    )
}

/// The export of the kernel-form definition with content hash `definition`, for `release` to
/// check, from `objects`, which holds it and every object it reaches, and the cited goals it
/// leaves open: those that the constructions it cites by value cite, each declared as an axiom
/// of its type.
pub fn export_definition(
    definition: &Hash,
    objects: &BTreeMap<Hash, Object>,
    release: &Release,
    language: &Hash,
) -> Result<Composed<String>, Error> {
    let table = checked_table(objects, definition_language(definition, objects)?, language)?;
    let (export, _) = compose::export(
        compose::Root::Definition(*definition),
        objects,
        &BTreeMap::new(),
        release,
        &table,
    )?;
    Ok(export)
}

/// The axioms among the definitions that an export of `definition` involves, itself included,
/// other than the built-ins', and the cited goals it leaves open: no axioms if the definition may
/// be accepted.
pub fn definition_axioms(
    definition: &Hash,
    objects: &BTreeMap<Hash, Object>,
    language: &Hash,
) -> Result<Composed<BTreeSet<Hash>>, Error> {
    let table = checked_table(objects, definition_language(definition, objects)?, language)?;
    compose::axioms(
        compose::Root::Definition(*definition),
        objects,
        &BTreeMap::new(),
        &table,
    )
}

/// The table of `language`, the language of the checker that checks an object of language `of`:
/// `of` must be `language` or the base language, whose objects every language of `lean4` checks
/// with its own table.
fn checked_table(
    objects: &BTreeMap<Hash, Object>,
    of: &Hash,
    language: &Hash,
) -> Result<Vec<Builtin>, Error> {
    if of != language && *of != Object::Language(base()).content_hash() {
        return Err(Error::Invalid(
            "an object of another language than the checker's",
        ));
    }
    table_in(objects, language)
}

fn definition_language<'a>(
    definition: &Hash,
    objects: &'a BTreeMap<Hash, Object>,
) -> Result<&'a Hash, Error> {
    match objects.get(definition) {
        Some(Object::Definition(d)) => Ok(&d.language),
        _ => Err(Error::Invalid("a definition that is missing")),
    }
}

/// The axioms among the definitions that an export of `construction` checked against `goal`
/// involves, other than the built-ins': empty if the construction may be accepted. `objects` is as
/// `export` takes it. Fails if a cited goal is open.
pub fn axioms(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    language: &Hash,
) -> Result<BTreeSet<Hash>, Error> {
    axioms_with_open_goals(construction, goal, objects, filling, language)?.complete()
}

/// As `axioms`, with the cited goals that the filling leaves open. Their axioms are not among
/// them, since they aren't `lean4/axiom` definitions.
pub fn axioms_with_open_goals(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    language: &Hash,
) -> Result<Composed<BTreeSet<Hash>>, Error> {
    compose::axioms(
        compose::Root::Construction(construction, goal),
        objects,
        filling,
        &checked_table(objects, &goal.language, language)?,
    )
}
