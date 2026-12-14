//! The Lean 4 language definition (spec/languages/lean4.md): source and kernel forms, the rules
//! that bytes can show, identity, composition, and the translation of Lean's declarations into
//! kernel form. Acceptance needs Lean itself, and is not here.

pub mod builtins;
mod compose;
mod identity;
mod json;
pub mod kernel;
pub mod source;
pub mod translate;

use crate::cbor::Value;
use crate::error::Error;
use crate::hash::Hash;
pub use crate::names::{def_name, goal_name, Composed, Reference};
use crate::object::{Construction, Definition, Goal, Language, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use builtins::Builtin;
use kernel::{Item, Kernel, Ref};
pub use source::Source;

/// A release of Lean, and the commit it was built from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Release {
    pub name: &'static str,
    pub commit: &'static str,
}

/// A version of the language: the releases that implement its kernel, and its built-in table.
#[derive(Debug, Clone, Copy)]
pub struct Version {
    pub number: u64,
    pub releases: &'static [Release],
    pub builtins: &'static [Builtin],
}

pub const VERSIONS: [Version; 2] = [
    Version {
        number: 1,
        releases: &[Release {
            name: "4.35.0",
            commit: "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
        }],
        builtins: &builtins::VERSION_1,
    },
    Version {
        number: 2,
        releases: &[Release {
            name: "4.37.0-rc1",
            commit: "0b77e12952ad39077d80d8bd6b66d601f225c321",
        }],
        builtins: &builtins::VERSION_2,
    },
];

/// The version whose language has this content hash, if this implementation knows it.
pub fn version(language: &Hash) -> Option<&'static Version> {
    VERSIONS.iter().find(|v| v.language_hash() == *language)
}

impl Version {
    pub fn release(&self, name: &str) -> Option<&'static Release> {
        self.releases.iter().find(|r| r.name == name)
    }

    /// The language object of this version (spec/languages/lean4.md, Section 2).
    pub fn language(&self) -> Language {
        Language {
            name: String::from("lean4"),
            rules: alloc::format!(
                "lean4, version {}, as specified by spec/languages/lean4.md",
                self.number
            )
            .into_bytes(),
        }
    }

    /// The content hash of the language of this version.
    pub fn language_hash(&self) -> Hash {
        Object::Language(self.language()).content_hash()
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

fn known(language: &Hash) -> Result<&'static Version, Error> {
    version(language).ok_or(Error::Invalid("a language that isn't a version of lean4"))
}

fn expression(k: &Kernel) -> Result<(), Error> {
    if !matches!(k.item, Item::Expr) {
        return Err(Error::Invalid("a kernel form that isn't an expression"));
    }
    k.check()
}

/// The goal's `spec`, if the goal is well-formed.
pub fn check_goal(goal: &Goal) -> Result<Form, Error> {
    let v = known(&goal.language)?;
    let spec = read(&goal.spec)?;
    match &spec {
        Form::Source(s) => source::check(v, s)?,
        Form::Kernel(k) => expression(k)?,
    }
    Ok(spec)
}

/// The construction's `term`, if the construction is well-formed as a construction for `goal`.
pub fn check_construction(construction: &Construction, goal: &Goal) -> Result<Form, Error> {
    let v = known(&goal.language)?;
    let term = read(&construction.term)?;
    match (check_goal(goal)?, &term) {
        (Form::Source(_), Form::Source(t)) => source::check(v, t)?,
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
    known(&definition.language)?;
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
pub fn identity_key_of(language: &Hash, t: &Kernel) -> Option<Vec<u8>> {
    let v = version(language)?;
    expression(t).ok()?;
    identity::identity_key(language, v.builtins, &t.table, t.root()?)
}

/// The identity key of a kernel-form goal, or `None` if it isn't one.
pub fn identity_key(goal: &Goal) -> Option<Vec<u8>> {
    match check_goal(goal).ok()? {
        Form::Kernel(k) => identity_key_of(&goal.language, &k),
        Form::Source(_) => None,
    }
}

pub fn identity(goal: &Goal) -> Option<Hash> {
    identity_key(goal).map(|k| Hash::of(&k))
}

/// The export that kernel composition forms for `construction` checked against `goal`, with a
/// closed filling, to be checked by `release`: `objects` holds every object they reach, and
/// `filling` the content hash of the construction assigned to each cited goal, by the goal's
/// content hash. Fails if a cited goal is open.
pub fn export(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    release: &str,
) -> Result<String, Error> {
    export_with_open_goals(construction, goal, objects, filling, release)?.complete()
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
    release: &str,
) -> Result<Composed<String>, Error> {
    let v = known(&goal.language)?;
    let r = v
        .release(release)
        .ok_or(Error::Invalid("a release that the version doesn't list"))?;
    compose::export(
        compose::Root::Construction(construction, goal),
        objects,
        filling,
        r,
        v.builtins,
    )
}

/// The export of the kernel-form definition with content hash `definition`, for `release` to
/// check, from `objects`, which holds it and every object it reaches, and the cited goals it
/// leaves open: those that the constructions it cites by value cite, each declared as an axiom
/// of its type (Section 7.4).
pub fn export_definition(
    definition: &Hash,
    objects: &BTreeMap<Hash, Object>,
    release: &str,
) -> Result<Composed<String>, Error> {
    let v = known(definition_language(definition, objects)?)?;
    let r = v
        .release(release)
        .ok_or(Error::Invalid("a release that the version doesn't list"))?;
    compose::export(
        compose::Root::Definition(*definition),
        objects,
        &BTreeMap::new(),
        r,
        v.builtins,
    )
}

/// The axioms among the definitions that an export of `definition` involves, itself included,
/// other than the version's, and the cited goals it leaves open: no axioms if the definition may
/// be accepted.
pub fn definition_axioms(
    definition: &Hash,
    objects: &BTreeMap<Hash, Object>,
) -> Result<Composed<BTreeSet<Hash>>, Error> {
    let v = known(definition_language(definition, objects)?)?;
    compose::axioms(
        compose::Root::Definition(*definition),
        objects,
        &BTreeMap::new(),
        v.builtins,
    )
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
/// involves, other than the version's: empty if the construction may be accepted. `objects` is as
/// `export` takes it. Fails if a cited goal is open.
pub fn axioms(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<BTreeSet<Hash>, Error> {
    axioms_with_open_goals(construction, goal, objects, filling)?.complete()
}

/// As `axioms`, with the cited goals that the filling leaves open. Their axioms are not among
/// them, since they aren't `lean4/axiom` definitions.
pub fn axioms_with_open_goals(
    construction: &Construction,
    goal: &Goal,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<Composed<BTreeSet<Hash>>, Error> {
    compose::axioms(
        compose::Root::Construction(construction, goal),
        objects,
        filling,
        known(&goal.language)?.builtins,
    )
}
