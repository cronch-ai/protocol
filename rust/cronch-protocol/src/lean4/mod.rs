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

use crate::error::Error;
use crate::form::{self, Form as AnyForm};
use crate::hash::Hash;
pub use crate::names::{citation_name, hole_name};
use crate::object::{Construction, Definition, Goal, Object};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use builtins::Builtin;
pub use compose::OpenHoles;
use kernel::{Item, Kernel, Ref};
pub use source::Source;

pub const PREFIX: &str = "lean4@";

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

pub const VERSIONS: [Version; 1] = [Version {
    number: 1,
    releases: &[Release {
        name: "4.35.0",
        commit: "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
    }],
    builtins: &builtins::VERSION_1,
}];

/// The version that a `spec_lang` names, if this implementation knows it.
pub fn version(spec_lang: &str) -> Option<&'static Version> {
    let number = spec_lang.strip_prefix(PREFIX)?;
    if !kernel::is_decimal(number) || number == "0" {
        return None;
    }
    VERSIONS
        .iter()
        .find(|v| number.parse::<u64>().ok() == Some(v.number))
}

impl Version {
    pub fn release(&self, name: &str) -> Option<&'static Release> {
        self.releases.iter().find(|r| r.name == name)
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

pub fn read(bytes: &[u8]) -> Result<Form, Error> {
    match form::form(bytes)? {
        AnyForm::Text => Err(Error::Invalid("a lean4 item that isn't a typed form")),
        AnyForm::Typed { name, value } if name == "lean4/source" => {
            Source::from_value(&value).map(Form::Source)
        }
        AnyForm::Typed { value, .. } => Kernel::from_value(&value).map(Form::Kernel),
    }
}

pub(crate) fn kernel_form(bytes: &[u8]) -> Result<Kernel, Error> {
    match read(bytes)? {
        Form::Kernel(k) => Ok(k),
        Form::Source(_) => Err(Error::Invalid(
            "a source-form item where kernel form belongs",
        )),
    }
}

fn known(spec_lang: &str) -> Result<&'static Version, Error> {
    version(spec_lang).ok_or(Error::Invalid("a spec_lang that isn't a version of lean4"))
}

fn expression(k: &Kernel) -> Result<(), Error> {
    if !matches!(k.item, Item::Expr) {
        return Err(Error::Invalid("a kernel form that isn't an expression"));
    }
    k.check()
}

pub fn check_goal(goal: &Goal) -> Result<(), Error> {
    let v = known(&goal.spec_lang)?;
    match read(&goal.spec)? {
        Form::Source(s) => source::check_goal(v, &s, goal),
        Form::Kernel(k) => {
            expression(&k)?;
            if k.refs().iter().any(|r| matches!(r, Ref::Hole(_))) {
                return Err(Error::Invalid("a spec that refers to a hole"));
            }
            if k.hashes() != goal.context {
                return Err(Error::Invalid(
                    "a spec whose references aren't its goal's context",
                ));
            }
            Ok(())
        }
    }
}

/// Whether `construction` is well-formed as a construction for `goal`.
pub fn check_construction(construction: &Construction, goal: &Goal) -> Result<(), Error> {
    check_goal(goal)?;
    if construction.goal != goal.content_hash() {
        return Err(Error::Invalid("a construction for another goal"));
    }
    let v = known(&goal.spec_lang)?;
    for (_, hole) in construction.holes.iter() {
        if hole.spec_lang != goal.spec_lang {
            return Err(Error::Invalid("a hole in another language"));
        }
        check_goal(hole)?;
    }
    let holes: BTreeSet<Hash> = construction.holes.iter().map(|(h, _)| *h).collect();
    match (read(&goal.spec)?, read(&construction.term)?) {
        (Form::Source(g), Form::Source(t)) => source::check_construction(v, &g, &t, construction),
        (_, Form::Source(_)) => Err(Error::Invalid("a source-form term for a kernel-form goal")),
        (g, Form::Kernel(t)) => {
            expression(&t)?;
            if let Form::Kernel(g) = g {
                if g.table.uparams != t.table.uparams {
                    return Err(Error::Invalid("a term with other universe parameters"));
                }
            }
            let refs = t.refs();
            let hole_refs: BTreeSet<Hash> = refs
                .iter()
                .filter_map(|r| match r {
                    Ref::Hole(h) => Some(*h),
                    _ => None,
                })
                .collect();
            let deps: BTreeSet<Hash> = refs
                .iter()
                .filter(|r| !matches!(r, Ref::Hole(_)))
                .filter_map(Ref::hash)
                .collect();
            if hole_refs != holes {
                return Err(Error::Invalid(
                    "a term whose holes aren't its construction's",
                ));
            }
            if deps != construction.deps {
                return Err(Error::Invalid(
                    "a term whose references aren't its construction's deps",
                ));
            }
            for h in &holes {
                if construction.holes.iter().any(|(g, hole)| {
                    g == h && read(&hole.spec).is_ok_and(|f| matches!(f, Form::Source(_)))
                }) {
                    return Err(Error::Invalid("a source-form hole in a kernel-form term"));
                }
            }
            Ok(())
        }
    }
}

pub fn check_definition(definition: &Definition) -> Result<(), Error> {
    known(&definition.spec_lang)?;
    let k = kernel_form(&definition.body)?;
    if matches!(k.item, Item::Expr) {
        return Err(Error::Invalid("a definition that is an expression"));
    }
    k.check()?;
    if k.refs().iter().any(|r| matches!(r, Ref::Hole(_))) {
        return Err(Error::Invalid("a definition that refers to a hole"));
    }
    if k.hashes() != definition.context {
        return Err(Error::Invalid(
            "a body whose references aren't its definition's context",
        ));
    }
    Ok(())
}

/// The identity key of a goal in `spec_lang` that states the type `t`, a `lean4/expr`: a
/// kernel-form goal's `spec`, or a source-form goal's elaborated type.
pub fn identity_key_of(spec_lang: &str, t: &Kernel) -> Option<Vec<u8>> {
    let v = version(spec_lang)?;
    expression(t).ok()?;
    identity::identity_key(spec_lang, v.builtins, &t.table, t.root()?)
}

/// The identity key of a kernel-form goal, or `None` if it isn't one.
pub fn identity_key(goal: &Goal) -> Option<Vec<u8>> {
    check_goal(goal).ok()?;
    match read(&goal.spec).ok()? {
        Form::Kernel(k) => identity_key_of(&goal.spec_lang, &k),
        Form::Source(_) => None,
    }
}

pub fn identity(goal: &Goal) -> Option<Hash> {
    identity_key(goal).map(|k| Hash::of(&k))
}

/// The export that kernel composition forms for `construction`, to be checked by `release`:
/// `objects` holds every object it reaches, and `filling` the content hash of the construction
/// that fills each hole, by its goal's content hash.
pub fn export(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    release: &str,
) -> Result<String, Error> {
    export_with_holes(construction, objects, filling, OpenHoles::Refused, release)
}

/// The export that kernel composition with open holes forms for `construction`: as `export`, but
/// a hole that `filling` doesn't fill is open, and its goal is an axiom named for it. The goal of
/// each open hole is taken from the construction that has the hole.
pub fn export_with_open_holes(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    release: &str,
) -> Result<String, Error> {
    export_with_holes(construction, objects, filling, OpenHoles::Assumed, release)
}

fn export_with_holes(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    holes: OpenHoles,
    release: &str,
) -> Result<String, Error> {
    let spec_lang = match objects.get(&construction.goal) {
        Some(Object::Goal(g)) => &g.spec_lang,
        _ => return Err(Error::Invalid("a construction whose goal is missing")),
    };
    let v = known(spec_lang)?;
    let r = v
        .release(release)
        .ok_or(Error::Invalid("a release that the version doesn't list"))?;
    compose::export(
        compose::Root::Construction(construction),
        objects,
        filling,
        holes,
        r,
        v.builtins,
    )
}

/// The export of the kernel-form definition with content hash `definition`, for `release` to
/// check, from `objects`, which holds it and every object it reaches.
pub fn export_definition(
    definition: &Hash,
    objects: &BTreeMap<Hash, Object>,
    release: &str,
) -> Result<String, Error> {
    let v = known(definition_lang(definition, objects)?)?;
    let r = v
        .release(release)
        .ok_or(Error::Invalid("a release that the version doesn't list"))?;
    compose::export(
        compose::Root::Definition(*definition),
        objects,
        &BTreeMap::new(),
        OpenHoles::Refused,
        r,
        v.builtins,
    )
}

/// The axioms among the definitions that an export of `definition` involves, itself included,
/// other than the version's: empty if the definition may be accepted.
pub fn definition_axioms(
    definition: &Hash,
    objects: &BTreeMap<Hash, Object>,
) -> Result<BTreeSet<Hash>, Error> {
    let v = known(definition_lang(definition, objects)?)?;
    compose::axioms(
        compose::Root::Definition(*definition),
        objects,
        &BTreeMap::new(),
        OpenHoles::Refused,
        v.builtins,
    )
}

fn definition_lang<'a>(
    definition: &Hash,
    objects: &'a BTreeMap<Hash, Object>,
) -> Result<&'a str, Error> {
    match objects.get(definition) {
        Some(Object::Definition(d)) => Ok(&d.spec_lang),
        _ => Err(Error::Invalid("a definition that is missing")),
    }
}

/// The axioms among the definitions that an export of `construction` involves, other than the
/// version's: empty if the construction may be accepted. `objects` is as `export` takes it.
pub fn axioms(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<BTreeSet<Hash>, Error> {
    axioms_with_holes(construction, objects, filling, OpenHoles::Refused)
}

/// As `axioms`, for kernel composition with open holes. The axioms of the open holes are not
/// among them, since they aren't `lean4/axiom` definitions.
pub fn axioms_with_open_holes(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
) -> Result<BTreeSet<Hash>, Error> {
    axioms_with_holes(construction, objects, filling, OpenHoles::Assumed)
}

fn axioms_with_holes(
    construction: &Construction,
    objects: &BTreeMap<Hash, Object>,
    filling: &BTreeMap<Hash, Hash>,
    holes: OpenHoles,
) -> Result<BTreeSet<Hash>, Error> {
    let spec_lang = match objects.get(&construction.goal) {
        Some(Object::Goal(g)) => &g.spec_lang,
        _ => return Err(Error::Invalid("a construction whose goal is missing")),
    };
    compose::axioms(
        compose::Root::Construction(construction),
        objects,
        filling,
        holes,
        known(spec_lang)?.builtins,
    )
}
