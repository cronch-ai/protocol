//! The Lean 4 language definition (spec/languages/lean4.md): well-formedness, names, source and
//! kernel composition, identity, and translation of a lean4export export into kernel form.

use super::{cbor, composed, from_js, rejection, set, to_js, type_error, valid_object, Result};
use cronch_protocol::lean4::kernel::{Kernel, Ref};
use cronch_protocol::lean4::programs;
use cronch_protocol::lean4::translate::{self, Export};
use cronch_protocol::lean4::{self, Name, NamePart};
use cronch_protocol::{Construction, Goal, Hash, Object};
use js_sys::{Array, Uint8Array};
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
export interface Lean4Identity {
  identity: Hash;
  identityKey: Uint8Array;
}

export type Lean4Ref =
  | ["def", Hash]
  | ["member", Hash, number]
  | ["self", number]
  | ["goal", Hash]
  | ["value", Hash, Hash];

/**
 * The axioms that composition of a definition involves beyond the built-ins of `language`, and the cited
 * goals it leaves open, which are its assumptions.
 */
export interface Lean4Axioms {
  formed: Hash[];
  open: Hash[];
}

/**
 * The library of programs (spec/languages/lean4.md, Section 10.1) in the language `language`: the
 * reference of each of its names, as `vectors/lean4.json` gives them under `programs`, `library`.
 * `format` is the format version of the exports of the language's release: 3.1.0 if it isn't given.
 */
export interface Lean4Library {
  language: Hash;
  refs: Record<string, Lean4Ref>;
  format?: string;
}

/** A use of a program goal: an effect signature's content hash and the operations it may request. */
export type Lean4Use = [signature: Hash, operations: string[]];

/** A machine's action: a request of an operation of a signature, or a halt with a result. */
export type Lean4Action =
  | { request: [signature: Hash, operation: string, args: CborValue] }
  | { halt: CborValue };

export interface Lean4Translation {
  language: Hash;
  objects: CronchObject[];
  refs: Record<string, Lean4Ref>;
  untranslated: string[];
}
"#;

fn goal(value: &JsValue) -> Result<Goal> {
    match valid_object(value)? {
        Object::Goal(g) => Ok(g),
        _ => Err(type_error("not a goal")),
    }
}

fn construction(value: &JsValue) -> Result<Construction> {
    match valid_object(value)? {
        Object::Construction(c) => Ok(c),
        _ => Err(type_error("not a construction")),
    }
}

fn hash(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

fn objects(values: &[JsValue]) -> Result<BTreeMap<Hash, Object>> {
    values
        .iter()
        .map(|o| valid_object(o).map(|o| (o.content_hash(), o)))
        .collect()
}

fn filling(value: &JsValue) -> Result<BTreeMap<Hash, Hash>> {
    from_js::<BTreeMap<String, String>>(value)?
        .iter()
        .map(|(g, c)| Ok((hash(g)?, hash(c)?)))
        .collect()
}

fn dotted(n: &Name) -> String {
    n.iter()
        .map(|p| match p {
            NamePart::Str(s) => s.clone(),
            NamePart::Num(i) => i.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn name(text: &str) -> Name {
    text.split('.')
        .map(|p| match p.parse::<u64>() {
            Ok(i) => NamePart::Num(i),
            Err(_) => NamePart::Str(p.into()),
        })
        .collect()
}

fn ref_js(r: &Ref) -> JsValue {
    let h = |h: &Hash| JsValue::from(h.to_string());
    let items: Vec<JsValue> = match r {
        Ref::Def(x) => vec!["def".into(), h(x)],
        Ref::Member(x, i) => vec!["member".into(), h(x), (*i as f64).into()],
        Ref::Own(i) => vec!["self".into(), (*i as f64).into()],
        Ref::Goal(x) => vec!["goal".into(), h(x)],
        Ref::Value(c, g) => vec!["value".into(), h(c), h(g)],
    };
    items.into_iter().collect::<Array>().into()
}

fn ref_from_js(value: &JsValue) -> Result<Ref> {
    let items: Vec<serde_json::Value> = from_js(value)?;
    let h = |v: Option<&serde_json::Value>| -> Result<Hash> {
        hash(
            v.and_then(|v| v.as_str())
                .ok_or_else(|| type_error("a reference without its hash"))?,
        )
    };
    Ok(match items.first().and_then(|k| k.as_str()) {
        Some("def") => Ref::Def(h(items.get(1))?),
        Some("member") => Ref::Member(
            h(items.get(1))?,
            items
                .get(2)
                .and_then(|i| i.as_u64())
                .ok_or_else(|| type_error("a member without its position"))?,
        ),
        Some("goal") => Ref::Goal(h(items.get(1))?),
        Some("value") => Ref::Value(h(items.get(1))?, h(items.get(2))?),
        _ => return Err(type_error("a reference that isn't one of lean4's")),
    })
}

/// Throws a `CronchError` unless `goal` is well-formed in `lean4`.
#[wasm_bindgen(js_name = lean4CheckGoal)]
pub fn check_goal(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    lean4::check_goal(&self::goal(&goal)?)
        .map(|_| ())
        .map_err(rejection)
}

/// Throws a `CronchError` unless `construction` is well-formed as a construction for `goal`.
#[wasm_bindgen(js_name = lean4CheckConstruction)]
pub fn check_construction(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    lean4::check_construction(&self::construction(&construction)?, &self::goal(&goal)?)
        .map(|_| ())
        .map_err(rejection)
}

/// Throws a `CronchError` unless `definition` is well-formed in `lean4`.
#[wasm_bindgen(js_name = lean4CheckDefinition)]
pub fn check_definition(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] definition: JsValue,
) -> Result<()> {
    match valid_object(&definition)? {
        Object::Definition(d) => lean4::check_definition(&d).map(|_| ()).map_err(rejection),
        _ => Err(type_error("not a definition")),
    }
}

/// The family of the format version `format` of an export: 3.1.0 if it isn't given.
fn family_of(format: Option<&str>) -> Result<lean4::Family> {
    lean4::Family::of_format(format.unwrap_or("3.1.0"))
        .ok_or_else(|| type_error("a format version of lean4export that has a family"))
}

/// The base language of the family of the export format version `format` (3.1.0 if it isn't
/// given), whose built-in table is empty: the language the built-ins are declared in.
#[wasm_bindgen(js_name = lean4BaseLanguage, unchecked_return_type = "CronchObject")]
pub fn base_language(format: Option<String>) -> Result<JsValue> {
    let family = family_of(format.as_deref())?;
    Ok(to_js(&Object::Language(lean4::base(family))))
}

/// The names of the built-ins (spec/languages/lean4.md, Appendix A), in the order of every
/// built-in table of the releases with the export format version `format` (3.1.0 if it isn't
/// given): what a node exports from a release with `lean4export` to compute that release's
/// language, by translating the export alone.
#[wasm_bindgen(js_name = lean4BuiltinNames)]
pub fn builtin_names(format: Option<String>) -> Vec<String> {
    lean4::builtins::names(format.as_deref().unwrap_or("3.1.0"))
        .into_iter()
        .map(|(name, _)| name.into())
        .collect()
}

/// The family of the declarations in an export of format version `format`: 3.1.0 if it isn't
/// given, and 3.2.0 or a later 3.x for the family whose definitions carry the facts that Lean
/// states.
#[wasm_bindgen(js_name = lean4Family, unchecked_return_type = "CronchObject")]
pub fn family(format: Option<String>) -> Result<JsValue> {
    let family = family_of(format.as_deref())?;
    Ok(to_js(&Object::LanguageFamily(family.object())))
}

fn release(name: &str, commit: &str, format: Option<String>) -> lean4::Release {
    lean4::Release {
        name: name.into(),
        commit: commit.into(),
        format: format.unwrap_or_else(|| "3.1.0".into()),
    }
}

/// The module that source composition forms for `construction` checked against `goal`, from
/// `objects` (the goals and constructions that they link to, and the constructions of the
/// filling) and `filling` (the content hash of the construction assigned to each cited goal, by
/// the goal's content hash). Throws a `CronchError` if composition fails or a cited goal is open.
#[wasm_bindgen(js_name = lean4Module)]
pub fn module(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<String> {
    lean4::source::module(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
    )
    .map_err(rejection)
}

/// The export that kernel composition forms for `construction` checked against `goal`, for
/// `release` (built from `commit`, whose language has content hash `language`) to check, from
/// `objects` (every object they reach, and that language) and `filling`. The goal is in that
/// language or in the base language. `format` is the format version of the exports that the
/// release reads: 3.1.0 if it isn't given. Throws a `CronchError` if composition fails or a cited
/// goal is open.
#[wasm_bindgen(js_name = lean4Export)]
#[allow(clippy::too_many_arguments)]
pub fn export(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
    release: &str,
    commit: &str,
    #[wasm_bindgen(unchecked_param_type = "Hash")] language: &str,
    format: Option<String>,
) -> Result<String> {
    lean4::export(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
        &self::release(release, commit, format),
        &hash(language)?,
    )
    .map_err(rejection)
}

/// The axioms that composing `construction` involves beyond the built-ins of `language`: a construction
/// is accepted only if there are none.
#[wasm_bindgen(js_name = lean4Axioms, unchecked_return_type = "Hash[]")]
pub fn axioms(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Hash")] language: &str,
) -> Result<JsValue> {
    let found = lean4::axioms(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
        &hash(language)?,
    )
    .map_err(rejection)?;
    Ok(found
        .iter()
        .map(|h| JsValue::from(h.to_string()))
        .collect::<Array>()
        .into())
}

/// The module that source composition forms for `construction` checked against `goal`, and the
/// cited goals it leaves open: as `lean4Module`, but a cited goal that `filling` assigns no
/// construction is open, and declared as an axiom. With an empty filling, this is the module of
/// acceptance. Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = lean4ModuleWithOpenGoals, unchecked_return_type = "Composed")]
pub fn module_with_open_goals(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<JsValue> {
    lean4::source::module_with_open_goals(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
    )
    .map(composed)
    .map_err(rejection)
}

/// The export that kernel composition forms for `construction` checked against `goal`, and the
/// cited goals it leaves open: as `lean4Export`, but a cited goal that `filling` assigns no
/// construction is open, and declared as an axiom. Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = lean4ExportWithOpenGoals, unchecked_return_type = "Composed")]
#[allow(clippy::too_many_arguments)]
pub fn export_with_open_goals(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
    release: &str,
    commit: &str,
    #[wasm_bindgen(unchecked_param_type = "Hash")] language: &str,
    format: Option<String>,
) -> Result<JsValue> {
    lean4::export_with_open_goals(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
        &self::release(release, commit, format),
        &hash(language)?,
    )
    .map(composed)
    .map_err(rejection)
}

/// As `lean4Axioms`, but a cited goal that `filling` assigns no construction is open. The open
/// goals' axioms are not among them; `lean4ExportWithOpenGoals` gives the open goals.
#[wasm_bindgen(js_name = lean4AxiomsWithOpenGoals, unchecked_return_type = "Hash[]")]
pub fn axioms_with_open_goals(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Hash")] language: &str,
) -> Result<JsValue> {
    let found = lean4::axioms_with_open_goals(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
        &hash(language)?,
    )
    .map_err(rejection)?
    .formed;
    Ok(found
        .iter()
        .map(|h| JsValue::from(h.to_string()))
        .collect::<Array>()
        .into())
}

/// The export that kernel composition forms for the kernel-form definition with content hash
/// `definition`, for `release` to check, from `objects` (every object it reaches), and the cited
/// goals it leaves open: those that the proofs it cites by value cite, which are its assumptions.
/// No declaration is placed last. Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = lean4ExportDefinition, unchecked_return_type = "Composed")]
pub fn export_definition(
    #[wasm_bindgen(unchecked_param_type = "Hash")] definition: &str,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    release: &str,
    commit: &str,
    #[wasm_bindgen(unchecked_param_type = "Hash")] language: &str,
    format: Option<String>,
) -> Result<JsValue> {
    lean4::export_definition(
        &hash(definition)?,
        &self::objects(&objects)?,
        &self::release(release, commit, format),
        &hash(language)?,
    )
    .map(composed)
    .map_err(rejection)
}

/// The axioms that composing the definition with content hash `definition` involves beyond the
/// built-ins of `language`, the definition itself included, and the cited goals it leaves open, as
/// `lean4ExportDefinition` gives them: a definition is accepted only if there are no axioms.
#[wasm_bindgen(js_name = lean4DefinitionAxioms, unchecked_return_type = "Lean4Axioms")]
pub fn definition_axioms(
    #[wasm_bindgen(unchecked_param_type = "Hash")] definition: &str,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Hash")] language: &str,
) -> Result<JsValue> {
    let found = lean4::definition_axioms(
        &hash(definition)?,
        &self::objects(&objects)?,
        &hash(language)?,
    )
    .map_err(rejection)?;
    let hashes = |hs: &std::collections::BTreeSet<Hash>| -> JsValue {
        hs.iter()
            .map(|h| JsValue::from(h.to_string()))
            .collect::<Array>()
            .into()
    };
    let out: JsValue = js_sys::Object::new().into();
    set(&out, "formed", &hashes(&found.formed));
    set(&out, "open", &hashes(&found.open));
    Ok(out)
}

fn identity_js(key: Vec<u8>) -> JsValue {
    let out = js_sys::Object::new();
    set(&out, "identity", &Hash::of(&key).to_string().into());
    set(&out, "identityKey", &Uint8Array::from(&key[..]).into());
    out.into()
}

/// The identity hash and identity key of a kernel-form goal in `language`, the language object
/// it links. Throws a `TypeError` if `goal` is not a well-formed kernel-form goal in it.
#[wasm_bindgen(js_name = lean4Identity, unchecked_return_type = "Lean4Identity")]
pub fn identity(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] language: JsValue,
) -> Result<JsValue> {
    let language = match valid_object(&language)? {
        Object::Language(l) => l,
        _ => return Err(type_error("not a language")),
    };
    let key = lean4::identity_key(&self::goal(&goal)?, &language)
        .ok_or_else(|| type_error("not a well-formed kernel-form goal"))?;
    Ok(identity_js(key))
}

/// Translates `exportNdjson`, an export of lean4export
/// (<https://github.com/leanprover/lean4export>), into kernel-form objects, in the language that
/// the built-ins' references make: those of `fixed`, or, if it lacks them, those of the export,
/// which then declares every built-in. The constants of `fixed`, by name, are already objects
/// with these references, and are not translated again. The result's `language` is the content
/// hash of the language.
#[wasm_bindgen(js_name = lean4Translate, unchecked_return_type = "Lean4Translation")]
pub fn translate_export(
    export_ndjson: &str,
    #[wasm_bindgen(unchecked_param_type = "Record<string, Lean4Ref>")] fixed: JsValue,
) -> Result<JsValue> {
    let x = Export::parse(export_ndjson).map_err(rejection)?;
    let fixed = fixed_refs(&fixed)?;
    let (l, t) = translate::translate_language(&x, &fixed).map_err(rejection)?;
    let out = js_sys::Object::new();
    set(
        &out,
        "language",
        &Object::Language(l).content_hash().to_string().into(),
    );
    let objects: Array = t.objects.values().map(to_js).collect();
    set(&out, "objects", &objects.into());
    let refs = js_sys::Object::new();
    for (n, r) in &t.refs {
        set(&refs, &dotted(n), &ref_js(r));
    }
    set(&out, "refs", &refs.into());
    let untranslated: Array = t
        .untranslated
        .iter()
        .map(|n| JsValue::from(dotted(n)))
        .collect();
    set(&out, "untranslated", &untranslated.into());
    Ok(out.into())
}

fn fixed_refs(value: &JsValue) -> Result<BTreeMap<Name, Ref>> {
    if value.is_undefined() || value.is_null() {
        return Ok(BTreeMap::new());
    }
    let entries = js_sys::Object::entries(value.unchecked_ref());
    entries
        .iter()
        .map(|e| {
            let pair: Array = e.unchecked_into();
            let n = pair
                .get(0)
                .as_string()
                .ok_or_else(|| type_error("a name"))?;
            Ok((name(&n), ref_from_js(&pair.get(1))?))
        })
        .collect()
}

/// The identity hash and identity key of a source-form goal whose elaborated type is the type of
/// `declName` in `exportNdjson`, in the language its translation makes (`lean4Translate`).
/// `fixed` gives the references of the constructions it cites by value (`["value", c, g]`), as
/// `lean4Translate` takes it.
#[wasm_bindgen(js_name = lean4IdentityOfType, unchecked_return_type = "Lean4Identity")]
pub fn identity_of_type(
    export_ndjson: &str,
    decl_name: &str,
    #[wasm_bindgen(unchecked_param_type = "Record<string, Lean4Ref>")] fixed: JsValue,
) -> Result<JsValue> {
    let x = Export::parse(export_ndjson).map_err(rejection)?;
    let fixed = fixed_refs(&fixed)?;
    let (l, t) = translate::translate_language(&x, &fixed).map_err(rejection)?;
    let table = lean4::table_of(&l).map_err(rejection)?;
    let ty = translate::declared_type(&x, &t, &table, &name(decl_name)).map_err(rejection)?;
    let key =
        lean4::identity_key_of(&l, &ty).ok_or_else(|| type_error("a type with no identity key"))?;
    Ok(identity_js(key))
}

fn library(value: &JsValue) -> Result<programs::Library> {
    let language = js_sys::Reflect::get(value, &"language".into())
        .ok()
        .and_then(|l| l.as_string())
        .ok_or_else(|| type_error("a library without its language"))?;
    let refs = fixed_refs(&js_sys::Reflect::get(value, &"refs".into()).unwrap_or_default())?;
    let format = js_sys::Reflect::get(value, &"format".into())
        .ok()
        .and_then(|f| f.as_string());
    let family = family_of(format.as_deref())?;
    programs::Library::new(family, hash(&language)?, |n| refs.get(&name(n)).copied())
        .map_err(rejection)
}

/// A `lean4/expr` in the form that a goal's `spec` and a construction's `term` have.
fn expr(value: &JsValue) -> Result<Kernel> {
    let wrapped = js_sys::Object::new();
    set(&wrapped, "type", &"construction".into());
    set(&wrapped, "term", value);
    Kernel::from_value(&construction(&wrapped.into())?.term).map_err(rejection)
}

fn action(value: &JsValue) -> Result<programs::Action> {
    let get = |k: &str| js_sys::Reflect::get(value, &k.into()).unwrap_or_default();
    let halt = get("halt");
    if !halt.is_undefined() {
        return Ok(programs::Action::Halt(cbor::from_js(&halt, 0)?));
    }
    let request: Array = get("request")
        .dyn_into()
        .map_err(|_| type_error("an action that is neither a request nor a halt"))?;
    let text = |i: u32| {
        request
            .get(i)
            .as_string()
            .ok_or_else(|| type_error("a request without its signature and operation"))
    };
    Ok(programs::Action::Request {
        signature: text(0)?,
        operation: text(1)?,
        args: cbor::from_js(&request.get(2), 0)?,
    })
}

/// The program goal of `uses` and the property `property` (spec/languages/lean4.md, Section
/// 10.2), a `lean4/expr` without universe parameters whose type is `Data → List Event → Prop`, in
/// the form that a goal's `spec` has.
#[wasm_bindgen(js_name = lean4ProgramGoal, unchecked_return_type = "CronchObject")]
pub fn program_goal(
    #[wasm_bindgen(unchecked_param_type = "Lean4Use[]")] uses: JsValue,
    #[wasm_bindgen(unchecked_param_type = "unknown")] property: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Lean4Library")] library: JsValue,
) -> Result<JsValue> {
    let uses: programs::Uses = from_js(&uses)?;
    let g =
        programs::goal(&uses, &expr(&property)?, &self::library(&library)?).map_err(rejection)?;
    Ok(to_js(&Object::Goal(g)))
}

/// The uses of `goal` (spec/languages/lean4.md, Section 10.2): what a runner reads from a program
/// goal. Throws a `CronchError` if `goal` is no program goal, which a runner refuses.
#[wasm_bindgen(js_name = lean4ProgramUses, unchecked_return_type = "Lean4Use[]")]
pub fn program_uses(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Lean4Library")] library: JsValue,
) -> Result<JsValue> {
    let uses = programs::uses(&self::goal(&goal)?, &self::library(&library)?).map_err(rejection)?;
    Ok(to_js(&uses))
}

/// The construction `@Eq.refl.{1} Action ⌜action⌝` (spec/languages/lean4.md, Section 10.4), which
/// a lean4 checker accepts against `lean4StepGoal(machine, input, responses, action, library)`
/// exactly when `action` is the machine's next action.
#[wasm_bindgen(js_name = lean4StepConstruction, unchecked_return_type = "CronchObject")]
pub fn step_construction(
    #[wasm_bindgen(unchecked_param_type = "Lean4Action")] action: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Lean4Library")] library: JsValue,
) -> Result<JsValue> {
    let c = programs::step_construction(&self::action(&action)?, &self::library(&library)?)
        .map_err(rejection)?;
    Ok(to_js(&Object::Construction(c)))
}

/// The machine of the program `program` (spec/languages/lean4.md, Section 10.4): `m`, if its term
/// is `@Subtype.mk.{u} T P m h`, as a `lean4/expr` in the form that a construction's `term` has.
/// Throws a `CronchError` for any other construction, which a runner refuses.
#[wasm_bindgen(js_name = lean4ProgramMachine, unchecked_return_type = "unknown")]
pub fn program_machine(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] program: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Lean4Library")] library: JsValue,
) -> Result<JsValue> {
    let m = programs::machine(&construction(&program)?, &self::library(&library)?)
        .map_err(rejection)?;
    let c = to_js(&Object::Construction(Construction { term: m.to_value() }));
    Ok(js_sys::Reflect::get(&c, &"term".into()).unwrap_or_default())
}

/// The step goal (spec/languages/lean4.md, Section 10.4) that the machine `machine`, a
/// `lean4/expr` in the form that a construction's `term` has, started with `input` and resumed
/// with each of `responses` in turn, takes the action `action` next. A lean4 checker accepts it,
/// with `@Eq.refl.{1} Action ⌜action⌝`, exactly when `action` is the machine's next action.
#[wasm_bindgen(js_name = lean4StepGoal, unchecked_return_type = "CronchObject")]
pub fn step_goal(
    #[wasm_bindgen(unchecked_param_type = "unknown")] machine: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CborValue")] input: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CborValue[]")] responses: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Lean4Action")] action: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Lean4Library")] library: JsValue,
) -> Result<JsValue> {
    let responses = responses
        .iter()
        .map(|r| cbor::from_js(r, 0))
        .collect::<Result<Vec<_>>>()?;
    let g = programs::step_goal(
        &expr(&machine)?,
        &cbor::from_js(&input, 0)?,
        &responses,
        &self::action(&action)?,
        &self::library(&library)?,
    )
    .map_err(rejection)?;
    Ok(to_js(&Object::Goal(g)))
}

/// The obligation (spec/languages/lean4.md, Section 10.5) of the machine `machine`, a `lean4/expr`
/// in the form that a construction's `term` has, against the program goal `goal`:
/// `∀ input t, Machine.Trace machine input t → And (Allowed U t) (P input t)`. Throws a
/// `CronchError` if `goal` is no program goal.
#[wasm_bindgen(js_name = lean4ProgramObligation, unchecked_return_type = "CronchObject")]
pub fn program_obligation(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "unknown")] machine: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Lean4Library")] library: JsValue,
) -> Result<JsValue> {
    let o = programs::obligation(
        &self::goal(&goal)?,
        &expr(&machine)?,
        &self::library(&library)?,
    )
    .map_err(rejection)?;
    Ok(to_js(&Object::Goal(o)))
}

/// The sketch (spec/languages/lean4.md, Section 10.5) of the machine `machine` against the program
/// goal `goal`: the program `⟨machine, h⟩` whose one hole `h` cites
/// `lean4ProgramObligation(goal, machine, library)`. Throws a `CronchError` if `goal` is no
/// program goal.
#[wasm_bindgen(js_name = lean4ProgramSketch, unchecked_return_type = "CronchObject")]
pub fn program_sketch(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "unknown")] machine: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Lean4Library")] library: JsValue,
) -> Result<JsValue> {
    let c = programs::sketch(
        &self::goal(&goal)?,
        &expr(&machine)?,
        &self::library(&library)?,
    )
    .map_err(rejection)?;
    Ok(to_js(&Object::Construction(c)))
}
