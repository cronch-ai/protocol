//! The Lean 4 language definition (spec/languages/lean4.md): well-formedness, names, source and
//! kernel composition, identity, and translation of a lean4export export into kernel form.

use super::{composed, from_js, rejection, set, to_js, type_error, valid_object, Result};
use cronch_protocol::lean4::kernel::Ref;
use cronch_protocol::lean4::translate::{self, Export};
use cronch_protocol::lean4::{self, Name, NamePart};
use cronch_protocol::{Construction, Goal, Hash, Object};
use js_sys::{Array, Uint8Array};
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;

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
 * The axioms that composition of a definition involves beyond the version's own, and the cited
 * goals it leaves open, which are its assumptions.
 */
export interface Lean4Axioms {
  formed: Hash[];
  open: Hash[];
}

export interface Lean4Translation {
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

/// The content hash of version `number` of `lean4`. Throws a `TypeError` for a version this
/// implementation doesn't know.
#[wasm_bindgen(js_name = lean4LanguageHash, unchecked_return_type = "Hash")]
pub fn language_hash(number: u32) -> Result<String> {
    lean4::VERSIONS
        .iter()
        .find(|v| v.number == u64::from(number))
        .map(|v| v.language_hash().to_string())
        .ok_or_else(|| type_error("not a version of lean4"))
}

/// The name by which a source-form text refers to the construction with this content hash, by
/// its value.
#[wasm_bindgen(js_name = lean4DefName)]
pub fn def_name(
    #[wasm_bindgen(unchecked_param_type = "Hash")] construction: &str,
) -> Result<String> {
    Ok(lean4::def_name(&hash(construction)?))
}

/// The name by which a source-form term cites the goal with this content hash.
#[wasm_bindgen(js_name = lean4GoalName)]
pub fn goal_name(#[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str) -> Result<String> {
    Ok(lean4::goal_name(&hash(goal)?))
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
/// `release` to check, from `objects` (every object they reach) and `filling`. Throws a
/// `CronchError` if composition fails or a cited goal is open.
#[wasm_bindgen(js_name = lean4Export)]
pub fn export(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
    release: &str,
) -> Result<String> {
    lean4::export(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
        release,
    )
    .map_err(rejection)
}

/// The axioms that composing `construction` involves beyond the version's own: a construction
/// is accepted only if there are none.
#[wasm_bindgen(js_name = lean4Axioms, unchecked_return_type = "Hash[]")]
pub fn axioms(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<JsValue> {
    let found = lean4::axioms(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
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
pub fn export_with_open_goals(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
    release: &str,
) -> Result<JsValue> {
    lean4::export_with_open_goals(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
        release,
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
) -> Result<JsValue> {
    let found = lean4::axioms_with_open_goals(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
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
) -> Result<JsValue> {
    lean4::export_definition(&hash(definition)?, &self::objects(&objects)?, release)
        .map(composed)
        .map_err(rejection)
}

/// The axioms that composing the definition with content hash `definition` involves beyond the
/// version's own, the definition itself included, and the cited goals it leaves open, as
/// `lean4ExportDefinition` gives them: a definition is accepted only if there are no axioms.
#[wasm_bindgen(js_name = lean4DefinitionAxioms, unchecked_return_type = "Lean4Axioms")]
pub fn definition_axioms(
    #[wasm_bindgen(unchecked_param_type = "Hash")] definition: &str,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
) -> Result<JsValue> {
    let found = lean4::definition_axioms(&hash(definition)?, &self::objects(&objects)?)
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

/// The identity hash and identity key of a kernel-form goal. Throws a `TypeError` if `goal` is
/// not a well-formed kernel-form goal.
#[wasm_bindgen(js_name = lean4Identity, unchecked_return_type = "Lean4Identity")]
pub fn identity(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<JsValue> {
    let key = lean4::identity_key(&self::goal(&goal)?)
        .ok_or_else(|| type_error("not a well-formed kernel-form goal"))?;
    Ok(identity_js(key))
}

/// Translates `exportNdjson`, an export of lean4export
/// (<https://github.com/leanprover/lean4export>), into kernel-form objects in the version of
/// `lean4` whose content hash is `language`. The constants of `fixed`, by name, are already
/// objects with these references, and are not translated again.
#[wasm_bindgen(js_name = lean4Translate, unchecked_return_type = "Lean4Translation")]
pub fn translate_export(
    #[wasm_bindgen(unchecked_param_type = "Hash")] language: &str,
    export_ndjson: &str,
    #[wasm_bindgen(unchecked_param_type = "Record<string, Lean4Ref>")] fixed: JsValue,
) -> Result<JsValue> {
    let language = hash(language)?;
    let v = lean4::version(&language).ok_or_else(|| type_error("not a version of lean4"))?;
    let x = Export::parse(export_ndjson).map_err(rejection)?;
    let fixed = fixed_refs(&fixed)?;
    let t = translate::translate_with(&x, &language, v.builtins, &fixed).map_err(rejection)?;
    let out = js_sys::Object::new();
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

/// The identity hash and identity key of a source-form goal in the version of `lean4` whose
/// content hash is `language`, whose elaborated type is the type of `declName` in
/// `exportNdjson`. `fixed` gives the references of the constructions it cites by value
/// (`["value", c, g]`), as `lean4Translate` takes it.
#[wasm_bindgen(js_name = lean4IdentityOfType, unchecked_return_type = "Lean4Identity")]
pub fn identity_of_type(
    #[wasm_bindgen(unchecked_param_type = "Hash")] language: &str,
    export_ndjson: &str,
    decl_name: &str,
    #[wasm_bindgen(unchecked_param_type = "Record<string, Lean4Ref>")] fixed: JsValue,
) -> Result<JsValue> {
    let language = hash(language)?;
    let v = lean4::version(&language).ok_or_else(|| type_error("not a version of lean4"))?;
    let x = Export::parse(export_ndjson).map_err(rejection)?;
    let fixed = fixed_refs(&fixed)?;
    let t = translate::translate_with(&x, &language, v.builtins, &fixed).map_err(rejection)?;
    let ty = translate::declared_type(&x, &t, v.builtins, &name(decl_name)).map_err(rejection)?;
    let key = lean4::identity_key_of(&language, &ty)
        .ok_or_else(|| type_error("a type with no identity key"))?;
    Ok(identity_js(key))
}
