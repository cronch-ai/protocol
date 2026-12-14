//! The Dafny language definition (spec/languages/dafny.md): the rules that bytes can show, names,
//! and composition.

use super::{composed, from_js, rejection, type_error, valid_object, Result};
use cronch_protocol::dafny;
use cronch_protocol::{Construction, Definition, Goal, Hash, Object};
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;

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

fn definition(value: &JsValue) -> Result<Definition> {
    match valid_object(value)? {
        Object::Definition(d) => Ok(d),
        _ => Err(type_error("not a definition")),
    }
}

fn hash(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

fn objects(objects: &[JsValue]) -> Result<BTreeMap<Hash, Object>> {
    objects
        .iter()
        .map(|o| valid_object(o).map(|o| (o.content_hash(), o)))
        .collect()
}

fn filling(filling: &JsValue) -> Result<BTreeMap<Hash, Hash>> {
    from_js::<BTreeMap<String, String>>(filling)?
        .iter()
        .map(|(g, c)| Ok((hash(g)?, hash(c)?)))
        .collect()
}

/// The content hash of the `dafny` language.
#[wasm_bindgen(js_name = dafnyLanguageHash, unchecked_return_type = "Hash")]
pub fn language_hash() -> String {
    dafny::language_hash().to_string()
}

/// Throws a `CronchError` unless `goal` is well-formed in `dafny`.
#[wasm_bindgen(js_name = dafnyCheckGoal)]
pub fn check_goal(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    dafny::check_goal(&self::goal(&goal)?)
        .map(|_| ())
        .map_err(rejection)
}

/// Throws a `CronchError` unless `definition` is well-formed in `dafny`.
#[wasm_bindgen(js_name = dafnyCheckDefinition)]
pub fn check_definition(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] definition: JsValue,
) -> Result<()> {
    dafny::check_definition(&self::definition(&definition)?)
        .map(|_| ())
        .map_err(rejection)
}

/// Throws a `CronchError` unless `construction`'s term is well-formed in `dafny`.
#[wasm_bindgen(js_name = dafnyCheckConstruction)]
pub fn check_construction(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
) -> Result<()> {
    dafny::check_construction(&self::construction(&construction)?)
        .map(|_| ())
        .map_err(rejection)
}

/// The name by which Dafny text refers to the construction or definition with this content
/// hash.
#[wasm_bindgen(js_name = dafnyDefName)]
pub fn def_name(#[wasm_bindgen(unchecked_param_type = "Hash")] object: &str) -> Result<String> {
    Ok(dafny::def_name(&hash(object)?))
}

/// The name by which a term cites the goal with this content hash.
#[wasm_bindgen(js_name = dafnyGoalName)]
pub fn goal_name(#[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str) -> Result<String> {
    Ok(dafny::goal_name(&hash(goal)?))
}

/// The module that composition forms for `construction` checked against `goal`, from `objects`
/// (the cited goals, the definitions and the constructions of the filling) and `filling` (the
/// content hash of the construction assigned to each cited goal, by the goal's content hash).
/// Throws a `CronchError` if composition fails or a cited goal is open.
#[wasm_bindgen(js_name = dafnyModule)]
pub fn module(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<String> {
    dafny::module(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
    )
    .map_err(rejection)
}

/// The module that composition forms for `construction` checked against `goal`, and the cited
/// goals it leaves open: as `dafnyModule`, but a cited goal that `filling` assigns no
/// construction is open, and declared as a method or lemma whose contract Dafny assumes. With an empty
/// filling, this is the module of acceptance. Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = dafnyModuleWithOpenGoals, unchecked_return_type = "Composed")]
pub fn module_with_open_goals(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<JsValue> {
    dafny::module_with_open_goals(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
    )
    .map(composed)
    .map_err(rejection)
}

/// The module that composition forms for `definition` alone, from `objects` (the definitions it
/// links to). Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = dafnyDefinitionModule)]
pub fn definition_module(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] definition: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
) -> Result<String> {
    dafny::definition_module(&self::definition(&definition)?, &self::objects(&objects)?)
        .map_err(rejection)
}
