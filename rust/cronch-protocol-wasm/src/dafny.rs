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

/// Throws a `CronchError` unless `goal` is well-formed in `dafny`.
#[wasm_bindgen(js_name = dafnyCheckGoal)]
pub fn check_goal(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    dafny::check_goal(&self::goal(&goal)?).map_err(rejection)
}

/// Throws a `CronchError` unless `definition` is well-formed in `dafny`.
#[wasm_bindgen(js_name = dafnyCheckDefinition)]
pub fn check_definition(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] definition: JsValue,
) -> Result<()> {
    dafny::check_definition(&self::definition(&definition)?).map_err(rejection)
}

/// Throws a `CronchError` unless `construction` is well-formed as a construction for `goal`.
#[wasm_bindgen(js_name = dafnyCheckConstruction)]
pub fn check_construction(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    dafny::check_construction(&self::construction(&construction)?, &self::goal(&goal)?)
        .map_err(rejection)
}

/// The name by which Dafny text cites the construction or definition with this content hash.
#[wasm_bindgen(js_name = dafnyCitationName)]
pub fn citation_name(
    #[wasm_bindgen(unchecked_param_type = "Hash")] object: &str,
) -> Result<String> {
    Ok(dafny::citation_name(&hash(object)?))
}

/// The name by which a term refers to the hole whose goal has this content hash.
#[wasm_bindgen(js_name = dafnyHoleName)]
pub fn hole_name(#[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str) -> Result<String> {
    Ok(dafny::hole_name(&hash(goal)?))
}

/// The module that composition forms for `construction`, from `objects` (the cited
/// constructions and definitions, and the goal of each construction) and `filling` (the content
/// hash of the construction that fills each hole, by its goal's content hash). Throws a
/// `CronchError` if composition fails.
#[wasm_bindgen(js_name = dafnyModule)]
pub fn module(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<String> {
    let objects = objects
        .iter()
        .map(|o| valid_object(o).map(|o| (o.content_hash(), o)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let filling = from_js::<BTreeMap<String, String>>(&filling)?
        .iter()
        .map(|(g, c)| Ok((hash(g)?, hash(c)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    dafny::module(&self::construction(&construction)?, &objects, &filling).map_err(rejection)
}

/// The module that composition with open holes forms for `construction`, and the holes it leaves
/// open: as `dafnyModule`, but a hole that `filling` doesn't fill is open, and declared as a
/// method or lemma whose contract Dafny assumes. Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = dafnyModuleWithOpenHoles, unchecked_return_type = "Composed")]
pub fn module_with_open_holes(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<JsValue> {
    let objects = objects
        .iter()
        .map(|o| valid_object(o).map(|o| (o.content_hash(), o)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let filling = from_js::<BTreeMap<String, String>>(&filling)?
        .iter()
        .map(|(g, c)| Ok((hash(g)?, hash(c)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    dafny::module_with_open_holes(&self::construction(&construction)?, &objects, &filling)
        .map(composed)
        .map_err(rejection)
}

/// The module that composition forms for `definition` alone, from `objects` (the definitions it
/// cites). Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = dafnyDefinitionModule)]
pub fn definition_module(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] definition: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
) -> Result<String> {
    let objects = objects
        .iter()
        .map(|o| valid_object(o).map(|o| (o.content_hash(), o)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    dafny::definition_module(&self::definition(&definition)?, &objects).map_err(rejection)
}
