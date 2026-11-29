//! The Lean 4 language definition (spec/languages/lean4.md): the rules that bytes can show,
//! names, and composition.

use super::{from_js, rejection, type_error, valid_object, Result};
use cronch_protocol::lean4;
use cronch_protocol::{Construction, Goal, Hash, Object};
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

fn hash(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

/// Throws a `CronchError` unless `goal` is well-formed in `lean4`.
#[wasm_bindgen(js_name = lean4CheckGoal)]
pub fn check_goal(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    lean4::check_goal(&self::goal(&goal)?).map_err(rejection)
}

/// Throws a `CronchError` unless `construction` is well-formed as a construction for `goal`.
#[wasm_bindgen(js_name = lean4CheckConstruction)]
pub fn check_construction(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    lean4::check_construction(&self::construction(&construction)?, &self::goal(&goal)?)
        .map_err(rejection)
}

/// The name by which a term cites the construction with this content hash.
#[wasm_bindgen(js_name = lean4CitationName)]
pub fn citation_name(
    #[wasm_bindgen(unchecked_param_type = "Hash")] construction: &str,
) -> Result<String> {
    Ok(lean4::citation_name(&hash(construction)?))
}

/// The name by which a term refers to the hole whose goal has this content hash.
#[wasm_bindgen(js_name = lean4HoleName)]
pub fn hole_name(#[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str) -> Result<String> {
    Ok(lean4::hole_name(&hash(goal)?))
}

/// The module that composition forms for `construction`, from `objects` (the cited
/// constructions and the goal of each construction) and `filling` (the content hash of the
/// construction that fills each hole, by its goal's content hash). Throws a `CronchError` if
/// composition fails.
#[wasm_bindgen(js_name = lean4Module)]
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
    lean4::module(&self::construction(&construction)?, &objects, &filling).map_err(rejection)
}
