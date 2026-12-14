//! The Rocq language definition (spec/languages/rocq.md): the rules that bytes can show, names,
//! and composition.

use super::{from_js, rejection, set, type_error, valid_object, Result};
use cronch_protocol::rocq;
use cronch_protocol::{Composed, Construction, Definition, Goal, Hash, Object};
use js_sys::Array;
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
/** A file that Rocq composition forms: its path in the directory, and its contents. */
export interface RocqFile {
  path: string;
  contents: string;
}

/**
 * The files that Rocq composition forms, in order, and the cited goals it leaves open, by their
 * content hashes. With a closed filling, `open` is empty.
 */
export interface RocqComposed {
  formed: RocqFile[];
  open: Hash[];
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

fn definition(value: &JsValue) -> Result<Definition> {
    match valid_object(value)? {
        Object::Definition(d) => Ok(d),
        _ => Err(type_error("not a definition")),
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

fn files(files: Vec<(String, String)>) -> JsValue {
    files
        .into_iter()
        .map(|(path, contents)| {
            let file: JsValue = js_sys::Object::new().into();
            set(&file, "path", &JsValue::from(path));
            set(&file, "contents", &JsValue::from(contents));
            file
        })
        .collect::<Array>()
        .into()
}

/// The content hash of the `rocq` language.
#[wasm_bindgen(js_name = rocqLanguageHash, unchecked_return_type = "Hash")]
pub fn language_hash() -> String {
    rocq::language_hash().to_string()
}

/// Throws a `CronchError` unless `goal` is well-formed in `rocq`.
#[wasm_bindgen(js_name = rocqCheckGoal)]
pub fn check_goal(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    rocq::check_goal(&self::goal(&goal)?)
        .map(|_| ())
        .map_err(rejection)
}

/// Throws a `CronchError` unless `definition` is a well-formed library file in `rocq`.
#[wasm_bindgen(js_name = rocqCheckDefinition)]
pub fn check_definition(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] definition: JsValue,
) -> Result<()> {
    rocq::check_definition(&self::definition(&definition)?)
        .map(|_| ())
        .map_err(rejection)
}

/// Throws a `CronchError` unless `construction`'s term is well-formed in `rocq`.
#[wasm_bindgen(js_name = rocqCheckConstruction)]
pub fn check_construction(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
) -> Result<()> {
    rocq::check_construction(&self::construction(&construction)?)
        .map(|_| ())
        .map_err(rejection)
}

/// The name by which Rocq text refers to the construction with this content hash, by its value.
#[wasm_bindgen(js_name = rocqDefName)]
pub fn def_name(
    #[wasm_bindgen(unchecked_param_type = "Hash")] construction: &str,
) -> Result<String> {
    Ok(rocq::def_name(&hash(construction)?))
}

/// The name by which a term cites the goal with this content hash.
#[wasm_bindgen(js_name = rocqHoleName)]
pub fn hole_name(#[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str) -> Result<String> {
    Ok(rocq::hole_name(&hash(goal)?))
}

/// The name of the definition by which composition states the type of the goal with this content
/// hash.
#[wasm_bindgen(js_name = rocqGoalName)]
pub fn goal_name(#[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str) -> Result<String> {
    Ok(rocq::goal_name(&hash(goal)?))
}

/// The files that composition forms for `construction` checked against `goal`, in order, from
/// `objects` (the goals, constructions and library files that they link to, and the
/// constructions of the filling) and `filling` (the content hash of the construction assigned to
/// each cited goal, by the goal's content hash). Throws a `CronchError` if composition fails or a
/// cited goal is open.
#[wasm_bindgen(js_name = rocqFiles, unchecked_return_type = "RocqFile[]")]
pub fn compose(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<JsValue> {
    rocq::files(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
    )
    .map(files)
    .map_err(rejection)
}

/// The files that composition forms for `construction` checked against `goal`, and the cited
/// goals it leaves open: as `rocqFiles`, but a cited goal that `filling` assigns no construction
/// is open, and declared as an axiom. With an empty filling, these are the files of acceptance.
/// Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = rocqFilesWithOpenGoals, unchecked_return_type = "RocqComposed")]
pub fn compose_with_open_goals(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<JsValue> {
    let Composed { formed, open } = rocq::files_with_open_goals(
        &self::construction(&construction)?,
        &self::goal(&goal)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
    )
    .map_err(rejection)?;
    let out: JsValue = js_sys::Object::new().into();
    set(&out, "formed", &files(formed));
    let open: Array = open.iter().map(|h| JsValue::from(h.to_string())).collect();
    set(&out, "open", &open.into());
    Ok(out)
}

/// The files that composition forms for `definition` alone, from `objects` (the library files it
/// requires). Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = rocqDefinitionFiles, unchecked_return_type = "RocqFile[]")]
pub fn definition_files(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] definition: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
) -> Result<JsValue> {
    rocq::definition_files(&self::definition(&definition)?, &self::objects(&objects)?)
        .map(files)
        .map_err(rejection)
}
