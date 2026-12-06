//! The Rocq language definition (spec/languages/rocq.md): the rules that bytes can show, names,
//! the encoding of its forms, and composition.

use super::{from_js, rejection, set, type_error, valid_object, Result};
use cronch_protocol::rocq::{self, File, Source};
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
 * The files that Rocq composition with open holes forms, in order, and the holes it leaves open,
 * by their goals' content hashes. A construction satisfies its goal only if `open` is empty.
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

/// Throws a `CronchError` unless `goal` is well-formed in `rocq`.
#[wasm_bindgen(js_name = rocqCheckGoal)]
pub fn check_goal(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    rocq::check_goal(&self::goal(&goal)?).map_err(rejection)
}

/// Throws a `CronchError` unless `definition` is a well-formed library file in `rocq`.
#[wasm_bindgen(js_name = rocqCheckDefinition)]
pub fn check_definition(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] definition: JsValue,
) -> Result<()> {
    rocq::check_definition(&self::definition(&definition)?).map_err(rejection)
}

/// Throws a `CronchError` unless `construction` is well-formed as a construction for `goal`.
#[wasm_bindgen(js_name = rocqCheckConstruction)]
pub fn check_construction(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] goal: JsValue,
) -> Result<()> {
    rocq::check_construction(&self::construction(&construction)?, &self::goal(&goal)?)
        .map_err(rejection)
}

/// The bytes of a `spec` or `term`: Rocq text that imports the library files `imports`, in
/// order. Throws a `CronchError` unless they are well-formed.
#[wasm_bindgen(js_name = rocqSource)]
pub fn source(
    #[wasm_bindgen(unchecked_param_type = "Hash[]")] imports: Vec<String>,
    text: String,
) -> Result<Vec<u8>> {
    let imports = imports
        .iter()
        .map(|h| hash(h))
        .collect::<Result<Vec<_>>>()?;
    let bytes = Source { imports, text }.encode();
    Source::read(&bytes).map_err(rejection)?;
    Ok(bytes)
}

/// The `body` of a library file at the logical path `path`. Throws a `CronchError` unless it is
/// well-formed.
#[wasm_bindgen(js_name = rocqFile)]
pub fn file(path: String, text: String) -> Result<Vec<u8>> {
    let bytes = File { path, text }.encode();
    File::read(&bytes).map_err(rejection)?;
    Ok(bytes)
}

/// The name by which Rocq text cites the construction with this content hash.
#[wasm_bindgen(js_name = rocqCitationName)]
pub fn citation_name(
    #[wasm_bindgen(unchecked_param_type = "Hash")] construction: &str,
) -> Result<String> {
    Ok(rocq::citation_name(&hash(construction)?))
}

/// The name by which a term refers to the hole whose goal has this content hash.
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

/// The files that composition forms for `construction`, in order, from `objects` (the cited
/// constructions and definitions, and the goal of each construction) and `filling` (the content
/// hash of the construction that fills each hole, by its goal's content hash). Throws a
/// `CronchError` if composition fails.
#[wasm_bindgen(js_name = rocqFiles, unchecked_return_type = "RocqFile[]")]
pub fn compose(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<JsValue> {
    rocq::files(
        &self::construction(&construction)?,
        &self::objects(&objects)?,
        &self::filling(&filling)?,
    )
    .map(files)
    .map_err(rejection)
}

/// The files that composition with open holes forms for `construction`, and the holes it leaves
/// open: as `rocqFiles`, but a hole that `filling` doesn't fill is open, and declared as an axiom.
/// Throws a `CronchError` if composition fails.
#[wasm_bindgen(js_name = rocqFilesWithOpenHoles, unchecked_return_type = "RocqComposed")]
pub fn compose_with_open_holes(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] construction: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] objects: Vec<JsValue>,
    #[wasm_bindgen(unchecked_param_type = "Record<Hash, Hash>")] filling: JsValue,
) -> Result<JsValue> {
    let Composed { formed, open } = rocq::files_with_open_holes(
        &self::construction(&construction)?,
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
