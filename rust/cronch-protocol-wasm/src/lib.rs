//! JavaScript bindings to `cronch-protocol`. The encoders decode their own output, so they only
//! return bytes the decoders accept.

use cronch_protocol::cbor::Value;
use cronch_protocol::{Envelope, Error, Failure, Hash, Language, Object, Outcome};
use js_sys::{Array, JsString, Reflect, TypeError, Uint8Array};
use serde::de::DeserializeOwned;
use serde::Deserialize;
use serde::Serialize;
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

mod cbor;
mod dafny;
mod effects;
mod exchange;
mod execution;
mod extensions;
mod http;
mod lean4;
mod rocq;
mod verus;

type Result<T> = core::result::Result<T, JsValue>;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
/**
 * Thrown for bytes or a structure the protocol does not allow. A structure of the wrong shape is
 * a `TypeError` instead.
 */
export interface CronchError extends Error {
  name: "CronchError";
  /** `unsupported_version` if the only defect is the protocol version, `invalid` otherwise. */
  kind: "invalid" | "unsupported_version";
  version?: bigint;
}

/**
 * What composition forms, and the cited goals it leaves open, by their content hashes. With a
 * closed filling, `open` is empty.
 */
export interface Composed {
  formed: string;
  open: Hash[];
}

/**
 * The old object hashes and their replacements. Each language replacement must be the new
 * language object itself; `migrate` checks its type and encoding.
 */
export interface MigrationTable {
  objects?: Record<Hash, Hash>;
  languages?: Record<Hash, CronchObject>;
}

export function migrate(
  from: string,
  bytes: Uint8Array | number[],
  mappings?: MigrationTable,
): Uint8Array;
"#;

/// The protocol release this package is, as `0.16.2`: the version in `rust/Cargo.toml`. A user
/// that pins one release checks it at load.
#[wasm_bindgen]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_string()
}

/// Migrates one object from `from`, applying the caller's object and language mappings. Signed
/// objects whose signed fields change cannot be migrated; retain them under their old hashes and
/// issue new signatures after re-running or rebuilding the work.
#[wasm_bindgen(skip_typescript)]
pub fn migrate(
    from: &str,
    bytes: &[u8],
    #[wasm_bindgen(unchecked_param_type = "MigrationTable | undefined")] mappings: Option<JsValue>,
) -> Result<Vec<u8>> {
    let from = release(from).ok_or_else(|| type_error(&format!("not a release: {from:?}")))?;
    let mappings = migration_table(mappings)?;
    let mut bytes = bytes.to_vec();
    for (to, convert) in CONVERSIONS {
        if from < release(to).expect("a release") {
            let convert = convert.ok_or_else(|| {
                js_sys::Error::new(&format!("no conversion of objects to {to} in this release"))
            })?;
            bytes = convert(&bytes, &mappings)?;
        }
    }
    Ok(bytes)
}

/// The reencode steps that change objects with no kept source, by the release they lead to, and
/// each one's conversion. Grows with `migrations/`; `js/test/migrate.test.js` checks the two agree.
type Conversion = fn(&[u8], &Migrations) -> Result<Vec<u8>>;
const CONVERSIONS: &[(&str, Option<Conversion>)] = &[
    // Languages as data: written by the cutover, with its vectors in migrations/0.15.7-0.16.0/.
    ("0.16.0", Some(migrate_0157)),
    // Programs as Lean goals: effects goals gone, so a new effects family, language and
    // signatures. Vectors in migrations/0.16.4-0.16.5/.
    ("0.16.5", Some(migrate_0164)),
];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MigrationTable {
    #[serde(default)]
    objects: BTreeMap<Hash, Hash>,
    #[serde(default)]
    languages: BTreeMap<Hash, Object>,
}

struct Migrations {
    objects: BTreeMap<Hash, Hash>,
    languages: BTreeMap<Hash, Language>,
}

fn migration_table(value: Option<JsValue>) -> Result<Migrations> {
    let input = match value {
        Some(value) => serde_wasm_bindgen::from_value::<MigrationTable>(value)
            .map_err(|error| type_error(&error.to_string()))?,
        None => MigrationTable {
            objects: BTreeMap::new(),
            languages: BTreeMap::new(),
        },
    };
    let mut objects = input.objects;
    let mut languages = BTreeMap::new();
    for (from, object) in input.languages {
        let Object::Language(language) = object else {
            return Err(type_error("a language migration target is not a language"));
        };
        let encoded = Object::Language(language.clone()).encode();
        Object::decode(&encoded).map_err(rejection)?;
        let to = Object::Language(language.clone()).content_hash();
        if objects.get(&from).is_some_and(|existing| *existing != to) {
            return Err(type_error(
                "a language and object migration disagree on the target hash",
            ));
        }
        objects.insert(from, to);
        languages.insert(from, language);
    }
    Ok(Migrations { objects, languages })
}

fn migrate_0157(bytes: &[u8], mappings: &Migrations) -> Result<Vec<u8>> {
    let object = match Object::decode(bytes) {
        Ok(object) => object,
        Err(_) => {
            let old = Hash::of(bytes);
            return mappings
                .languages
                .get(&old)
                .map(|language| Object::Language(language.clone()).encode())
                .ok_or_else(|| {
                    js_sys::Error::new(
                        "not a current object or a legacy language with a supplied mapping",
                    )
                    .into()
                });
        }
    };
    match object {
        Object::LanguageFamily(_) => Ok(bytes.to_vec()),
        Object::Language(mut language) => {
            remap_hash(&mut language.family, &mappings.objects);
            remap_value(&mut language.prelude, &mappings.objects);
            Ok(Object::Language(language).encode())
        }
        Object::Goal(mut goal) => {
            goal.language = migrate_language_hash(goal.language, mappings)?;
            remap_value(&mut goal.spec, &mappings.objects);
            Ok(Object::Goal(goal).encode())
        }
        Object::Construction(mut construction) => {
            remap_value(&mut construction.term, &mappings.objects);
            Ok(Object::Construction(construction).encode())
        }
        Object::Definition(mut definition) => {
            definition.language = migrate_language_hash(definition.language, mappings)?;
            remap_value(&mut definition.body, &mappings.objects);
            Ok(Object::Definition(definition).encode())
        }
        Object::CheckReceipt(mut receipt) => {
            let changed = remap_hash(&mut receipt.construction, &mappings.objects)
                | remap_hash(&mut receipt.goal, &mappings.objects)
                | remap_hash(&mut receipt.checker, &mappings.objects);
            if changed {
                return Err(js_sys::Error::new(
                    "a signed check receipt cannot be re-encoded; retain it as historical evidence and re-run the checker",
                )
                .into());
            }
            Ok(bytes.to_vec())
        }
        Object::CheckRun(mut run) => {
            let changed = remap_hash(&mut run.construction, &mappings.objects)
                | remap_hash(&mut run.goal, &mappings.objects)
                | remap_hash(&mut run.checker, &mappings.objects);
            if changed {
                return Err(js_sys::Error::new(
                    "a signed check run cannot be re-encoded; retain it as historical evidence and re-run the checker",
                )
                .into());
            }
            Ok(bytes.to_vec())
        }
        Object::Tool(mut tool) => {
            let changed = remap_hash(&mut tool.language, &mappings.objects)
                | remap_hash(&mut tool.program, &mappings.objects)
                | remap_hash(&mut tool.built_from, &mappings.objects);
            if changed {
                return Err(js_sys::Error::new(
                    "a signed tool cannot be re-encoded; rebuild and re-sign it",
                )
                .into());
            }
            Ok(bytes.to_vec())
        }
    }
}

/// The effects family and language of 0.16.4, which 0.16.5 replaces (its forms dropped
/// `effects-goal`).
const EFFECTS_FAMILY_0164: &str = "bafyreicsuulecf3iywpjmqjd6f3xlpznxfx3g242fy6a444ihx3hsmragu";
const EFFECTS_LANGUAGE_0164: &str = "bafyreihglqht4qs2f55hx75vdjxm2zavb6poepji5cs7gcqms3rmwlhasu";

/// 0.16.4 -> 0.16.5: the old effects family and language become this release's; a definition in
/// the old effects language (an effect signature) moves to the new one; an effects goal is refused,
/// since 0.16.5 has no form for it (a program goal is a host-language goal, effects.md Section 4).
/// Everything else only has its links rewritten by the caller's object table, and signed objects
/// whose links would change are refused, as in 0.16.0.
fn migrate_0164(bytes: &[u8], mappings: &Migrations) -> Result<Vec<u8>> {
    let old_family: Hash = EFFECTS_FAMILY_0164.parse().expect("a hash");
    let old_language: Hash = EFFECTS_LANGUAGE_0164.parse().expect("a hash");
    let family = Object::LanguageFamily(cronch_protocol::language::effects());
    let language = Object::Language(cronch_protocol::language::effects_language());
    let mut objects = mappings.objects.clone();
    objects.insert(old_family, family.content_hash());
    objects.insert(old_language, language.content_hash());
    let hash = Hash::of(bytes);
    if hash == old_family {
        return Ok(family.encode());
    }
    if hash == old_language {
        return Ok(language.encode());
    }
    let object = Object::decode(bytes).map_err(rejection)?;
    match object {
        Object::LanguageFamily(_) => Ok(bytes.to_vec()),
        Object::Language(mut language) => {
            remap_hash(&mut language.family, &objects);
            remap_value(&mut language.prelude, &objects);
            Ok(Object::Language(language).encode())
        }
        Object::Goal(mut goal) => {
            if goal.language == old_language {
                return Err(js_sys::Error::new(
                    "an effects goal has no form from 0.16.5; state the program as a goal in its host language",
                )
                .into());
            }
            remap_hash(&mut goal.language, &objects);
            remap_value(&mut goal.spec, &objects);
            Ok(Object::Goal(goal).encode())
        }
        Object::Construction(mut construction) => {
            remap_value(&mut construction.term, &objects);
            Ok(Object::Construction(construction).encode())
        }
        Object::Definition(mut definition) => {
            remap_hash(&mut definition.language, &objects);
            remap_value(&mut definition.body, &objects);
            Ok(Object::Definition(definition).encode())
        }
        Object::CheckReceipt(mut receipt) => {
            let changed = remap_hash(&mut receipt.construction, &objects)
                | remap_hash(&mut receipt.goal, &objects)
                | remap_hash(&mut receipt.checker, &objects);
            if changed {
                return Err(js_sys::Error::new(
                    "a signed check receipt cannot be re-encoded; retain it as historical evidence and re-run the checker",
                )
                .into());
            }
            Ok(bytes.to_vec())
        }
        Object::CheckRun(mut run) => {
            let changed = remap_hash(&mut run.construction, &objects)
                | remap_hash(&mut run.goal, &objects)
                | remap_hash(&mut run.checker, &objects);
            if changed {
                return Err(js_sys::Error::new(
                    "a signed check run cannot be re-encoded; retain it as historical evidence and re-run the checker",
                )
                .into());
            }
            Ok(bytes.to_vec())
        }
        Object::Tool(mut tool) => {
            let changed = remap_hash(&mut tool.language, &objects)
                | remap_hash(&mut tool.program, &objects)
                | remap_hash(&mut tool.built_from, &objects);
            if changed {
                return Err(js_sys::Error::new(
                    "a signed tool cannot be re-encoded; rebuild and re-sign it",
                )
                .into());
            }
            Ok(bytes.to_vec())
        }
    }
}

fn migrate_language_hash(old: Hash, mappings: &Migrations) -> Result<Hash> {
    if let Some(language) = mappings.languages.get(&old) {
        return Ok(Object::Language(language.clone()).content_hash());
    }
    if mappings
        .languages
        .values()
        .any(|language| Object::Language(language.clone()).content_hash() == old)
    {
        return Ok(old);
    }
    Err(js_sys::Error::new("no new language object was supplied for this old language").into())
}

fn remap_hash(hash: &mut Hash, mappings: &BTreeMap<Hash, Hash>) -> bool {
    if let Some(new) = mappings.get(hash) {
        let changed = *hash != *new;
        *hash = *new;
        changed
    } else {
        false
    }
}

fn remap_value(value: &mut Value, mappings: &BTreeMap<Hash, Hash>) -> bool {
    match value {
        Value::Link(bytes) => {
            let Some(old) = Hash::from_link(bytes) else {
                return false;
            };
            let Some(new) = mappings.get(&old) else {
                return false;
            };
            let Value::Link(link) = new.to_link() else {
                return false;
            };
            let changed = old != *new;
            *bytes = link;
            changed
        }
        Value::Array(values) => values.iter_mut().fold(false, |changed, value| {
            remap_value(value, mappings) | changed
        }),
        Value::Map(entries) => entries.iter_mut().fold(false, |changed, (_, value)| {
            remap_value(value, mappings) | changed
        }),
        _ => false,
    }
}

fn release(text: &str) -> Option<(u64, u64, u64)> {
    let mut parts = text.split('.').map(|p| p.parse::<u64>().ok());
    let r = (parts.next()??, parts.next()??, parts.next()??);
    parts.next().is_none().then_some(r)
}

/// The language of the combinators `not`, `all_of` and `any_of` (core.md, Section 7.2).
#[wasm_bindgen(js_name = combinatorsLanguage, unchecked_return_type = "CronchObject")]
pub fn combinators_language() -> JsValue {
    to_js(&Object::Language(
        cronch_protocol::language::combinators_language(),
    ))
}

/// The one language of `effects`.
#[wasm_bindgen(js_name = effectsLanguage, unchecked_return_type = "CronchObject")]
pub fn effects_language() -> JsValue {
    to_js(&Object::Language(
        cronch_protocol::language::effects_language(),
    ))
}

/// The goal that the goal with content hash `goal` does not hold.
#[wasm_bindgen(js_name = notGoal, unchecked_return_type = "CronchObject")]
pub fn not_goal(#[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str) -> Result<JsValue> {
    Ok(to_js(&Object::Goal(cronch_protocol::language::not(
        &hash_arg(goal)?,
    ))))
}

fn hash_arg(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

fn hashes(goals: Vec<String>) -> Result<Vec<Hash>> {
    goals.iter().map(|g| hash_arg(g)).collect()
}

/// The goal that one construction satisfies every one of `goals`. Throws a `TypeError` for fewer
/// than two distinct goals.
#[wasm_bindgen(js_name = allOfGoal, unchecked_return_type = "CronchObject")]
pub fn all_of_goal(
    #[wasm_bindgen(unchecked_param_type = "Hash[]")] goals: Vec<String>,
) -> Result<JsValue> {
    cronch_protocol::language::all_of(&hashes(goals)?)
        .map(|g| to_js(&Object::Goal(g)))
        .ok_or_else(|| TypeError::new("fewer than two distinct goals").into())
}

/// The goal that a construction satisfies any one of `goals`. Throws a `TypeError` for fewer
/// than two distinct goals.
#[wasm_bindgen(js_name = anyOfGoal, unchecked_return_type = "CronchObject")]
pub fn any_of_goal(
    #[wasm_bindgen(unchecked_param_type = "Hash[]")] goals: Vec<String>,
) -> Result<JsValue> {
    cronch_protocol::language::any_of(&hashes(goals)?)
        .map(|g| to_js(&Object::Goal(g)))
        .ok_or_else(|| TypeError::new("fewer than two distinct goals").into())
}

#[wasm_bindgen(js_name = decodeObject, unchecked_return_type = "CronchObject")]
pub fn decode_object(bytes: &[u8]) -> Result<JsValue> {
    Ok(to_js(&Object::decode(bytes).map_err(rejection)?))
}

#[wasm_bindgen(js_name = encodeObject)]
pub fn encode_object(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<Vec<u8>> {
    Ok(valid_object(&object)?.encode())
}

#[wasm_bindgen(js_name = contentHash, unchecked_return_type = "Hash")]
pub fn content_hash(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<String> {
    Ok(valid_object(&object)?.content_hash().to_string())
}

/// The content hashes `object` links to, in the order its links appear.
#[wasm_bindgen(js_name = linksOf, unchecked_return_type = "Hash[]")]
pub fn links_of(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<Vec<String>> {
    Ok(valid_object(&object)?
        .links()
        .iter()
        .map(Hash::to_string)
        .collect())
}

#[wasm_bindgen(js_name = decodeEnvelope, unchecked_return_type = "Envelope")]
pub fn decode_envelope(bytes: &[u8]) -> Result<JsValue> {
    Ok(to_js(&Envelope::decode(bytes).map_err(rejection)?))
}

#[wasm_bindgen(js_name = encodeEnvelope)]
pub fn encode_envelope(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<Vec<u8>> {
    let bytes = from_js::<Envelope>(&envelope)?.encode();
    Envelope::decode(&bytes).map_err(rejection)?;
    Ok(bytes)
}

#[wasm_bindgen(js_name = requestHash, unchecked_return_type = "Hash")]
pub fn request_hash(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<String> {
    Ok(Hash::of(&encode_envelope(envelope)?).to_string())
}

/// `envelope` with `requirement`, a namespace or an extension name, among its requirements, in
/// order. A required namespace must also be in `ext`.
#[wasm_bindgen(js_name = withRequirement, unchecked_return_type = "Envelope")]
pub fn with_requirement(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    requirement: &str,
) -> Result<JsValue> {
    let mut e = from_js::<Envelope>(&envelope)?;
    e.require(requirement);
    Envelope::decode(&e.encode()).map_err(rejection)?;
    Ok(to_js(&e))
}

/// The `unsupported` failure for the requirements of `envelope` that a receiver does not
/// understand: namespaces not in `implemented`, extension names whose namespace is not in
/// `implemented` or that are not in `understood`, and the namespace of an extension call's `type`
/// if it is not in `implemented`. `undefined` if it understands every one.
#[wasm_bindgen(js_name = unsupportedRequirements, unchecked_return_type = "Outcome | undefined")]
pub fn unsupported_requirements(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    implemented: Vec<String>,
    understood: Vec<String>,
) -> Result<JsValue> {
    let e = Envelope::decode(&from_js::<Envelope>(&envelope)?.encode()).map_err(rejection)?;
    let implemented: Vec<&str> = implemented.iter().map(String::as_str).collect();
    let missing = e.unsupported(&implemented, |r| understood.iter().any(|u| u == r));
    Ok(match missing.is_empty() {
        true => JsValue::UNDEFINED,
        false => to_js(&Outcome::Failure(Failure::unsupported(&missing))),
    })
}

/// The requirements an `unsupported` failure lists: empty if it has no detail. `undefined` for a
/// result that is not an `unsupported` failure. Throws a `CronchError` if the detail is not a
/// list of requirements in order, so that the requester discards the response.
#[wasm_bindgen(js_name = notUnderstood, unchecked_return_type = "string[] | undefined")]
pub fn not_understood(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] outcome: JsValue,
) -> Result<JsValue> {
    let Outcome::Failure(f) = from_js::<Outcome>(&outcome)? else {
        return Ok(JsValue::UNDEFINED);
    };
    match f.not_understood() {
        None => Ok(JsValue::UNDEFINED),
        Some(r) => Ok(to_js(&r.map_err(rejection)?)),
    }
}

/// The `missing` failure listing `hashes`, put in order, each once. Throws a `TypeError` if
/// there are none, or one is not a hash.
#[wasm_bindgen(js_name = missingObjects, unchecked_return_type = "Outcome")]
pub fn missing_objects(
    #[wasm_bindgen(unchecked_param_type = "Hash[]")] hashes: Vec<String>,
) -> Result<JsValue> {
    let hashes = hashes
        .iter()
        .map(|h| h.parse::<Hash>().map_err(|e| type_error(&format!("{e}"))))
        .collect::<Result<Vec<Hash>>>()?;
    let failure = Failure::missing(hashes).ok_or_else(|| type_error("no hashes"))?;
    Ok(to_js(&Outcome::Failure(failure)))
}

/// The content hashes a `missing` failure lists, ascending. `undefined` for a result that is not
/// a `missing` failure. Throws a `CronchError` if it has no detail or the detail is not a list of
/// hashes in order, so that the requester discards the response.
#[wasm_bindgen(js_name = lacks, unchecked_return_type = "Hash[] | undefined")]
pub fn lacks(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] outcome: JsValue,
) -> Result<JsValue> {
    let Outcome::Failure(f) = from_js::<Outcome>(&outcome)? else {
        return Ok(JsValue::UNDEFINED);
    };
    match f.lacks() {
        None => Ok(JsValue::UNDEFINED),
        Some(r) => {
            let hashes: Vec<String> = r.map_err(rejection)?.iter().map(Hash::to_string).collect();
            Ok(to_js(&hashes))
        }
    }
}

#[wasm_bindgen(js_name = hashOf, unchecked_return_type = "Hash")]
pub fn hash_of(bytes: &[u8]) -> String {
    Hash::of(bytes).to_string()
}

#[wasm_bindgen(js_name = parseHash)]
pub fn parse_hash(#[wasm_bindgen(unchecked_param_type = "Hash")] text: &str) -> Result<Vec<u8>> {
    let hash: Hash = text.parse().map_err(|e| type_error(&format!("{e}")))?;
    Ok(hash.digest().to_vec())
}

#[wasm_bindgen(js_name = formatHash, unchecked_return_type = "Hash")]
pub fn format_hash(digest: &[u8]) -> Result<String> {
    let digest: [u8; 32] = digest
        .try_into()
        .map_err(|_| type_error("a SHA-256 digest is 32 bytes"))?;
    Ok(Hash::from_digest(digest).to_string())
}

fn valid_object(value: &JsValue) -> Result<Object> {
    Object::decode(&from_js::<Object>(value)?.encode()).map_err(rejection)
}

fn rejection(e: Error) -> JsValue {
    let error = js_sys::Error::new(&e.to_string());
    error.set_name("CronchError");
    let kind = match e {
        Error::UnsupportedVersion(_) => "unsupported_version",
        _ => "invalid",
    };
    set(&error, "kind", &kind.into());
    if let Error::UnsupportedVersion(v) = e {
        set(&error, "version", &v.into());
    }
    error.into()
}

fn type_error(message: &str) -> JsValue {
    TypeError::new(message).into()
}

fn composed(c: cronch_protocol::Composed<String>) -> JsValue {
    let out: JsValue = js_sys::Object::new().into();
    set(&out, "formed", &JsValue::from(c.formed));
    let open: Array = c
        .open
        .iter()
        .map(|h| JsValue::from(h.to_string()))
        .collect();
    set(&out, "open", &open.into());
    out
}

fn set(target: &JsValue, key: &str, value: &JsValue) {
    let _ = Reflect::set(target, &key.into(), value);
}

fn to_js(value: &impl Serialize) -> JsValue {
    value
        .serialize(&serde_wasm_bindgen::Serializer::new().serialize_maps_as_objects(true))
        .expect("every protocol structure has a JavaScript form")
}

pub(crate) fn from_js<T: DeserializeOwned>(value: &JsValue) -> Result<T> {
    if let Some(defect) = invalid_utf16(value, 0) {
        return Err(type_error(&defect));
    }
    serde_wasm_bindgen::from_value(value.clone()).map_err(|e| type_error(&e.to_string()))
}

/// Deeper than any protocol structure.
const MAX_DEPTH: usize = 16;

fn invalid_utf16(value: &JsValue, depth: usize) -> Option<String> {
    if let Some(s) = value.dyn_ref::<JsString>() {
        return (!s.is_valid_utf16()).then(|| format!("{s:?} isn't valid UTF-16"));
    }
    if value.is_instance_of::<Uint8Array>() || !value.is_object() {
        return None;
    }
    if depth == MAX_DEPTH {
        return Some(format!("nested more than {MAX_DEPTH} deep"));
    }
    let children: Array = if Array::is_array(value) {
        value.clone().unchecked_into()
    } else {
        js_sys::Object::values(value.unchecked_ref())
    };
    children
        .iter()
        .find_map(|child| invalid_utf16(&child, depth + 1))
}
