//! The Lean 4 language definition (spec/languages/lean4.md): the rules that bytes can show,
//! names, and composition.

use super::{from_js, rejection, set, type_error, valid_object, Result};
use cronch_protocol::lean4::{self, ElaboratedType, Expr, Level, Name, NamePart};
use cronch_protocol::{Construction, Goal, Hash, Object};
use js_sys::Uint8Array;
use serde_json::{Map, Value as Json};
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
export interface Lean4Identity {
  identity: Hash;
  identityKey: Uint8Array;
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

/// The identity hash and identity key of a goal in `specLang` whose elaborated type is the type of
/// the declaration `declName` in `exportNdjson`, an export in the format of lean4export
/// (<https://github.com/leanprover/lean4export>). Throws a `TypeError` if the export is not in
/// that format, has no such declaration, or its type refers to an entry it doesn't have.
#[wasm_bindgen(js_name = lean4Identity, unchecked_return_type = "Lean4Identity")]
pub fn identity(spec_lang: &str, export_ndjson: &str, decl_name: &str) -> Result<JsValue> {
    let t = elaborated_type(export_ndjson, decl_name).map_err(|e| type_error(&e))?;
    let key = lean4::identity_key(spec_lang, &t)
        .ok_or_else(|| type_error("a type that refers to an entry it doesn't have"))?;
    let out = js_sys::Object::new();
    set(&out, "identity", &Hash::of(&key).to_string().into());
    set(&out, "identityKey", &Uint8Array::from(&key[..]).into());
    Ok(out.into())
}

type Parsed<T> = std::result::Result<T, String>;

fn elaborated_type(export: &str, decl_name: &str) -> Parsed<ElaboratedType> {
    let mut names: BTreeMap<u64, Name> = BTreeMap::from([(0, Vec::new())]);
    let mut levels: BTreeMap<u64, usize> = BTreeMap::from([(0, 0)]);
    let mut exprs: BTreeMap<u64, usize> = BTreeMap::new();
    let mut t = ElaboratedType {
        level_params: Vec::new(),
        levels: vec![Level::Zero],
        exprs: Vec::new(),
    };
    let mut declarations = Vec::new();
    for line in export.lines().filter(|l| !l.trim().is_empty()) {
        let line: Json =
            serde_json::from_str(line).map_err(|e| format!("a line that isn't JSON: {e}"))?;
        let object = line.as_object().ok_or("a line that isn't an object")?;
        if let Some(n) = object.get("in") {
            let (pre, part) = match (object.get("str"), object.get("num")) {
                (Some(s), _) => (
                    id(&s["pre"])?,
                    NamePart::Str(
                        s["str"]
                            .as_str()
                            .ok_or("a name part that isn't text")?
                            .into(),
                    ),
                ),
                (_, Some(n)) => (id(&n["pre"])?, NamePart::Num(id(&n["i"])?)),
                _ => return Err("a name of neither kind".into()),
            };
            let mut name = entry(&names, pre)?.clone();
            name.push(part);
            names.insert(id(n)?, name);
        } else if let Some(l) = object.get("il") {
            let at = |v: &Json| -> Parsed<usize> { entry(&levels, id(v)?).copied() };
            let level = match (object.get("succ"), object.get("max"), object.get("imax")) {
                (Some(s), _, _) => Level::Succ(at(s)?),
                (_, Some(m), _) => Level::Max(at(&m[0])?, at(&m[1])?),
                (_, _, Some(m)) => Level::IMax(at(&m[0])?, at(&m[1])?),
                _ => {
                    let p = object.get("param").ok_or("a level of no kind")?;
                    Level::Param(entry(&names, id(p)?)?.clone())
                }
            };
            levels.insert(id(l)?, t.levels.len());
            t.levels.push(level);
        } else if let Some(e) = object.get("ie") {
            let expr = expression(object, &names, &levels, &exprs)?;
            exprs.insert(id(e)?, t.exprs.len());
            t.exprs.push(expr);
        } else {
            declarations.push(line);
        }
    }
    let wanted: Vec<&str> = decl_name.split('.').collect();
    let (root, params) = declarations
        .iter()
        .find_map(|d| declaration(d, &names, &wanted))
        .ok_or_else(|| format!("no declaration named {decl_name}"))?;
    let root = *entry(&exprs, root)?;
    t.level_params = params
        .iter()
        .map(|p| entry(&names, *p).cloned())
        .collect::<Parsed<_>>()?;
    t.exprs.truncate(root + 1);
    Ok(t)
}

fn id(v: &Json) -> Parsed<u64> {
    v.as_u64()
        .ok_or_else(|| format!("{v} where an index belongs"))
}

fn entry<T>(map: &BTreeMap<u64, T>, i: u64) -> Parsed<&T> {
    map.get(&i)
        .ok_or_else(|| format!("a reference to {i}, which comes later or not at all"))
}

fn expression(
    line: &Map<String, Json>,
    names: &BTreeMap<u64, Name>,
    levels: &BTreeMap<u64, usize>,
    exprs: &BTreeMap<u64, usize>,
) -> Parsed<Expr> {
    let (kind, v) = line
        .iter()
        .find(|(k, _)| *k != "ie")
        .ok_or("an expression of no kind")?;
    let at = |v: &Json| -> Parsed<usize> { entry(exprs, id(v)?).copied() };
    let text =
        |v: &Json| -> Parsed<String> { Ok(v.as_str().ok_or("a literal that isn't text")?.into()) };
    Ok(match kind.as_str() {
        "bvar" => Expr::BVar(id(v)?),
        "sort" => Expr::Sort(*entry(levels, id(v)?)?),
        "const" => Expr::Const(
            entry(names, id(&v["name"])?)?.clone(),
            v["us"]
                .as_array()
                .ok_or("a constant without levels")?
                .iter()
                .map(|u| entry(levels, id(u)?).copied())
                .collect::<Parsed<_>>()?,
        ),
        "app" => Expr::App(at(&v["fn"])?, at(&v["arg"])?),
        "lam" => Expr::Lam(at(&v["type"])?, at(&v["body"])?),
        "forallE" => Expr::ForallE(at(&v["type"])?, at(&v["body"])?),
        "letE" => Expr::LetE(at(&v["type"])?, at(&v["value"])?, at(&v["body"])?),
        "natVal" => Expr::Nat(text(v)?),
        "strVal" => Expr::Str(text(v)?),
        "mdata" => Expr::MData(at(&v["expr"])?),
        "proj" => Expr::Proj(
            entry(names, id(&v["typeName"])?)?.clone(),
            id(&v["idx"])?,
            at(&v["struct"])?,
        ),
        other => return Err(format!("an expression of kind {other}")),
    })
}

/// The type and universe parameters of the declaration named `wanted` within `item`, at any
/// depth: an object with a `name`, a `type` and `levelParams`.
fn declaration(
    item: &Json,
    names: &BTreeMap<u64, Name>,
    wanted: &[&str],
) -> Option<(u64, Vec<u64>)> {
    match item {
        Json::Object(o) => {
            if let (Some(n), Some(t), Some(Json::Array(ps))) =
                (o.get("name"), o.get("type"), o.get("levelParams"))
            {
                let named = n.as_u64().and_then(|n| names.get(&n)).is_some_and(|n| {
                    n.len() == wanted.len()
                        && n.iter().zip(wanted).all(|(part, w)| match part {
                            NamePart::Str(s) => s == w,
                            NamePart::Num(i) => i.to_string() == *w,
                        })
                });
                if named {
                    let params = ps.iter().map(Json::as_u64).collect::<Option<_>>()?;
                    return Some((t.as_u64()?, params));
                }
            }
            o.values().find_map(|v| declaration(v, names, wanted))
        }
        Json::Array(a) => a.iter().find_map(|v| declaration(v, names, wanted)),
        _ => None,
    }
}
