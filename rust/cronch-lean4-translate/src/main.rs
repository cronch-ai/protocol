//! Translates a library's export into objects, once, linking to the objects of the libraries it
//! uses instead of translating them again.
//!
//! cronch-lean4-translate <version> <export.ndjson> <out dir> [<summary.json> ...]
//!
//! `version` is the number of the `lean4` version to translate in. Each `summary.json` is the
//! summary of a library the export uses, as this tool printed it: every name it has a reference
//! for is passed as already translated. Each object made is written to `<out dir>/<sha256 of its
//! bytes, in hex>`, which is the digest its content hash names. Then the library's summary is
//! printed:
//!
//! ```json
//! {"language": "bafy...",
//!  "objects": {"bafy...": ["bafy...", ...]},
//!  "refs": {"Nat.two_mul": ["value", "bafy...", "bafy..."]},
//!  "untranslated": ["..."]}
//! ```
//!
//! `objects` names each object made, with the objects it links to besides its language. `refs`
//! has the export's own names only, not those of a used library.

use cronch_protocol::lean4::kernel::Ref;
use cronch_protocol::lean4::translate::{self, Export};
use cronch_protocol::lean4::{self, Name, NamePart};
use cronch_protocol::Hash;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::process::exit;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() < 3 {
        eprintln!(
            "usage: cronch-lean4-translate <version> <export.ndjson> <out dir> [<summary.json> ...]"
        );
        exit(2);
    }
    let number: u64 = args[0].parse().unwrap_or_else(|_| fail("a version number"));
    let version = lean4::VERSIONS
        .iter()
        .find(|v| v.number == number)
        .unwrap_or_else(|| fail("an unknown version of lean4"));
    let language = version.language_hash();
    let mut fixed = BTreeMap::new();
    for path in &args[3..] {
        let text = read(path);
        let summary: Value = serde_json::from_str(&text).unwrap_or_else(|_| fail(path));
        let refs = summary["refs"]
            .as_object()
            .unwrap_or_else(|| fail("a summary without refs"));
        for (n, r) in refs {
            fixed.insert(name(n), ref_of(r).unwrap_or_else(|| fail(n)));
        }
    }
    let export = Export::parse(&read(&args[1])).unwrap_or_else(|e| fail(&format!("{e:?}")));
    let made = translate::translate_with(&export, &language, version.builtins, &fixed)
        .unwrap_or_else(|e| fail(&format!("{e:?}")));
    let out = std::path::Path::new(&args[2]);
    std::fs::create_dir_all(out).unwrap_or_else(|_| fail(&args[2]));
    let mut objects = Map::new();
    for (h, o) in &made.objects {
        let file = out.join(hex(h.digest()));
        std::fs::write(&file, o.encode()).unwrap_or_else(|_| fail(&file.display().to_string()));
        let links: Vec<Value> = o
            .links()
            .iter()
            .filter(|l| **l != language)
            .map(|l| Value::from(l.to_string()))
            .collect();
        objects.insert(h.to_string(), links.into());
    }
    let refs: Map<String, Value> = made
        .refs
        .iter()
        .filter(|(n, _)| !fixed.contains_key(*n))
        .map(|(n, r)| (dotted(n), ref_json(r)))
        .collect();
    let untranslated: Vec<String> = made.untranslated.iter().map(dotted).collect();
    let summary = json!({
        "language": language.to_string(),
        "objects": objects,
        "refs": refs,
        "untranslated": untranslated,
    });
    println!("{summary}");
}

fn fail<T>(what: &str) -> T {
    eprintln!("cronch-lean4-translate: {what}");
    exit(1)
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|_| fail(path))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A name as the JavaScript package writes it: its parts joined by dots.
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

fn ref_json(r: &Ref) -> Value {
    let h = |h: &Hash| Value::from(h.to_string());
    match r {
        Ref::Def(x) => json!(["def", h(x)]),
        Ref::Member(x, i) => json!(["member", h(x), i]),
        Ref::Own(i) => json!(["self", i]),
        Ref::Goal(x) => json!(["goal", h(x)]),
        Ref::Value(c, g) => json!(["value", h(c), h(g)]),
    }
}

fn ref_of(v: &Value) -> Option<Ref> {
    let items = v.as_array()?;
    let h = |i: usize| items.get(i)?.as_str()?.parse::<Hash>().ok();
    let n = |i: usize| items.get(i)?.as_u64();
    Some(match items.first()?.as_str()? {
        "def" => Ref::Def(h(1)?),
        "member" => Ref::Member(h(1)?, n(2)?),
        "self" => Ref::Own(n(1)?),
        "goal" => Ref::Goal(h(1)?),
        "value" => Ref::Value(h(1)?, h(2)?),
        _ => return None,
    })
}
