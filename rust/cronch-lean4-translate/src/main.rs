//! Translates a library's export into objects, once, linking to the objects of the libraries it
//! uses instead of translating them again.
//!
//! cronch-lean4-translate <export.ndjson> <out dir> [<summary.json> ...]
//!
//! Each `summary.json` is the summary of a library the export uses, as this tool printed it: every
//! name it has a reference for is passed as already translated. The language is the one that the
//! built-ins' references make (spec/languages/lean4.md, "Translation"): those of a summary, or,
//! if no summary has them, those of the export, which then declares every built-in. Each object made is written to `<out dir>/<its content
//! hash>`, as `bafy...`. Then the library's summary is printed:
//!
//! ```json
//! {"language": "bafy...",
//!  "objects": {"bafy...": ["bafy...", ...]},
//!  "refs": {"Nat.two_mul": ["value", "bafy...", "bafy..."]},
//!  "untranslated": ["..."]}
//! ```
//!
//! `objects` names each object made, with the objects it links to besides its language and the
//! base language. The family, the base language and the language are among the objects when the
//! export declares the built-ins. `refs` has the export's own names only, not those of a used
//! library. Every summary passed must have the same `language` as the result.

use cronch_protocol::lean4::kernel::Ref;
use cronch_protocol::lean4::translate::{self, Export};
use cronch_protocol::lean4::{self, Name, NamePart};
use cronch_protocol::object::Object;
use cronch_protocol::Hash;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::process::exit;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--version" {
        println!("cronch-lean4-translate {}", env!("CARGO_PKG_VERSION"));
        return;
    }
    if args.len() < 2 {
        eprintln!("usage: cronch-lean4-translate <export.ndjson> <out dir> [<summary.json> ...]");
        exit(2);
    }
    let mut fixed = BTreeMap::new();
    let mut linked = Vec::new();
    for path in &args[2..] {
        let text = read(path);
        let summary: Value = serde_json::from_str(&text).unwrap_or_else(|_| fail(path));
        linked.push(
            summary["language"]
                .as_str()
                .unwrap_or_else(|| fail("a summary without a language"))
                .to_string(),
        );
        let refs = summary["refs"]
            .as_object()
            .unwrap_or_else(|| fail("a summary without refs"));
        for (n, r) in refs {
            fixed.insert(name(n), ref_of(r).unwrap_or_else(|| fail(n)));
        }
    }
    let export = Export::parse(&read(&args[0])).unwrap_or_else(|e| fail(&format!("{e:?}")));
    let (l, made) =
        translate::translate_language(&export, &fixed).unwrap_or_else(|e| fail(&format!("{e:?}")));
    let language = Object::Language(l).content_hash();
    let base = Object::Language(lean4::base(export.family())).content_hash();
    if linked.iter().any(|h| *h != language.to_string()) {
        fail::<()>("a summary in another language than the built-ins make");
    }
    let out = std::path::Path::new(&args[1]);
    std::fs::create_dir_all(out).unwrap_or_else(|_| fail(&args[1]));
    // Writes an object, and says what it links to.
    let write = |(h, o): &(&Hash, &Object)| -> (String, Value) {
        let file = out.join(h.to_string());
        std::fs::write(&file, o.encode()).unwrap_or_else(|_| fail(&file.display().to_string()));
        let links: Vec<Value> = o
            .links()
            .iter()
            .filter(|l| **l != language && **l != base)
            .map(|l| Value::from(l.to_string()))
            .collect();
        (h.to_string(), links.into())
    };
    let all: Vec<(&Hash, &Object)> = made.objects.iter().collect();
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    let objects: Map<String, Value> = std::thread::scope(|s| {
        let parts: Vec<_> = all
            .chunks(all.len().div_ceil(threads).max(1))
            .map(|part| s.spawn(move || part.iter().map(write).collect::<Vec<_>>()))
            .collect();
        parts
            .into_iter()
            .flat_map(|p| {
                p.join()
                    .unwrap_or_else(|_| fail("a thread that writes objects"))
            })
            .collect()
    });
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
    // Freeing every object one by one would take longer than writing the summary.
    exit(0);
}

fn fail<T>(what: &str) -> T {
    eprintln!("cronch-lean4-translate: {what}");
    exit(1)
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|_| fail(path))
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
