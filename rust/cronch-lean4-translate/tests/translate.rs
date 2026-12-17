//! The tool on `vectors/lean4/builtins.ndjson`, which declares the built-ins, then on
//! `vectors/lean4/holes.ndjson` with its summary as a used library's, then again with its own.

use cronch_protocol::{Hash, Object};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

fn vector(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors/lean4")
        .join(file)
}

fn run(file: &str, out: &Path, used: &[&Path]) -> Value {
    let made = Command::new(env!("CARGO_BIN_EXE_cronch-lean4-translate"))
        .arg(vector(file))
        .arg(out)
        .args(used)
        .output()
        .expect("the tool runs");
    assert!(
        made.status.success(),
        "{}",
        String::from_utf8_lossy(&made.stderr)
    );
    serde_json::from_slice(&made.stdout).expect("a summary")
}

fn temp(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "cronch-lean4-translate-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

/// The summary of the built-ins, written beside their objects.
fn builtins(name: &str) -> (Value, PathBuf) {
    let out = temp(name);
    let summary = run("builtins.ndjson", &out, &[]);
    let path = out.with_extension("json");
    std::fs::write(&path, summary.to_string()).unwrap();
    (summary, path)
}

#[test]
fn each_object_is_written_under_the_digest_its_hash_names() {
    let (_, used) = builtins("builtins-own");
    let out = temp("own");
    let summary = run("holes.ndjson", &out, &[&used]);
    let objects = summary["objects"].as_object().unwrap();
    assert!(!objects.is_empty());
    for (cid, links) in objects {
        let h: Hash = cid.parse().unwrap();
        let bytes = std::fs::read(out.join(cid)).unwrap();
        assert_eq!(Hash::of(&bytes), h);
        let object = Object::decode(&bytes).unwrap();
        let listed: Vec<String> = links
            .as_array()
            .unwrap()
            .iter()
            .map(|l| l.as_str().unwrap().to_string())
            .collect();
        let language = summary["language"].as_str().unwrap();
        let expected: Vec<String> = object
            .links()
            .iter()
            .map(|l| l.to_string())
            .filter(|l| l != language)
            .collect();
        assert_eq!(listed, expected);
    }
    assert!(summary["refs"]["double_even"].is_array());
    assert!(summary["refs"]["Nat.add"].is_null());
}

#[test]
fn the_language_is_the_one_the_built_ins_make() {
    let (first, used) = builtins("builtins-language");
    let (_, again) = builtins("builtins-language-again");
    let language = first["language"].as_str().unwrap();
    assert!(first["objects"].as_object().unwrap().contains_key(language));
    let holes = run("holes.ndjson", &temp("holes-language"), &[&used, &again]);
    assert_eq!(holes["language"], first["language"]);
    // An export that declares not every built-in, with no summary that has them, is refused.
    let refused = Command::new(env!("CARGO_BIN_EXE_cronch-lean4-translate"))
        .arg(vector("holes.ndjson"))
        .arg(temp("holes-alone"))
        .output()
        .unwrap();
    assert!(!refused.status.success());
}

#[test]
fn a_used_library_is_linked_to_not_translated_again() {
    let (_, used) = builtins("builtins-used");
    let first = temp("first");
    let summary = run("holes.ndjson", &first, &[&used]);
    let own = first.with_extension("json");
    std::fs::write(&own, summary.to_string()).unwrap();
    let again = run("holes.ndjson", &temp("again"), &[&used, &own]);
    assert_eq!(again["objects"], serde_json::json!({}));
    assert_eq!(again["refs"], serde_json::json!({}));
}
