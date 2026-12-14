//! The tool on `vectors/lean4/holes.ndjson`, translated on its own and then again with its own
//! summary as a used library's.

use cronch_protocol::{Hash, Object};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

fn vector() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vectors/lean4/holes.ndjson")
}

fn run(out: &Path, used: &[&Path]) -> Value {
    let made = Command::new(env!("CARGO_BIN_EXE_cronch-lean4-translate"))
        .arg("1")
        .arg(vector())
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

#[test]
fn each_object_is_written_under_the_digest_its_hash_names() {
    let out = temp("own");
    let summary = run(&out, &[]);
    let objects = summary["objects"].as_object().unwrap();
    assert!(!objects.is_empty());
    for (cid, links) in objects {
        let h: Hash = cid.parse().unwrap();
        let hex: String = h.digest().iter().map(|b| format!("{b:02x}")).collect();
        let bytes = std::fs::read(out.join(hex)).unwrap();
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
    assert!(summary["refs"]["Nat.add"].is_array());
}

#[test]
fn a_used_library_is_linked_to_not_translated_again() {
    let first = temp("first");
    let summary = run(&first, &[]);
    let used = first.with_extension("json");
    std::fs::write(&used, summary.to_string()).unwrap();
    let again = run(&temp("again"), &[&used]);
    assert_eq!(again["objects"], serde_json::json!({}));
    assert_eq!(again["refs"], serde_json::json!({}));
}
