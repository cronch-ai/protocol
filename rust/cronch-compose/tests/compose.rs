//! The tool on the objects of `vectors/lean4/holes.ndjson`: what it writes and prints for each
//! pair is what the crate composes for it, and a pair it can't compose is refused on its own line.

use cronch_protocol::lean4::kernel::Ref;
use cronch_protocol::lean4::translate::{self, Export};
use cronch_protocol::lean4::{self, NamePart};
use cronch_protocol::{Hash, Object};
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

fn temp(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("cronch-compose-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// A theorem's name, construction and goal.
type Pair = (String, Hash, Hash);

/// The vector's objects, written to `dir` by CID, and its theorems' pairs.
fn objects(dir: &Path) -> (BTreeMap<Hash, Object>, Vec<Pair>, Hash) {
    let text = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vectors/lean4/holes.ndjson"),
    )
    .unwrap();
    let vectors = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vectors/lean4");
    let read = |f: &str| Export::parse(&std::fs::read_to_string(vectors.join(f)).unwrap()).unwrap();
    let (_, builtins) =
        translate::translate_language(&read("builtins.ndjson"), &BTreeMap::new()).unwrap();
    let (language, mut made) =
        translate::translate_language(&Export::parse(&text).unwrap(), &builtins.refs).unwrap();
    made.objects.extend(builtins.objects);
    for (h, o) in &made.objects {
        std::fs::write(dir.join(h.to_string()), o.encode()).unwrap();
    }
    let pairs = made
        .refs
        .iter()
        .filter_map(|(n, r)| match r {
            Ref::Value(c, g) => Some((dotted(n), *c, *g)),
            _ => None,
        })
        .collect();
    (
        made.objects,
        pairs,
        Object::Language(language).content_hash(),
    )
}

fn release() -> lean4::Release {
    lean4::Release {
        format: "3.1.0".into(),
        name: "4.35.0".into(),
        commit: "eb6cafb7290e8bd5f2937522d8d804f58f02bafc".into(),
    }
}

fn dotted(n: &lean4::Name) -> String {
    let parts: Vec<String> = n
        .iter()
        .map(|p| match p {
            NamePart::Str(s) => s.clone(),
            NamePart::Num(i) => i.to_string(),
        })
        .collect();
    parts.join(".")
}

fn run(release: &str, language: &Hash, dir: &Path, pairs: &str, out: &Path) -> Vec<Value> {
    let file = out.with_extension("pairs");
    std::fs::write(&file, pairs).unwrap();
    let ran = Command::new(env!("CARGO_BIN_EXE_cronch-compose"))
        .args([
            release.as_ref(),
            "eb6cafb7290e8bd5f2937522d8d804f58f02bafc".as_ref(),
            language.to_string().as_ref(),
            dir.as_os_str(),
            file.as_os_str(),
            out.as_os_str(),
        ])
        .output()
        .expect("the tool runs");
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    String::from_utf8(ran.stdout)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

fn names(v: &Value) -> Vec<String> {
    v.as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_str().unwrap().to_string())
        .collect()
}

#[test]
fn each_pair_is_composed_as_the_crate_composes_it() {
    let dir = temp("objects");
    let out = temp("out");
    let (all, pairs, language) = objects(&dir);
    let text: String = pairs.iter().map(|(_, c, g)| format!("{c} {g}\n")).collect();
    let lines = run("4.35.0", &language, &dir, &text, &out);
    assert_eq!(lines.len(), pairs.len());
    let none = BTreeMap::new();
    let mut with_open = Vec::new();
    for (i, ((name, c, g), line)) in pairs.iter().zip(&lines).enumerate() {
        let (Object::Construction(con), Object::Goal(goal)) = (&all[c], &all[g]) else {
            panic!("{name}")
        };
        let formed =
            lean4::export_with_open_goals(con, goal, &all, &none, &release(), &language).unwrap();
        let axioms = lean4::axioms_with_open_goals(con, goal, &all, &none, &language).unwrap();
        assert_eq!(line["pair"], i);
        let written = std::fs::read_to_string(out.join(line["formed"].as_str().unwrap())).unwrap();
        assert_eq!(written, formed.formed, "{name}");
        let expected: Vec<String> = axioms.formed.iter().map(|h| h.to_string()).collect();
        assert_eq!(names(&line["axioms"]), expected, "{name}");
        let open: Vec<String> = formed.open.iter().map(|h| h.to_string()).collect();
        assert_eq!(names(&line["open"]), open, "{name}");
        if !open.is_empty() {
            with_open.push(name.clone());
        }
    }
    // The vector's holes: a theorem citing a goal it leaves open.
    assert!(!with_open.is_empty());
}

#[test]
fn a_pair_that_cannot_be_composed_is_refused_on_its_own_line() {
    let dir = temp("refused-objects");
    let out = temp("refused-out");
    let (_, pairs, language) = objects(&dir);
    let (_, c, g) = &pairs[0];
    let missing = Hash::of(b"not an object");
    let text = format!("{c} {g}\n{c} {missing}\n{g} {g}\nnot a pair\n");
    let lines = run("4.35.0", &language, &dir, &text, &out);
    assert_eq!(lines.len(), 4);
    assert_eq!(lines[0]["formed"], "0");
    assert_eq!(
        lines[1]["refused"],
        format!("{missing} isn't among the objects")
    );
    assert_eq!(lines[2]["refused"], format!("{g} isn't a construction"));
    assert!(lines[3]["refused"]
        .as_str()
        .unwrap()
        .starts_with("a line that isn't"));
}
