//! Compares two releases' exports of the built-ins (spec/languages/lean4.md, "The Built-in
//! Table"). Prints the language each export's built-ins give, `language <cid>`, then for each
//! built-in `same <name>` or `differs <name>`, and exits 1 if any differs. Used by
//! tools/lean4/check_release.py.
//!
//! cargo run --example lean4_builtins --features lean4 -- <listed.ndjson> <candidate.ndjson>

use cronch_protocol::lean4::translate::{translate_language, Export};
use cronch_protocol::lean4::{self, builtins::Builtin};
use cronch_protocol::Object;
use std::collections::BTreeMap;

fn table(path: &str) -> Vec<Builtin> {
    let text = std::fs::read_to_string(path).expect("the export");
    let export = Export::parse(&text).expect("a well-formed export");
    let (language, _) = translate_language(&export, &BTreeMap::new()).expect("a translation");
    println!(
        "language {}",
        Object::Language(language.clone()).content_hash()
    );
    lean4::table_of(&language).expect("a table")
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, listed, candidate] = &args[..] else {
        panic!("usage: lean4_builtins <listed.ndjson> <candidate.ndjson>")
    };
    let (a, b) = (table(listed), table(candidate));
    let mut differ = false;
    for (x, y) in a.iter().zip(&b) {
        let same = x.reference == y.reference;
        differ |= !same;
        println!("{} {}", if same { "same" } else { "differs" }, x.name);
    }
    std::process::exit(i32::from(differ));
}
