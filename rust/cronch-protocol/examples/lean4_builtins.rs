//! Compares a release's export of the built-ins with a version's built-in table
//! (spec/languages/lean4.md, "The Built-in Table"). For each built-in, prints `same <name>` or
//! `differs <name>`, and exits 1 if any differs. Used by tools/lean4/check_release.py.
//!
//! cargo run --example lean4_builtins --features lean4 -- <builtins.ndjson> [lean4@1]

use cronch_protocol::lean4::{self, translate};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = args
        .get(1)
        .expect("usage: lean4_builtins <builtins.ndjson> [spec_lang]");
    let spec_lang = args.get(2).map_or("lean4@1", String::as_str);
    let version = lean4::version(spec_lang).expect("an unknown version");
    let text = std::fs::read_to_string(path).expect("the export");
    let export = translate::Export::parse(&text).expect("a well-formed export");
    let made = translate::translate(&export, spec_lang, version.builtins).expect("a translation");
    let mut differ = false;
    for b in version.builtins {
        let name: lean4::Name = b
            .name
            .split('.')
            .map(|p| lean4::NamePart::Str(p.into()))
            .collect();
        let same = made.refs.get(&name) == Some(&b.reference);
        differ |= !same;
        println!("{} {}", if same { "same" } else { "differs" }, b.name);
    }
    std::process::exit(i32::from(differ));
}
