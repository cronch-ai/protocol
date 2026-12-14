//! Compares a release's export of the built-ins with a version's built-in table
//! (spec/languages/lean4.md, "The Built-in Table"). For each built-in, prints `same <name>` or
//! `differs <name>`, and exits 1 if any differs. Used by tools/lean4/check_release.py.
//!
//! cargo run --example lean4_builtins --features lean4 -- <builtins.ndjson> [version] [--table]
//!
//! `version` is the version's number, 1 unless given. With `--table`, prints instead each
//! built-in's reference as translated from the export without the table, one per line:
//! `<name> def <hash>` or `<name> member <hash> <position>`.

use cronch_protocol::lean4::kernel::Ref;
use cronch_protocol::lean4::{self, translate};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = args
        .get(1)
        .expect("usage: lean4_builtins <builtins.ndjson> [version] [--table]");
    let number: u64 = args.get(2).filter(|a| !a.starts_with("--")).map_or(1, |a| {
        a.trim_start_matches("lean4@")
            .parse()
            .expect("a version number")
    });
    let table = args.iter().any(|a| a == "--table");
    let version = lean4::VERSIONS
        .iter()
        .find(|v| v.number == number)
        .expect("an unknown version");
    let text = std::fs::read_to_string(path).expect("the export");
    let export = translate::Export::parse(&text).expect("a well-formed export");
    let language = version.language_hash();
    let builtins = if table { &[][..] } else { version.builtins };
    let made = translate::translate(&export, &language, builtins).expect("a translation");
    let mut differ = false;
    for b in version.builtins {
        let name: lean4::Name = b
            .name
            .split('.')
            .map(|p| lean4::NamePart::Str(p.into()))
            .collect();
        let found = made.refs.get(&name);
        if table {
            match found.expect(b.name) {
                Ref::Def(h) => println!("{} def {}", b.name, hex(h.digest())),
                Ref::Member(h, i) => println!("{} member {} {i}", b.name, hex(h.digest())),
                r => panic!("{}: {r:?}", b.name),
            }
            continue;
        }
        let same = found == Some(&b.reference);
        differ |= !same;
        println!("{} {}", if same { "same" } else { "differs" }, b.name);
    }
    std::process::exit(i32::from(differ));
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
