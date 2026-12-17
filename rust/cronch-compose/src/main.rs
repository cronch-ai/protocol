//! Composes each (construction, goal) pair into what its goal's language checks, so a checker can
//! compose where it runs instead of being sent the composition.
//!
//! cronch-compose <release> <commit> <language> <objects dir> <pairs file> <out dir>
//!
//! `release` and `commit` name the release of Lean that will check the composition, such as
//! `4.35.0`, and the commit it was built from, and `language` is the CID of its language: a
//! checker is built from one release, and passes its own. The export names the release in its
//! header. A goal must be in that language, or in the base language, whose objects a release
//! checks with its own built-in table.
//! Each object is read from `<objects dir>/<its CID>`. Each line of the pairs file is
//! `<construction> <goal>`. Every object the pair reaches through links must be in the dir, the
//! checker's language and its family included. A goal the construction cites
//! is left open (in `lean4`, declared as an axiom named by the goal). For pair `i` the composition
//! is written to `<out dir>/<i>`, and one line is printed:
//!
//! ```json
//! {"pair": 0, "formed": "0", "axioms": ["bafy..."], "open": ["bafy..."]}
//! {"pair": 1, "refused": "why"}
//! ```
//!
//! `axioms` are the axiom definitions the composition involves beyond the language's own, and
//! `open` the cited goals it leaves open. `lean4` is the only language composed so far; a pair in
//! any other is refused.

use cronch_protocol::lean4;
use cronch_protocol::{Hash, Object};
use serde_json::json;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::exit;
use std::str::FromStr;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--version" {
        println!("cronch-compose {}", env!("CARGO_PKG_VERSION"));
        return;
    }
    if args.len() != 6 {
        eprintln!(
            "usage: cronch-compose <release> <commit> <language> <objects dir> <pairs file> <out dir>"
        );
        exit(2);
    }
    let release = lean4::Release {
        name: args[0].clone(),
        commit: args[1].clone(),
    };
    let language = Hash::from_str(&args[2]).unwrap_or_else(|_| fail(&args[2]));
    let dir = PathBuf::from(&args[3]);
    let pairs = std::fs::read_to_string(&args[4]).unwrap_or_else(|_| fail(&args[4]));
    let out = Path::new(&args[5]);
    std::fs::create_dir_all(out).unwrap_or_else(|_| fail(&args[5]));
    let mut read = Objects {
        dir,
        cache: BTreeMap::new(),
    };
    for (i, line) in pairs.lines().filter(|l| !l.trim().is_empty()).enumerate() {
        let answer = match compose(&mut read, &release, &language, line) {
            Ok(composed) => {
                std::fs::write(out.join(i.to_string()), &composed.formed)
                    .unwrap_or_else(|_| fail(&args[5]));
                json!({
                    "pair": i,
                    "formed": i.to_string(),
                    "axioms": names(&composed.axioms),
                    "open": names(&composed.open),
                })
            }
            Err(why) => json!({"pair": i, "refused": why}),
        };
        println!("{answer}");
    }
}

struct Composed {
    formed: String,
    axioms: Vec<Hash>,
    open: Vec<Hash>,
}

fn compose(
    read: &mut Objects,
    release: &lean4::Release,
    language: &Hash,
    line: &str,
) -> Result<Composed, String> {
    let mut words = line.split_whitespace();
    let (Some(c), Some(g), None) = (words.next(), words.next(), words.next()) else {
        return Err(format!("a line that isn't `<construction> <goal>`: {line}"));
    };
    let c = Hash::from_str(c).map_err(|_| format!("{c} isn't a CID"))?;
    let g = Hash::from_str(g).map_err(|_| format!("{g} isn't a CID"))?;
    let Object::Goal(goal) = read.get(&g)? else {
        return Err(format!("{g} isn't a goal"));
    };
    let Object::Construction(construction) = read.get(&c)? else {
        return Err(format!("{c} isn't a construction"));
    };
    let objects = read.reach(&[c, g, *language])?;
    if lean4::table_in(&objects, language).is_err() {
        return Err(format!(
            "{language} is a language this tool doesn't compose"
        ));
    }
    let none = BTreeMap::new();
    let formed =
        lean4::export_with_open_goals(&construction, &goal, &objects, &none, release, language)
            .map_err(|e| format!("{e:?}"))?;
    let axioms = lean4::axioms_with_open_goals(&construction, &goal, &objects, &none, language)
        .map_err(|e| format!("{e:?}"))?;
    Ok(Composed {
        formed: formed.formed,
        axioms: axioms.formed.into_iter().collect(),
        open: formed.open.into_iter().collect(),
    })
}

/// Objects read from the dir once each, by CID.
struct Objects {
    dir: PathBuf,
    cache: BTreeMap<Hash, Object>,
}

impl Objects {
    fn get(&mut self, h: &Hash) -> Result<Object, String> {
        if let Some(o) = self.cache.get(h) {
            return Ok(o.clone());
        }
        let bytes = std::fs::read(self.dir.join(h.to_string()))
            .map_err(|_| format!("{h} isn't among the objects"))?;
        if Hash::of(&bytes) != *h {
            return Err(format!("the file named {h} holds another object"));
        }
        let o = Object::decode(&bytes).map_err(|e| format!("{h}: {e:?}"))?;
        self.cache.insert(*h, o.clone());
        Ok(o)
    }

    /// Every object `from` reaches through links.
    fn reach(&mut self, from: &[Hash]) -> Result<BTreeMap<Hash, Object>, String> {
        let mut objects = BTreeMap::new();
        let mut stack = from.to_vec();
        while let Some(h) = stack.pop() {
            if objects.contains_key(&h) {
                continue;
            }
            let o = self.get(&h)?;
            stack.extend(o.links());
            objects.insert(h, o);
        }
        Ok(objects)
    }
}

fn names(hashes: &[Hash]) -> Vec<String> {
    hashes.iter().map(|h| h.to_string()).collect()
}

fn fail(what: &str) -> ! {
    eprintln!("cronch-compose: {what}");
    exit(1)
}
