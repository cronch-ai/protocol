//! Composes each (construction, goal) pair into what its goal's language checks, so a checker can
//! compose where it runs instead of being sent the composition.
//!
//! cronch-compose <release> <commit> <language> <objects dir> <pairs file> <out dir> [<format version>]
//!
//! `release` and `commit` name the release of Lean that will check the composition, such as
//! `4.35.0`, and the commit it was built from, and `language` is the CID of its language: a
//! checker is built from one release, and passes its own. The export names the release in its
//! header. A goal must be in that language, or in the base language, whose objects a release
//! checks with its own built-in table. `format version` is that of the exports that the release
//! reads, which its own `leanexport` writes in their first line: 3.1.0 if it isn't given.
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
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::exit;
use std::str::FromStr;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--version" {
        println!("cronch-compose {}", env!("CARGO_PKG_VERSION"));
        return;
    }
    if args.len() != 6 && args.len() != 7 {
        eprintln!(
            "usage: cronch-compose <release> <commit> <language> <objects dir> <pairs file> <out dir> [<format version>]"
        );
        exit(2);
    }
    let release = lean4::Release {
        name: args[0].clone(),
        commit: args[1].clone(),
        format: args.get(6).map_or("3.1.0", |f| f.as_str()).into(),
    };
    let language = Hash::from_str(&args[2]).unwrap_or_else(|_| fail(&args[2]));
    let dir = PathBuf::from(&args[3]);
    let pairs = std::fs::read_to_string(&args[4]).unwrap_or_else(|_| fail(&args[4]));
    let out = Path::new(&args[5]);
    std::fs::create_dir_all(out).unwrap_or_else(|_| fail(&args[5]));
    let mut read = Objects {
        dir,
        objects: BTreeMap::new(),
        whole: BTreeSet::new(),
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
    // Freeing every object one by one takes longer than it's worth.
    exit(0);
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
    read.load(&[g])?;
    if !matches!(read.objects.get(&g), Some(Object::Goal(_))) {
        return Err(format!("{g} isn't a goal"));
    }
    read.load(&[c])?;
    read.reach(&[c, g, *language])?;
    let objects = &read.objects;
    let (Some(Object::Construction(construction)), Some(Object::Goal(goal))) =
        (objects.get(&c), objects.get(&g))
    else {
        return Err(format!("{c} isn't a construction"));
    };
    if lean4::table_in(objects, language).is_err() {
        return Err(format!(
            "{language} is a language this tool doesn't compose"
        ));
    }
    let none = BTreeMap::new();
    let (formed, axioms) =
        lean4::export_and_axioms(construction, goal, objects, &none, release, language)
            .map_err(|e| format!("{e:?}"))?;
    Ok(Composed {
        formed: formed.formed,
        axioms: axioms.into_iter().collect(),
        open: formed.open.into_iter().collect(),
    })
}

/// Objects read from the dir once each, by CID.
struct Objects {
    dir: PathBuf,
    objects: BTreeMap<Hash, Object>,
    /// Those of `objects` whose every link is there too, and so on.
    whole: BTreeSet<Hash>,
}

impl Objects {
    fn read(dir: &Path, h: &Hash) -> Result<Object, String> {
        let bytes = std::fs::read(dir.join(h.to_string()))
            .map_err(|_| format!("{h} isn't among the objects"))?;
        if Hash::of(&bytes) != *h {
            return Err(format!("the file named {h} holds another object"));
        }
        Object::decode(&bytes).map_err(|e| format!("{h}: {e:?}"))
    }

    /// Reads those of `wanted` that aren't read yet, on several threads when there are many.
    fn load(&mut self, wanted: &[Hash]) -> Result<(), String> {
        let new: Vec<Hash> = wanted
            .iter()
            .filter(|h| !self.objects.contains_key(h))
            .copied()
            .collect();
        let dir = &self.dir;
        let read = |part: &[Hash]| -> Result<Vec<(Hash, Object)>, String> {
            part.iter().map(|h| Ok((*h, Self::read(dir, h)?))).collect()
        };
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
        let size = new.len().div_ceil(threads).max(16);
        let parts: Vec<_> = if new.len() <= size {
            vec![read(&new)]
        } else {
            std::thread::scope(|s| {
                let parts: Vec<_> = new.chunks(size).map(|p| s.spawn(move || read(p))).collect();
                parts
                    .into_iter()
                    .map(|p| {
                        p.join()
                            .unwrap_or_else(|_| fail("a thread that reads objects"))
                    })
                    .collect()
            })
        };
        for part in parts {
            self.objects.extend(part?);
        }
        Ok(())
    }

    /// Reads every object `from` reaches through links, a layer of links at a time.
    fn reach(&mut self, from: &[Hash]) -> Result<(), String> {
        let mut seen = BTreeSet::new();
        let mut layer = from.to_vec();
        loop {
            layer.retain(|h| !self.whole.contains(h) && seen.insert(*h));
            if layer.is_empty() {
                break;
            }
            self.load(&layer)?;
            layer = layer.iter().flat_map(|h| self.objects[h].links()).collect();
        }
        self.whole.append(&mut seen);
        Ok(())
    }
}

fn names(hashes: &[Hash]) -> Vec<String> {
    hashes.iter().map(|h| h.to_string()).collect()
}

fn fail(what: &str) -> ! {
    eprintln!("cronch-compose: {what}");
    exit(1)
}
