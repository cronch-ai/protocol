use super::lean4::{
    builtin_refs, lean, lean_language, ref_json, sconstruction, sgoal, translation,
};
use super::{hex, Json};
use cronch_protocol::lean4::kernel::Ref;
use cronch_protocol::lean4::translate::{self, Export};
use cronch_protocol::lean4::{self, Name, NamePart};
use cronch_protocol::{Construction, Goal, Object};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn name(n: &str) -> Name {
    n.split('.').map(|p| NamePart::Str(p.into())).collect()
}

/// The goal of the construction that `IdentityCites.lean` cites: `Nat → Nat`.
fn program_goal() -> Goal {
    sgoal("Nat \u{2192} Nat")
}

/// The source construction that `IdentityCites.lean` cites: `fun n => n + 1`.
fn program() -> Construction {
    sconstruction("fun n => n + 1", &[])
}

pub fn vectors(dir: &Path) -> Json {
    let tests = translation(dir, "lean4/tests.ndjson");
    let goal_of = |n: &str| -> Goal {
        let Ref::Value(_, g) = tests.refs[&name(n)] else {
            panic!("{n}")
        };
        let Object::Goal(g) = &tests.objects[&g] else {
            panic!()
        };
        g.clone()
    };
    let groups: [&[&str]; 9] = [
        &["id_not", "id_arrow", "id_ne"],
        &["id_gt", "id_lt"],
        &["id_ge", "id_le"],
        &["id_n", "id_m"],
        &["id_u", "id_v"],
        &["t"],
        &["p4"],
        &["p7"],
        &["p9"],
    ];
    let mut vectors = Vec::new();
    for group in groups {
        let ids: BTreeSet<String> = group
            .iter()
            .map(|n| {
                lean4::identity(&goal_of(n), &lean_language())
                    .unwrap()
                    .to_string()
            })
            .collect();
        assert_eq!(ids.len(), 1, "{group:?}");
        for n in group {
            let g = goal_of(n);
            let key = lean4::identity_key(&g, &lean_language()).unwrap();
            vectors.push(json!({
                "name": format!("the statement of {n} in Tests.lean"),
                "goal": hex(&Object::Goal(g.clone()).encode()),
                "identity_key": hex(&key),
                "identity": lean4::identity(&g, &lean_language()).unwrap().to_string(),
            }));
        }
    }
    let distinct: BTreeSet<String> = vectors.iter().map(|v| v["identity"].to_string()).collect();
    assert_eq!(distinct.len(), groups.len());

    let mut sources = Vec::new();
    let cited = program().content_hash().to_string();
    for (file, spec, fixed, same_as) in [
        (
            "lean4/identity-gt.ndjson",
            "(3 : Nat) > 2".to_string(),
            BTreeMap::new(),
            Some("id_gt"),
        ),
        (
            "lean4/identity-cites.ndjson",
            format!("{{ y : Nat // y = {cited} 41 }}"),
            BTreeMap::from([(
                program().content_hash().to_string(),
                Ref::Value(program().content_hash(), program_goal().content_hash()),
            )]),
            None,
        ),
    ] {
        let export = std::fs::read_to_string(dir.join(file)).unwrap();
        for n in fixed.keys() {
            assert!(export.contains(n.as_str()), "{file} names {n}");
        }
        let x = Export::parse(&export).unwrap();
        let fixed_names: BTreeMap<Name, Ref> = fixed.iter().map(|(n, r)| (name(n), *r)).collect();
        let mut with = builtin_refs().clone();
        with.extend(fixed_names);
        let (l, t) = translate::translate_language(&x, &with).unwrap();
        assert_eq!(Object::Language(l.clone()).content_hash(), lean());
        let table = lean4::table_of(&l).unwrap();
        let ty = translate::declared_type(&x, &t, &table, &name("sha256_identity")).unwrap();
        let key = lean4::identity_key_of(&l, &ty).unwrap();
        let identity = cronch_protocol::Hash::of(&key).to_string();
        if let Some(n) = same_as {
            assert_eq!(
                identity,
                lean4::identity(&goal_of(n), &lean_language())
                    .unwrap()
                    .to_string()
            );
        }
        sources.push(json!({
            "name": format!("the source goal `{spec}`"),
            "spec": spec,
            "export": file,
            "fixed": fixed.iter().map(|(n, r)| (n.clone(), ref_json(r))).collect::<serde_json::Map<_, _>>(),
            "identity_key": hex(&key),
            "identity": identity,
        }));
    }

    json!({
        "description": "The identity function of the Lean 4 language definition (spec/languages/lean4.md, Section 8). In `vectors`, each `goal` is the hex of a kernel-form goal, whose identity key MUST be `identity_key` (hex) and identity hash `identity`; goals translated from statements that differ only as Section 8 allows share their identity. In `sources`, each vector is a source-form goal whose `spec` (release 4.35.0) elaborates, in the module that Section 8.1 forms, to the type of the declaration `sha256_identity` in the export in the file `export` (relative to this directory), where the constants in `fixed` are cited constructions with those references: translating the export with them and with the summary of `builtins.ndjson`, the type's identity key MUST be `identity_key` and its identity hash `identity`.",
        "vectors": vectors,
        "sources": sources,
    })
}
