use super::lean4::{false_goal, ref_json, translation, LEAN};
use super::{hex, Json};
use cronch_protocol::lean4::builtins::VERSION_1;
use cronch_protocol::lean4::kernel::Ref;
use cronch_protocol::lean4::translate::{self, Export};
use cronch_protocol::lean4::{self, Name, NamePart, Source};
use cronch_protocol::{Construction, Goal, Holes, Object};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn name(n: &str) -> Name {
    n.split('.').map(|p| NamePart::Str(p.into())).collect()
}

/// The source construction that `IdentityCites.lean` cites: `fun n => n + 1`, for `Nat → Nat`.
fn program() -> Construction {
    let source = |text: &str| {
        Source {
            release: "4.35.0".into(),
            text: text.into(),
        }
        .encode()
    };
    let goal = Goal {
        spec_lang: LEAN.into(),
        spec: source("Nat \u{2192} Nat"),
        context: BTreeSet::new(),
    };
    Construction {
        goal: goal.content_hash(),
        term: source("fun n => n + 1"),
        holes: Holes::new(),
        deps: BTreeSet::new(),
    }
}

pub fn vectors(dir: &Path) -> Json {
    let tests = translation(dir, "lean4/tests.ndjson");
    let goal_of = |n: &str| -> Goal {
        let Ref::Lemma(h) = tests.refs[&name(n)] else {
            panic!("{n}")
        };
        let Object::Construction(c) = &tests.objects[&h] else {
            panic!()
        };
        let Object::Goal(g) = &tests.objects[&c.goal] else {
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
            .map(|n| lean4::identity(&goal_of(n)).unwrap().to_string())
            .collect();
        assert_eq!(ids.len(), 1, "{group:?}");
        for n in group {
            let g = goal_of(n);
            let key = lean4::identity_key(&g).unwrap();
            vectors.push(json!({
                "name": format!("the statement of {n} in Tests.lean"),
                "goal": hex(&Object::Goal(g.clone()).encode()),
                "identity_key": hex(&key),
                "identity": lean4::identity(&g).unwrap().to_string(),
            }));
        }
    }
    let distinct: BTreeSet<String> = vectors.iter().map(|v| v["identity"].to_string()).collect();
    assert_eq!(distinct.len(), groups.len());
    assert!(vectors
        .iter()
        .all(|v| v["identity"] != lean4::falsum_identity(LEAN).unwrap().to_string()));

    let falsum = false_goal();
    assert!(lean4::is_falsum(&falsum));
    vectors.push(json!({
        "name": "the kernel-form goal `False`",
        "goal": hex(&Object::Goal(falsum.clone()).encode()),
        "identity_key": hex(&lean4::identity_key(&falsum).unwrap()),
        "identity": lean4::identity(&falsum).unwrap().to_string(),
        "falsum": true,
    }));

    let mut sources = Vec::new();
    for (file, spec, fixed, same_as) in [
        ("lean4/identity-gt.ndjson", "(3 : Nat) > 2", BTreeMap::new(), Some("id_gt")),
        (
            "lean4/identity-cites.ndjson",
            "{ y : Nat // y = sha256_6323689ed8374beb6a7119726a9aa85044cf56d8c6ccb73ab144ab47036de62a 41 }",
            BTreeMap::from([(
                lean4::citation_name(&program().content_hash()),
                Ref::Value(program().content_hash()),
            )]),
            None,
        ),
    ] {
        let x = Export::parse(&std::fs::read_to_string(dir.join(file)).unwrap()).unwrap();
        let fixed_names: BTreeMap<Name, Ref> = fixed.iter().map(|(n, r)| (name(n), *r)).collect();
        let t = translate::translate_with(&x, LEAN, &VERSION_1, &fixed_names).unwrap();
        let ty = translate::declared_type(&x, &t, &VERSION_1, &name("sha256_identity")).unwrap();
        let key = lean4::identity_key_of(LEAN, &ty).unwrap();
        let identity = cronch_protocol::Hash::of(&key).to_string();
        if let Some(n) = same_as {
            assert_eq!(identity, lean4::identity(&goal_of(n)).unwrap().to_string());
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
        "description": "The identity function of the Lean 4 language definition (spec/languages/lean4.md, Section 8). In `vectors`, each `goal` is the hex of a kernel-form goal, whose identity key MUST be `identity_key` (hex) and identity hash `identity`; goals translated from statements that differ only as Section 8 allows share their identity. A goal is a falsum goal (Section 8.4) exactly when `falsum` is true; it is false where absent. In `sources`, each vector is a source-form goal whose `spec` (release 4.35.0) elaborates, in the module that Section 8.1 forms, to the type of the declaration `sha256_identity` in the export in the file `export` (relative to this directory), where the constants in `fixed` are cited constructions with those references: translating the export with them, the type's identity key MUST be `identity_key` and its identity hash `identity`.",
        "vectors": vectors,
        "sources": sources,
    })
}
