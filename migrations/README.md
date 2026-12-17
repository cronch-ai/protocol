# Migrations

One file per release, the step from the release before it: `<from>-<to>.json`, written by
`scripts/release.sh` with `scripts/step.py`. A user that stores protocol data runs the steps from
the release its data is at to the one it pins, in order.

| `kind`      | What the step does to stored data                                              |
| ----------- | ------------------------------------------------------------------------------ |
| `empty`     | nothing                                                                        |
| `recompose` | compose each checked pair again; same export bytes, same verdict               |
| `reencode`  | write every stored object again, keep the old ones, and a table old CID -> new CID |

`changes` is what the release changed in its vectors. For a reencode, `hand_written` names the
lists whose objects have no kept source to translate again. Their conversion is the WebAssembly
package's `migrate(from, bytes, mappings)`, where `mappings.objects` is the complete old CID to
new CID table and `mappings.languages` maps old language CIDs to their new `language` objects.
`migrate` rewrites unsigned objects and their links; it refuses an unknown old language and any
signed object whose covered fields would change. Keep refused signed objects under their old
hashes as historical evidence, then re-run and re-sign supported work. The caller supplies the
mappings; `migrate` does not prove that the target language is semantically equivalent to the old
one. The `old -> new` and refusal vectors go in `<from>-<to>/`, and `js/test/migrate.test.js` runs
them through it.

So a user runs a step with one handler per kind, and the release it pins does the work:

| `kind`      | The user's handler                                                                 |
| ----------- | ---------------------------------------------------------------------------------- |
| `empty`     | moves its stored release on                                                        |
| `recompose` | runs the release's `cronch-compose` on every checked pair                          |
| `reencode`  | runs the release's translators on kept sources, and `migrate` on every other object |

`0.15.7-0.16.0` is a reencode. Its conversion needs the caller's language and object mappings;
signed evidence whose references change stays at its old hash.
