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
package's `migrate(from, bytes)`, which takes an object stored at any earlier release to this one;
their `old -> new` vectors go in `<from>-<to>/`, and `js/test/migrate.test.js` runs them through it.

So a user runs a step with one handler per kind, and the release it pins does the work:

| `kind`      | The user's handler                                                                 |
| ----------- | ---------------------------------------------------------------------------------- |
| `empty`     | moves its stored release on                                                        |
| `recompose` | runs the release's `cronch-compose` on every checked pair                          |
| `reencode`  | runs the release's translators on kept sources, and `migrate` on every other object |

`0.15.7-0.16.0` is a reencode with no conversion yet: `migrate("0.15.7", ...)` throws until the
languages-as-data cutover writes it and its vectors.
