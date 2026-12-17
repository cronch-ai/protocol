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
lists whose objects have no kept source to translate again; their `old -> new` vectors go in
`<from>-<to>/`.

`0.15.7-0.16.0` is a reencode whose hand-written vectors don't exist yet: the languages-as-data
cutover writes them.
