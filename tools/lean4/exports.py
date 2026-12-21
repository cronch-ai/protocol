"""Writes out the exports that vectors/lean4.json gives the SHA-256 of, one file per kernel
composition or definition that forms one, by forming each with vectors/check.py and checking its
SHA-256 against the vector's `export_sha256`. Used by check_vectors.py and check_release.py:
python3 exports.py <dir> writes <dir>/<i>.ndjson and prints `<i>.ndjson <name>` for each."""

import importlib.util, pathlib, sys

here = pathlib.Path(__file__).resolve().parent
vectors = here.parent.parent / "vectors"


def exports():
    """[(vector, export)] for each lean4 vector whose `export_sha256` isn't null."""
    spec = importlib.util.spec_from_file_location("check", vectors / "check.py")
    check = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check)
    return check.lean_vector_exports(vectors)


def write(directory: pathlib.Path):
    """Writes each export to `directory`: [(vector, path)]."""
    out = []
    for i, (v, text) in enumerate(exports()):
        path = directory / f"{i}.ndjson"
        path.write_text(text)
        out.append((v, path))
    return out


if __name__ == "__main__":
    for v, path in write(pathlib.Path(sys.argv[1])):
        print(path.name, v["name"])
