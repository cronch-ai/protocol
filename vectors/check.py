#!/usr/bin/env python3
"""An independent checker for the conformance vectors.

Implements spec/core.md from the specification alone, using only the Python standard library and
sharing no code with the reference implementation: a strict decoder for the encoding profile
(Section 2), validation of objects and messages (Sections 3 to 6), headers and content hashes, and
the inclusion/v1 extension (spec/inclusion-v1.md). Every vector in this directory is checked against it.

Usage: python3 vectors/check.py [VECTORS_DIR]
"""

import hashlib
import json
import pathlib
import re
import sys

MAX_DEPTH = 16


class Invalid(Exception):
    """The bytes are not a valid item, object or message."""


class UnsupportedVersion(Invalid):
    """An envelope of a protocol version other than 1."""


# --- The encoding profile (Section 2)


def read_head(b, p):
    if p >= len(b):
        raise Invalid("truncated")
    major, info = b[p] >> 5, b[p] & 0x1F
    if info < 24:
        return major, info, p + 1
    if info > 27:
        raise Invalid("reserved or indefinite length")
    width = {24: 1, 25: 2, 26: 4, 27: 8}[info]
    if p + 1 + width > len(b):
        raise Invalid("truncated")
    n = int.from_bytes(b[p + 1 : p + 1 + width], "big")
    if n < {1: 24, 2: 0x100, 4: 0x10000, 8: 0x100000000}[width]:
        raise Invalid("argument not in its shortest form")
    return major, n, p + 1 + width


def read_item(b, p, depth):
    major, n, p = read_head(b, p)
    if major == 0:
        return n, p
    if major in (2, 3):
        if p + n > len(b):
            raise Invalid("truncated")
        raw = bytes(b[p : p + n])
        if major == 2:
            return raw, p + n
        try:
            # Python's strict UTF-8 codec rejects overlong forms, surrogates and code points
            # above U+10FFFF, as RFC 3629 requires.
            return raw.decode("utf-8"), p + n
        except UnicodeDecodeError:
            raise Invalid("text is not UTF-8") from None
    if major in (4, 5) and depth == 0:
        raise Invalid("nested too deeply")
    if major == 4:
        items = []
        for _ in range(n):
            item, p = read_item(b, p, depth - 1)
            items.append(item)
        return items, p
    if major == 5:
        entries, previous = {}, None
        for _ in range(n):
            start = p
            key_major, _, _ = read_head(b, p)
            if key_major != 3:
                raise Invalid("map key is not text")
            key, p = read_item(b, p, depth - 1)
            encoded_key = bytes(b[start:p])
            if previous is not None and not previous < encoded_key:
                raise Invalid("map keys not in strictly ascending order")
            previous = encoded_key
            entries[key], p = read_item(b, p, depth - 1)
        return entries, p
    raise Invalid("major type outside the profile")


def decode(b):
    value, p = read_item(b, 0, MAX_DEPTH)
    if p != len(b):
        raise Invalid("bytes after the item")
    return value


def head(major, n):
    if n < 24:
        return bytes([major << 5 | n])
    for info, width in ((24, 1), (25, 2), (26, 4), (27, 8)):
        if n < 1 << (8 * width):
            return bytes([major << 5 | info]) + n.to_bytes(width, "big")
    raise ValueError("argument too large")


def encode(v):
    if isinstance(v, bool):
        raise ValueError("booleans are outside the profile")
    if isinstance(v, int):
        return head(0, v)
    if isinstance(v, bytes):
        return head(2, len(v)) + v
    if isinstance(v, str):
        raw = v.encode("utf-8")
        return head(3, len(raw)) + raw
    if isinstance(v, list):
        return head(4, len(v)) + b"".join(encode(x) for x in v)
    if isinstance(v, dict):
        pairs = sorted((encode(k), encode(x)) for k, x in v.items())
        return head(5, len(v)) + b"".join(k + x for k, x in pairs)
    raise ValueError(f"cannot encode {type(v)}")


# --- Hashes (Section 3)


def multihash(data):
    return b"\x12\x20" + hashlib.sha256(data).digest()


def text_form(h):
    return "sha256:" + h[2:].hex()


def check_hash(v):
    if not (isinstance(v, bytes) and len(v) == 34 and v[:2] == b"\x12\x20"):
        raise Invalid("not a SHA2-256 multihash")


def check_hash_set(v):
    if not isinstance(v, list):
        raise Invalid("expected an array of hashes")
    for h in v:
        check_hash(h)
    if any(not a < b for a, b in zip(v, v[1:])):
        raise Invalid("hashes not in strictly ascending order")


# --- Objects (Section 4) and messages (Sections 5 and 6)


def fields(m, kind, required, optional=()):
    if not isinstance(m, dict) or m.get("type") != kind:
        raise Invalid(f"not a {kind}")
    keys = set(m) - {"type"}
    if not set(required) <= keys:
        raise Invalid(f"{kind} without a required key")
    if not keys <= set(required) | set(optional):
        raise Invalid(f"{kind} with an undefined key")


def check_bytes(v):
    if not isinstance(v, bytes):
        raise Invalid("expected a byte string")


def check_spec_lang(v):
    if not isinstance(v, str) or v == "":
        raise Invalid("spec_lang is not non-empty text")


def check_goal(m):
    fields(m, "goal", ("spec_lang", "spec", "context"))
    check_spec_lang(m["spec_lang"])
    check_bytes(m["spec"])
    check_hash_set(m["context"])


def check_construction(m):
    fields(m, "construction", ("goal", "term", "holes", "deps"))
    check_hash(m["goal"])
    check_bytes(m["term"])
    if not isinstance(m["holes"], list):
        raise Invalid("holes is not an array")
    for hole in m["holes"]:
        check_goal(hole)
    hashes = [multihash(encode(header(hole))) for hole in m["holes"]]
    if any(not a < b for a, b in zip(hashes, hashes[1:])):
        raise Invalid("holes not in strictly ascending order of content hash")
    check_hash_set(m["deps"])


def check_definition(m):
    fields(m, "definition", ("spec_lang", "body", "context"))
    check_spec_lang(m["spec_lang"])
    check_bytes(m["body"])
    check_hash_set(m["context"])


OBJECTS = {"goal": check_goal, "construction": check_construction, "definition": check_definition}


def check_object(m):
    kind = m.get("type") if isinstance(m, dict) else None
    if kind not in OBJECTS:
        raise Invalid("not an object")
    OBJECTS[kind](m)


NAME = r"[a-z0-9]+(-[a-z0-9]+)*/v[1-9][0-9]*"


def is_namespace(s):
    return isinstance(s, str) and re.fullmatch(NAME, s) is not None


def check_result(m):
    kind = m.get("type") if isinstance(m, dict) else None
    if kind == "not_found":
        fields(m, "not_found", ())
    elif kind == "failure":
        fields(m, "failure", ("reason",), ("detail",))
        reason = m["reason"]
        core = reason in ("unsolved", "unsupported", "refused")
        extension = isinstance(reason, str) and re.fullmatch(NAME + r":[a-z0-9]+(_[a-z0-9]+)*", reason)
        if not (core or extension):
            raise Invalid("not a failure reason")
        if "detail" in m:
            check_bytes(m["detail"])
            if m["detail"] == b"":
                raise Invalid("empty detail")
    else:
        check_object(m)


def check_payload(m):
    kind = m.get("type") if isinstance(m, dict) else None
    if kind == "solve":
        fields(m, "solve", ("goal",))
        check_goal(m["goal"])
    elif kind == "fetch":
        fields(m, "fetch", ("hash",))
        check_hash(m["hash"])
    elif kind == "response":
        fields(m, "response", ("request", "result"))
        check_hash(m["request"])
        check_result(m["result"])
    else:
        check_object(m)


def check_envelope(m):
    if not isinstance(m, dict) or m.get("type") != "envelope":
        raise Invalid("not an envelope")
    # The version first: another version may change every other field.
    version = m.get("version")
    if not isinstance(version, int):
        raise Invalid("version is not an integer")
    if version != 1:
        raise UnsupportedVersion(version)
    fields(m, "envelope", ("version", "nonce", "payload", "ext", "critical"))
    check_bytes(m["nonce"])
    if not 16 <= len(m["nonce"]) <= 64:
        raise Invalid("nonce not 16 to 64 bytes long")
    check_payload(m["payload"])
    ext, critical = m["ext"], m["critical"]
    if not isinstance(ext, dict) or not all(is_namespace(k) for k in ext):
        raise Invalid("ext is not a map of namespaces")
    for data in ext.values():
        check_bytes(data)
    if not isinstance(critical, list) or not all(is_namespace(k) for k in critical):
        raise Invalid("critical is not an array of namespaces")
    if any(k not in ext for k in critical):
        raise Invalid("critical namespace absent from ext")
    encoded = [encode(k) for k in critical]
    if any(not a < b for a, b in zip(encoded, encoded[1:])):
        raise Invalid("critical not in strictly ascending order")


# --- Headers (Section 3.1)


def header(m):
    kind = m["type"]
    if kind == "goal":
        return {**m, "spec": multihash(m["spec"])}
    if kind == "definition":
        return {**m, "body": multihash(m["body"])}
    holes = [multihash(encode(header(h))) for h in m["holes"]]
    return {**m, "term": multihash(m["term"]), "holes": holes}


# --- inclusion/v1 (spec/inclusion-v1.md)


class Unproven(Invalid):
    """A well-formed proof that is invalid for its subject."""


def check_header(m):
    kind = m.get("type") if isinstance(m, dict) else None
    if kind == "goal":
        fields(m, "goal", ("spec_lang", "spec", "context"))
        check_spec_lang(m["spec_lang"])
        check_hash(m["spec"])
        check_hash_set(m["context"])
    elif kind == "construction":
        fields(m, "construction", ("goal", "term", "holes", "deps"))
        for key in ("goal", "term"):
            check_hash(m[key])
        check_hash_set(m["holes"])
        check_hash_set(m["deps"])
    elif kind == "definition":
        fields(m, "definition", ("spec_lang", "body", "context"))
        check_spec_lang(m["spec_lang"])
        check_hash(m["body"])
        check_hash_set(m["context"])
    else:
        raise Invalid("not a header")


# The reference fields of each kind of header, and the kinds of object each admits (Section 3.2).
REFERENCES = {
    "goal": {"context": ("definition", "construction")},
    "construction": {"goal": ("goal",), "holes": ("goal",), "deps": ("construction",)},
    "definition": {"context": ("definition", "construction")},
}


def check_proof(m):
    fields(m, "inclusion_proof", ("path",))
    if not isinstance(m["path"], list):
        raise Invalid("path is not an array")
    for link in m["path"]:
        if not isinstance(link, dict) or set(link) != {"header", "field"}:
            raise Invalid("not a link")
        check_header(link["header"])
        if link["field"] not in REFERENCES[link["header"]["type"]]:
            raise Invalid("not a reference field of the header")


def check_request(m):
    fields(m, "inclusion_request", ("root",))
    check_hash(m["root"])


def proof_root(proof, subject):
    """The root of a well-formed proof for a subject (Section 3.3), or Unproven."""
    headers = [link["header"] for link in proof["path"]] + [header(subject)]
    digests = [multihash(encode(h)) for h in headers]
    for i, link in enumerate(proof["path"]):
        value = link["header"][link["field"]]
        if not (value == digests[i + 1] if link["field"] == "goal" else digests[i + 1] in value):
            raise Unproven(f"link {i} does not refer to the next object")
        if headers[i + 1]["type"] not in REFERENCES[link["header"]["type"]][link["field"]]:
            raise Unproven(f"link {i} refers to a kind its field does not admit")
    return digests[0]


def message_subject(m):
    payload = m["payload"]
    if payload["type"] == "solve":
        return payload["goal"]
    if payload["type"] == "response":
        result = payload["result"]
        return result if result["type"] in OBJECTS else None
    return payload if payload["type"] in OBJECTS else None


def check_inclusion(v):
    """None if the vector is accepted, else the kind of rejection."""
    try:
        data = decode(bytes.fromhex(v["hex"]))
        if v["kind"] == "request":
            check_request(data)
            if text_form(data["root"]) != v["root"]:
                return "root differs"
            return None
        if v["kind"] == "proof":
            check_proof(data)
            subject = decode(bytes.fromhex(v["subject"]))
            check_object(subject)
        else:
            check_envelope(data)
            if "inclusion/v1" not in data["ext"]:
                return None
            ext = decode(data["ext"]["inclusion/v1"])
            if data["payload"]["type"] == "fetch":
                check_request(ext)
                return None
            subject = message_subject(data)
            if subject is None:
                raise Invalid("inclusion/v1 data on a message without a subject")
            data = ext
            check_proof(data)
        root = proof_root(data, subject)
        if "root" in v and text_form(root) != v["root"]:
            raise Unproven("another root")
    except Unproven:
        return "unproven"
    except Invalid:
        return "invalid"
    return None


def run_inclusion(directory):
    failures, vectors = [], json.loads((directory / "inclusion-v1.json").read_text())["vectors"]
    for v in vectors:
        name, result = f"inclusion-v1.json: {v['name']}", check_inclusion(v)
        if not v["valid"]:
            if result != v["error"]:
                failures.append(f"{name}: rejected as {result}, not {v['error']}")
            continue
        if result is not None:
            failures.append(f"{name}: rejected a valid vector ({result})")
            continue
        b = bytes.fromhex(v["hex"])
        if encode(decode(b)) != b:
            failures.append(f"{name}: re-encodes to different bytes")
        if v["kind"] == "message" and text_form(multihash(b)) != v["request_hash"]:
            failures.append(f"{name}: request hash differs")
    return len(vectors), failures


# --- The vectors


def outcome(check, b):
    """None if `b` is accepted, else the kind of rejection."""
    try:
        value = decode(b)
        if check is not None:
            check(value)
    except UnsupportedVersion:
        return "unsupported_version"
    except Invalid:
        return "invalid"
    return None


def run(directory):
    failures = []

    def expect(condition, name, what):
        if not condition:
            failures.append(f"{name}: {what}")

    suites = {"cbor.json": None, "objects.json": check_object, "messages.json": check_envelope}
    total = 0
    for file, check in suites.items():
        for v in json.loads((directory / file).read_text())["vectors"]:
            total += 1
            name, b = f"{file}: {v['name']}", bytes.fromhex(v["hex"])
            result = outcome(check, b)
            if not v["valid"]:
                expect(result is not None, name, "accepted an invalid vector")
                if "error" in v:
                    expect(result == v["error"], name, f"rejected as {result}, not {v['error']}")
                continue
            expect(result is None, name, f"rejected a valid vector ({result})")
            if result is not None:
                continue
            value = decode(b)
            expect(encode(value) == b, name, "re-encodes to different bytes")
            if "header" in v:
                h = encode(header(value))
                expect(h.hex() == v["header"], name, "header differs")
                expect(text_form(multihash(h)) == v["hash"], name, "content hash differs")
            if "request_hash" in v:
                expect(text_form(multihash(b)) == v["request_hash"], name, "request hash differs")
    return total, failures


def main():
    directory = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).parent)
    total, failures = run(directory)
    extension_total, extension_failures = run_inclusion(directory)
    total, failures = total + extension_total, failures + extension_failures
    for failure in failures:
        print(f"FAIL {failure}")
    print(f"{total - len(failures)} of {total} vectors conform")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
