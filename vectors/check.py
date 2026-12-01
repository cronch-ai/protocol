#!/usr/bin/env python3
"""An independent checker for the conformance vectors.

Implements the specifications in spec/ from the text alone, using only the Python standard library
and sharing no code with the reference implementation: a strict decoder for the encoding profile,
validation of objects and messages, headers and content hashes, the extension data, the HTTP
transport's node descriptors, Merkle trees and checkpoints (RFC 9162, C2SP), the rules of the Lean 4 language definition that bytes can show,
Ed25519 (RFC 8032) with the strict verification signed/v1 requires, and ChaCha20-Poly1305
(RFC 8439).
Every vector in this directory is checked against it.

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


# --- The encoding profile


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


# --- Hashes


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


# --- Objects and messages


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


EXTENSION_NAME = NAME + r":[a-z0-9]+(_[a-z0-9]+)*"


def is_namespace(s):
    return isinstance(s, str) and re.fullmatch(NAME, s) is not None


def is_extension_name(s):
    """A failure reason, call or result that an extension defines (Sections 5.3 and 6.5)."""
    return isinstance(s, str) and re.fullmatch(EXTENSION_NAME, s) is not None


def check_result(m):
    kind = m.get("type") if isinstance(m, dict) else None
    if kind == "not_found":
        fields(m, "not_found", ())
    elif kind == "failure":
        fields(m, "failure", ("reason",), ("detail",))
        reason = m["reason"]
        core = reason in ("unsolved", "unsupported", "refused")
        if not (core or is_extension_name(reason)):
            raise Invalid("not a failure reason")
        if "detail" in m:
            check_bytes(m["detail"])
            if m["detail"] == b"":
                raise Invalid("empty detail")
    elif not is_extension_name(kind):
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
    elif not is_extension_name(kind):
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
    fields(m, "envelope", ("version", "nonce", "payload", "ext", "required"))
    check_bytes(m["nonce"])
    if not 16 <= len(m["nonce"]) <= 64:
        raise Invalid("nonce not 16 to 64 bytes long")
    check_payload(m["payload"])
    if not isinstance(m["ext"], dict) or not all(is_namespace(k) for k in m["ext"]):
        raise Invalid("ext is not a map of namespaces")
    for data in m["ext"].values():
        check_bytes(data)
    check_requirements(m["required"])
    if any(is_namespace(r) and r not in m["ext"] for r in m["required"]):
        raise Invalid("a required namespace not in ext")


def check_requirements(items):
    """A list of requirements, strictly ascending in the order of their encodings (Section 5.2)."""
    if not isinstance(items, list):
        raise Invalid("not a list of requirements")
    if not all(is_namespace(r) or is_extension_name(r) for r in items):
        raise Invalid("a requirement neither a namespace nor an extension name")
    encoded = [encode(r) for r in items]
    if any(not a < b for a, b in zip(encoded, encoded[1:])):
        raise Invalid("requirements not in strictly ascending order")
    return items


def not_understood(failure):
    """The requirements an `unsupported` failure lists (Section 5.3)."""
    if "detail" not in failure:
        return []
    items = check_requirements(decode(failure["detail"]))
    if not items:
        raise Invalid("an empty unsupported detail")
    return items


def extension_data(envelope, namespace):
    """The data of the extension `namespace`, or None if it is absent."""
    return envelope["ext"].get(namespace)


def with_extension_data(envelope, namespace, data):
    """The envelope with the data of `namespace` replaced."""
    return {**envelope, "ext": {**envelope["ext"], namespace: data}}


# --- Headers


def header(m):
    kind = m["type"]
    if kind == "goal":
        return {**m, "spec": multihash(m["spec"])}
    if kind == "definition":
        return {**m, "body": multihash(m["body"])}
    holes = [multihash(encode(header(h))) for h in m["holes"]]
    return {**m, "term": multihash(m["term"]), "holes": holes}


# --- deadline/v1


def check_deadline_data(data):
    """The timeout of valid deadline/v1 data."""
    m = decode(data)
    if not isinstance(m, dict) or set(m) != {"timeout_ms"}:
        raise Invalid("not a map of exactly timeout_ms")
    timeout = m["timeout_ms"]
    if not isinstance(timeout, int) or timeout < 1:
        raise Invalid("timeout_ms is not a positive integer")
    return timeout


# --- budget/v1

BUDGET_REASONS = {"budget/v1:exhausted"}


def check_amounts(m):
    if not isinstance(m, dict) or not m:
        raise Invalid("amounts are not a non-empty map")
    for unit, amount in m.items():
        if not is_extension_name(unit):
            raise Invalid("not a unit")
        if not isinstance(amount, int):
            raise Invalid("an amount that is not an integer")
    return m


def check_budget_data(envelope):
    m = decode(extension_data(envelope, "budget/v1"))
    if not isinstance(m, dict) or set(m) != {"limits"}:
        raise Invalid("not a map of exactly limits")
    limits = check_amounts(m["limits"])
    return limits, [u for u in limits if u in envelope["required"]]


def check_budget_failure(envelope):
    result = envelope["payload"]["result"]
    if "detail" not in result:
        raise Invalid("a budget/v1 failure without a detail")
    m = decode(result["detail"])
    if not isinstance(m, dict):
        raise Invalid("detail is not a map")
    if not {"unit"} <= set(m) <= {"unit", "spent"} or not is_extension_name(m["unit"]):
        raise Invalid("not an exhausted detail")
    if "spent" in m:
        check_amounts(m["spent"])


def check_budget(v):
    try:
        envelope = decode(bytes.fromhex(v["hex"]))
        check_envelope(envelope)
    except Invalid:
        return "not a valid envelope"
    try:
        if v["kind"] == "call":
            limits, required = check_budget_data(envelope)
            if limits != v.get("limits") or set(required) != set(v.get("required_units")):
                return "limits differ"
        else:
            payload = envelope["payload"]
            if payload["type"] != "response" or payload["result"]["reason"] not in BUDGET_REASONS:
                return "not a budget/v1 failure"
            check_budget_failure(envelope)
    except Invalid:
        return "invalid"
    return None


def run_budget(directory):
    failures, vectors = [], json.loads((directory / "budget-v1.json").read_text())["vectors"]
    for v in vectors:
        name, result = f"budget-v1.json: {v['name']}", check_budget(v)
        if not v["valid"]:
            if result != v["error"]:
                failures.append(f"{name}: outcome {result}, not {v['error']}")
            continue
        if result is not None:
            failures.append(f"{name}: rejected a valid vector ({result})")
            continue
        envelope = decode(bytes.fromhex(v["hex"]))
        data = (
            extension_data(envelope, "budget/v1")
            if v["kind"] == "call"
            else envelope["payload"]["result"]["detail"]
        )
        if encode(decode(data)) != data:
            failures.append(f"{name}: data re-encodes to different bytes")
        if v["kind"] == "failure" and envelope["payload"]["result"]["reason"] != v["reason"]:
            failures.append(f"{name}: reason differs")
    return len(vectors), failures


# --- reuse/v1


def reuse_part(envelope):
    payload = envelope["payload"]
    part = payload["result"] if payload["type"] == "response" else payload
    kind = part.get("type")
    return part if isinstance(kind, str) and kind.startswith("reuse/v1:") else None


def check_reuse_message(envelope):
    part = reuse_part(envelope)
    if part is None:
        return
    if part["type"] == "reuse/v1:lookup":
        fields(part, "reuse/v1:lookup", ("identity",))
        check_hash(part["identity"])
    elif part["type"] == "reuse/v1:matches":
        fields(part, "reuse/v1:matches", ("constructions",))
        check_hash_set(part["constructions"])
    else:
        raise Invalid("a reuse/v1 call or result that reuse-v1.md does not define")


def reuse_accepts(request, response):
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(request)):
        return False
    is_lookup = request["payload"].get("type") == "reuse/v1:lookup"
    kind = payload["result"]["type"]
    if kind == "failure":
        return True
    if kind == "reuse/v1:matches":
        return is_lookup
    if is_lookup:
        return False  # An extension call permits no other core result.
    return kind in OBJECTS or kind == "not_found"


def run_reuse(directory):
    failures, vectors = [], json.loads((directory / "reuse-v1.json").read_text())["vectors"]
    for v in vectors:
        name, b = f"reuse-v1.json: {v['name']}", bytes.fromhex(v["hex"])
        try:
            envelope = decode(b)
            check_envelope(envelope)
        except Invalid:
            failures.append(f"{name}: not a valid envelope")
            continue
        result = None
        try:
            check_reuse_message(envelope)
            if v["kind"] == "exchange":
                request = decode(bytes.fromhex(v["request"]))
                check_envelope(request)
                if not reuse_accepts(request, envelope):
                    result = "mismatch"
        except Invalid:
            result = "invalid"
        if not v["valid"]:
            if result != v["error"]:
                failures.append(f"{name}: outcome {result}, not {v['error']}")
            continue
        if result is not None:
            failures.append(f"{name}: rejected a valid vector ({result})")
            continue
        if v["kind"] != "message":
            continue
        if encode(envelope) != b:
            failures.append(f"{name}: re-encodes to different bytes")
        if text_form(multihash(b)) != v["request_hash"]:
            failures.append(f"{name}: request hash differs")
        part = reuse_part(envelope)
        if "identity" in v and text_form(part["identity"]) != v["identity"]:
            failures.append(f"{name}: identity differs")
        if "constructions" in v and [text_form(h) for h in part["constructions"]] != v["constructions"]:
            failures.append(f"{name}: constructions differ")
    return len(vectors), failures


# --- jobs/v1


def check_job_id(v):
    if not (isinstance(v, bytes) and 16 <= len(v) <= 64):
        raise Invalid("a job id not 16 to 64 bytes long")


def jobs_part(envelope):
    payload = envelope["payload"]
    part = payload["result"] if payload["type"] == "response" else payload
    kind = part.get("type")
    return part if isinstance(kind, str) and kind.startswith("jobs/v1:") else None


def jobs_offered(envelope):
    if extension_data(envelope, "jobs/v1") is None:
        return False
    if decode(extension_data(envelope, "jobs/v1")) != {}:
        raise Invalid("jobs/v1 data that is not an empty map")
    return envelope["payload"]["type"] == "solve"


def check_jobs_message(envelope):
    jobs_offered(envelope)
    payload = envelope["payload"]
    if payload["type"] == "response":
        result = payload["result"]
        if result["type"] == "failure" and result["reason"] == "jobs/v1:unknown_job":
            if "detail" in result:
                raise Invalid("jobs/v1:unknown_job with a detail")
    part = jobs_part(envelope)
    if part is None:
        return
    kind = part["type"]
    if kind == "jobs/v1:job":
        fields(part, kind, ("id",))
        check_job_id(part["id"])
    elif kind in ("jobs/v1:poll", "jobs/v1:cancel"):
        fields(part, kind, ("job",))
        check_job_id(part["job"])
    elif kind == "jobs/v1:status":
        fields(part, kind, ("state",), ("head", "failure"))
        keys = set(part) - {"type", "state"}
        if (part["state"], keys) not in (
            ("running", set()),
            ("running", {"head"}),
            ("done", {"head"}),
            ("done", {"failure"}),
        ):
            raise Invalid("not a job's state")
        if "head" in part:
            check_hash(part["head"])
        if "failure" in part:
            if not isinstance(part["failure"], dict) or part["failure"].get("type") != "failure":
                raise Invalid("a failure that is not a failure")
            check_result(part["failure"])
    else:
        raise Invalid("a jobs/v1 call or result that jobs-v1.md does not define")


def jobs_accepts(request, response):
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(request)):
        return False
    kind = request["payload"]["type"]
    result = payload["result"]["type"]
    if result == "failure":
        return True
    if kind in ("jobs/v1:poll", "jobs/v1:cancel"):
        return result == "jobs/v1:status"
    if result == "jobs/v1:job":
        return jobs_offered(request)
    if kind == "solve":
        return result == "construction"
    return False


def run_jobs(directory):
    failures, vectors = [], json.loads((directory / "jobs-v1.json").read_text())["vectors"]
    for v in vectors:
        name, b = f"jobs-v1.json: {v['name']}", bytes.fromhex(v["hex"])
        try:
            envelope = decode(b)
            check_envelope(envelope)
        except Invalid:
            failures.append(f"{name}: not a valid envelope")
            continue
        result = None
        try:
            check_jobs_message(envelope)
            if v["kind"] == "exchange":
                request = decode(bytes.fromhex(v["request"]))
                check_envelope(request)
                if not jobs_accepts(request, envelope):
                    result = "mismatch"
        except Invalid:
            result = "invalid"
        if not v["valid"]:
            if result != v["error"]:
                failures.append(f"{name}: outcome {result}, not {v['error']}")
            continue
        if result is not None:
            failures.append(f"{name}: rejected a valid vector ({result})")
            continue
        if v["kind"] == "message":
            if encode(envelope) != b:
                failures.append(f"{name}: re-encodes to different bytes")
            if text_form(multihash(b)) != v["request_hash"]:
                failures.append(f"{name}: request hash differs")
    return len(vectors), failures


# --- revocation/v1

REVOCATION_PREFIX = b"cronch/revocation/v1\x00"
REVOCATION_CALLS = {
    "revocation/v1:latest": (),
    "revocation/v1:entries": ("start", "end"),
    "revocation/v1:inclusion": ("index", "size"),
    "revocation/v1:consistency": ("first", "second"),
}
REVOCATION_RESULTS = {
    "revocation/v1:checkpoint": ("checkpoint",),
    "revocation/v1:entries": ("entries",),
    "revocation/v1:inclusion": ("entry", "proof"),
    "revocation/v1:consistency": ("proof",),
}


def valid_revocation(b):
    """The revocation that the entry `b` is, if it is a valid one (Section 3.3), else None."""
    try:
        m = decode(b)
        fields(m, "revocation", ("revoked", "reason", "issuer", "signature"), ("grounds",))
        check_hash(m["revoked"])
        reason = m["reason"]
        if not (isinstance(reason, str) and 1 <= len(reason.encode("utf-8")) <= 1024):
            return None
        if "grounds" in m:
            g = m["grounds"]
            if not (isinstance(g, dict) and set(g) == {"name", "evidence"}):
                return None
            if not is_extension_name(g["name"]) or not isinstance(g["evidence"], list):
                return None
            if not g["evidence"]:
                return None
            for h in g["evidence"]:
                check_hash(h)
        for field, size in (("issuer", 32), ("signature", 64)):
            if not (isinstance(m[field], bytes) and len(m[field]) == size):
                return None
    except Invalid:
        return None
    if encode(m) != b:
        return None
    unsigned = {k: v for k, v in m.items() if k != "signature"}
    if not ed25519_verify_strict(m["issuer"], REVOCATION_PREFIX + encode(unsigned), m["signature"]):
        return None
    return m


def mth(leaves):
    """The Merkle Tree Hash of RFC 9162, Section 2.1.1."""
    if not leaves:
        return hashlib.sha256(b"").digest()
    if len(leaves) == 1:
        return hashlib.sha256(b"\x00" + leaves[0]).digest()
    k = 1 << ((len(leaves) - 1).bit_length() - 1)
    return hashlib.sha256(b"\x01" + mth(leaves[:k]) + mth(leaves[k:])).digest()


def merkle_path(m, leaves):
    """PATH(m, D[n]) of RFC 9162, Section 2.1.3.1."""
    if len(leaves) <= 1:
        return []
    k = 1 << ((len(leaves) - 1).bit_length() - 1)
    if m < k:
        return merkle_path(m, leaves[:k]) + [mth(leaves[k:])]
    return merkle_path(m - k, leaves[k:]) + [mth(leaves[:k])]


def merkle_subproof(m, leaves, b):
    """SUBPROOF(m, D[n], b) of RFC 9162, Section 2.1.4.1."""
    n = len(leaves)
    if m == n:
        return [] if b else [mth(leaves)]
    k = 1 << ((n - 1).bit_length() - 1)
    if m <= k:
        return merkle_subproof(m, leaves[:k], b) + [mth(leaves[k:])]
    return merkle_subproof(m - k, leaves[k:], False) + [mth(leaves[:k])]


def node(left, right):
    return hashlib.sha256(b"\x01" + left + right).digest()


def verify_inclusion(entry, index, size, proof, root):
    """RFC 9162, Section 2.1.3.2."""
    if index >= size:
        return False
    fn, sn, r = index, size - 1, hashlib.sha256(b"\x00" + entry).digest()
    for p in proof:
        if sn == 0:
            return False
        if fn & 1 or fn == sn:
            r = node(p, r)
            while not fn & 1 and fn != 0:
                fn, sn = fn >> 1, sn >> 1
        else:
            r = node(r, p)
        fn, sn = fn >> 1, sn >> 1
    return sn == 0 and r == root


def verify_consistency(first, second, proof, first_root, second_root):
    """RFC 9162, Section 2.1.4.2, with the empty proofs of Section 5.2 of revocation-v1.md."""
    if first > second:
        return False
    if first == second:
        return proof == [] and first_root == second_root
    if first == 0:
        return proof == [] and first_root == hashlib.sha256(b"").digest()
    if not proof:
        return False
    path = ([first_root] if first & (first - 1) == 0 else []) + list(proof)
    fn, sn = first - 1, second - 1
    while fn & 1:
        fn, sn = fn >> 1, sn >> 1
    fr = sr = path[0]
    for c in path[1:]:
        if sn == 0:
            return False
        if fn & 1 or fn == sn:
            fr, sr = node(c, fr), node(c, sr)
            while not fn & 1 and fn != 0:
                fn, sn = fn >> 1, sn >> 1
        else:
            sr = node(sr, c)
        fn, sn = fn >> 1, sn >> 1
    return fr == first_root and sr == second_root and sn == 0


def std_b64decode(text):
    """Standard base64 with padding (RFC 4648, Section 4), in its one encoding, or None."""
    import base64
    import binascii

    try:
        raw = base64.b64decode(text, validate=True)
    except (binascii.Error, ValueError):
        return None
    return raw if base64.b64encode(raw).decode() == text else None


def note_parts(note):
    """The text and signature lines (name, key ID, signature) of a well-formed signed note."""
    if "\n\n" not in note or not note.endswith("\n"):
        return None
    cut = note.index("\n\n") + 1
    text, lines = note[:cut], note[cut + 1 : -1].split("\n")
    signatures = []
    for line in lines:
        if not line.startswith("— ") or line.count(" ") != 2:
            return None
        _, name, b64 = line.split(" ")
        raw = std_b64decode(b64)
        if not name or "+" in name or raw is None or len(raw) < 5:
            return None
        signatures.append((name, raw[:4], raw[4:]))
    return text, signatures


def parse_checkpoint(text):
    """(origin, size, root) of a checkpoint's text with no extension lines, or None."""
    lines = text.split("\n")
    if len(lines) != 4 or lines[3] != "" or not lines[0]:
        return None
    origin, size, root = lines[:3]
    if not re.fullmatch(r"0|[1-9][0-9]*", size):
        return None
    root = std_b64decode(root)
    if root is None or len(root) != 32:
        return None
    return origin, int(size), root


def verify_checkpoint(note, origin, key):
    parts = note_parts(note)
    if parts is None:
        return None
    text, signatures = parts
    checkpoint = parse_checkpoint(text)
    if checkpoint is None or checkpoint[0] != origin:
        return None
    key_id = hashlib.sha256(origin.encode() + b"\n\x01" + key).digest()[:4]
    for name, kid, signature in signatures:
        if name == origin and kid == key_id and len(signature) == 64:
            if ed25519_verify_strict(key, text.encode(), signature):
                return checkpoint
    return None


REFERENCE_FIELDS = {"goal": ("context",), "definition": ("context",),
                    "construction": ("goal", "holes", "deps")}


def references(h):
    refs = []
    for field in REFERENCE_FIELDS[h["type"]]:
        refs += h[field] if isinstance(h[field], list) else [h[field]]
    return refs


def tainted(objects, revoked):
    """The content hashes, in order, of the objects whose reference closure meets `revoked`."""
    headers = {content_hash(o): header(o) for o in objects}
    out = []
    for o in objects:
        seen, pending = set(), [content_hash(o)]
        while pending:
            h = pending.pop()
            if h in seen:
                continue
            seen.add(h)
            if h in headers:
                pending += references(headers[h])
        if seen & revoked:
            out.append(content_hash(o))
    return out


def check_uint(v):
    if not isinstance(v, int) or isinstance(v, bool):
        raise Invalid("not a uint")


def check_digests(proof):
    if not isinstance(proof, list) or not all(isinstance(d, bytes) and len(d) == 32 for d in proof):
        raise Invalid("not a list of 32-byte digests")
    return proof


def check_revocation_data(data):
    m = decode(data)
    if not isinstance(m, dict) or not set(m) <= {"checkpoints", "evidence"}:
        raise Invalid("not revocation/v1 data")
    notes = m.get("checkpoints", [])
    if "checkpoints" in m:
        if not isinstance(notes, list) or not notes or not all(isinstance(n, str) for n in notes):
            raise Invalid("not a list of checkpoints")
        encoded = [encode(n) for n in notes]
        if any(not a < b for a, b in zip(encoded, encoded[1:])):
            raise Invalid("checkpoints not in strictly ascending order")
    by_origin = {}
    for n in notes:
        parts = note_parts(n)
        checkpoint = parse_checkpoint(parts[0]) if parts else None
        if checkpoint is None or checkpoint[0] in by_origin:
            raise Invalid("a malformed checkpoint, or two of one log")
        by_origin[checkpoint[0]] = checkpoint
    if "evidence" in m:
        evidence = m["evidence"]
        if not isinstance(evidence, list) or not evidence:
            raise Invalid("not a list of evidence")
        for e in evidence:
            if not isinstance(e, dict) or set(e) != {"log", "index", "size", "entry", "proof"}:
                raise Invalid("not evidence")
            if not isinstance(e["log"], str):
                raise Invalid("a log that is not text")
            check_uint(e["index"])
            check_uint(e["size"])
            check_bytes(e["entry"])
            check_digests(e["proof"])
            checkpoint = by_origin.get(e["log"])
            if checkpoint is None or checkpoint[1] != e["size"]:
                raise Invalid("evidence without its checkpoint")
            if not verify_inclusion(e["entry"], e["index"], e["size"], e["proof"], checkpoint[2]):
                raise Invalid("evidence whose inclusion proof does not verify")
        keys = [(e["log"].encode(), e["index"]) for e in evidence]
        if any(not a < b for a, b in zip(keys, keys[1:])):
            raise Invalid("evidence not strictly ordered by log, then index")


def revocation_part(envelope):
    payload = envelope["payload"]
    part = payload["result"] if payload["type"] == "response" else payload
    kind = part.get("type")
    return part if isinstance(kind, str) and kind.startswith("revocation/v1:") else None


def check_revocation_message(envelope):
    data = extension_data(envelope, "revocation/v1")
    if data is not None:
        if any(r == "revocation/v1" or r.startswith("revocation/v1:") for r in envelope["required"]):
            raise Invalid("revocation/v1 in required")
        check_revocation_data(data)
    payload = envelope["payload"]
    if payload["type"] == "response":
        result = payload["result"]
        if result["type"] == "failure" and "detail" in result:
            if result["reason"] in ("revocation/v1:unknown_log", "revocation/v1:out_of_range"):
                raise Invalid("a revocation/v1 failure with a detail")
    part = revocation_part(envelope)
    if part is None:
        return
    kind = part["type"]
    if payload["type"] == "response":
        if kind not in REVOCATION_RESULTS:
            raise Invalid("a revocation/v1 result that revocation-v1.md does not define")
        fields(part, kind, REVOCATION_RESULTS[kind])
        if kind == "revocation/v1:checkpoint" and not isinstance(part["checkpoint"], str):
            raise Invalid("a checkpoint that is not text")
        if kind == "revocation/v1:entries":
            if not isinstance(part["entries"], list):
                raise Invalid("entries that are not a list")
            for e in part["entries"]:
                check_bytes(e)
        if kind == "revocation/v1:inclusion":
            check_bytes(part["entry"])
        if "proof" in part:
            check_digests(part["proof"])
        return
    if kind not in REVOCATION_CALLS:
        raise Invalid("a revocation/v1 call that revocation-v1.md does not define")
    fields(part, kind, ("log",) + REVOCATION_CALLS[kind])
    if not isinstance(part["log"], str):
        raise Invalid("a log that is not text")
    for k in REVOCATION_CALLS[kind]:
        check_uint(part[k])
    if kind == "revocation/v1:entries" and not part["end"] > part["start"]:
        raise Invalid("an end not after the start")
    if kind == "revocation/v1:inclusion" and not part["index"] < part["size"]:
        raise Invalid("an index not less than the size")
    if kind == "revocation/v1:consistency" and not part["first"] <= part["second"]:
        raise Invalid("a first more than the second")


def revocation_accepts(request, response):
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(request)):
        return False
    call, result = request["payload"]["type"], payload["result"]["type"]
    if result == "failure":
        return True
    if call in REVOCATION_CALLS:
        return result == ("revocation/v1:checkpoint" if call == "revocation/v1:latest" else call)
    if call == "solve":
        return result == "construction"
    if call == "fetch":
        return result in OBJECTS or result == "not_found"
    return False


def run_revocation(directory):
    failures = []
    vectors = json.loads((directory / "revocation-v1.json").read_text())["vectors"]
    for v in vectors:
        name, kind = f"revocation-v1.json: {v['name']}", v["kind"]
        h = lambda key: bytes.fromhex(v[key])  # noqa: E731
        hs = lambda items: [bytes.fromhex(x) for x in items]  # noqa: E731
        if kind == "revocation":
            got = valid_revocation(h("hex"))
            if (got is not None) != v["valid"]:
                failures.append(f"{name}: valid is {got is not None}")
            elif got is not None:
                unsigned = {k: x for k, x in got.items() if k != "signature"}
                if REVOCATION_PREFIX + encode(unsigned) != h("signed_bytes"):
                    failures.append(f"{name}: signed bytes differ")
                if text_form(got["revoked"]) != v["revoked"] or got["issuer"] != h("issuer"):
                    failures.append(f"{name}: revoked or issuer differs")
        elif kind == "log":
            leaves = hs(v["entries"])
            roots = hs(v["roots"])
            ok = [valid_revocation(e) is not None for e in leaves]
            if ok != v["valid_entries"]:
                failures.append(f"{name}: valid entries differ")
            if [mth(leaves[:k]) for k in range(len(leaves) + 1)] != roots:
                failures.append(f"{name}: root hashes differ")
            for p in v["inclusion"]:
                i, n, proof = p["index"], p["size"], hs(p["proof"])
                if merkle_path(i, leaves[:n]) != proof:
                    failures.append(f"{name}: inclusion proof {i} in {n} differs")
                if not verify_inclusion(leaves[i], i, n, proof, roots[n]):
                    failures.append(f"{name}: inclusion proof {i} in {n} does not verify")
            for p in v["consistency"]:
                m, n, proof = p["first"], p["second"], hs(p["proof"])
                expected = [] if m == 0 else merkle_subproof(m, leaves[:n], True)
                if expected != proof:
                    failures.append(f"{name}: consistency proof {m} to {n} differs")
                if not verify_consistency(m, n, proof, roots[m], roots[n]):
                    failures.append(f"{name}: consistency proof {m} to {n} does not verify")
        elif kind == "inclusion":
            if verify_inclusion(h("entry"), v["index"], v["size"], hs(v["proof"]), h("root")):
                failures.append(f"{name}: verified")
        elif kind == "consistency":
            args = (v["first"], v["second"], hs(v["proof"]), h("first_root"), h("second_root"))
            if verify_consistency(*args):
                failures.append(f"{name}: verified")
        elif kind == "checkpoint":
            got = verify_checkpoint(v["note"], v["origin"], h("key"))
            if (got is not None) != v["valid"]:
                failures.append(f"{name}: valid is {got is not None}")
            elif got is not None and (got[1], got[2]) != (v["size"], h("root")):
                failures.append(f"{name}: size or root differs")
        elif kind == "taint":
            objects = [decode(o) for o in hs(v["objects"])]
            revoked = {b"\x12\x20" + bytes.fromhex(r.removeprefix("sha256:")) for r in v["revoked"]}
            got = [text_form(x) for x in tainted(objects, revoked)]
            if got != v["tainted"]:
                failures.append(f"{name}: tainted {got}")
        elif kind in ("message", "exchange"):
            b = h("hex")
            try:
                envelope = decode(b)
                check_envelope(envelope)
            except Invalid:
                failures.append(f"{name}: not a valid envelope")
                continue
            result = None
            try:
                check_revocation_message(envelope)
                if kind == "exchange":
                    request = decode(h("request"))
                    check_envelope(request)
                    if not revocation_accepts(request, envelope):
                        result = "mismatch"
            except Invalid:
                result = "invalid"
            if not v["valid"]:
                if result != v["error"]:
                    failures.append(f"{name}: outcome {result}, not {v['error']}")
            elif result is not None:
                failures.append(f"{name}: rejected a valid vector ({result})")
            elif kind == "message":
                if encode(envelope) != b:
                    failures.append(f"{name}: re-encodes to different bytes")
                if text_form(multihash(b)) != v["request_hash"]:
                    failures.append(f"{name}: request hash differs")
        else:
            failures.append(f"{name}: unknown kind {kind}")
    return len(vectors), failures


# --- Ed25519 (RFC 8032), after the reference implementation of its Section 6

P = 2**255 - 19
L = 2**252 + 27742317777372353535851937790883648493
D = -121665 * pow(121666, P - 2, P) % P
SQRT_M1 = pow(2, (P - 1) // 4, P)


def sha512_int(data):
    return int.from_bytes(hashlib.sha512(data).digest(), "little")


def point_add(a, b):
    x1, y1, z1, t1 = a
    x2, y2, z2, t2 = b
    pa, pb = (y1 - x1) * (y2 - x2) % P, (y1 + x1) * (y2 + x2) % P
    pc, pd = t1 * 2 * D * t2 % P, z1 * 2 * z2 % P
    e, f, g, h = pb - pa, pd - pc, pd + pc, pb + pa
    return (e * f % P, g * h % P, f * g % P, e * h % P)


def point_mul(n, a):
    q = (0, 1, 1, 0)
    while n > 0:
        if n & 1:
            q = point_add(q, a)
        a = point_add(a, a)
        n >>= 1
    return q


def point_equal(a, b):
    x1, y1, z1, _ = a
    x2, y2, z2, _ = b
    return (x1 * z2 - x2 * z1) % P == 0 and (y1 * z2 - y2 * z1) % P == 0


def recover_x(y, sign):
    if y >= P:
        return None
    x2 = (y * y - 1) * pow(D * y * y + 1, P - 2, P)
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (P + 3) // 8, P)
    if (x * x - x2) % P != 0:
        x = x * SQRT_M1 % P
    if (x * x - x2) % P != 0:
        return None
    if (x & 1) != sign:
        x = P - x
    return x


GY = 4 * pow(5, P - 2, P) % P
G = (recover_x(GY, 0), GY, 1, recover_x(GY, 0) * GY % P)
NEUTRAL = (0, 1, 1, 0)


def point_compress(a):
    x, y, z, _ = a
    zinv = pow(z, P - 2, P)
    x, y = x * zinv % P, y * zinv % P
    return int.to_bytes(y | ((x & 1) << 255), 32, "little")


def point_decompress(s):
    """The point an encoding denotes, or None: RFC 8032, Section 5.1.3, which refuses a
    y-coordinate not less than p and x = 0 with the sign bit set."""
    y = int.from_bytes(s, "little")
    sign = y >> 255
    y &= (1 << 255) - 1
    x = recover_x(y, sign)
    if x is None:
        return None
    return (x, y, 1, x * y % P)


def ed25519_public_key(secret):
    h = hashlib.sha512(secret).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return point_compress(point_mul(a, G))


def ed25519_sign(secret, message):
    h = hashlib.sha512(secret).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    public = point_compress(point_mul(a, G))
    r = sha512_int(h[32:] + message) % L
    big_r = point_compress(point_mul(r, G))
    k = sha512_int(big_r + public + message) % L
    return big_r + int.to_bytes((r + k * a) % L, 32, "little")


def ed25519_verify_strict(public, message, signature):
    """Strict verification, as signed/v1 requires: canonical encodings, no small-order points."""
    a = point_decompress(public)
    r = point_decompress(signature[:32])
    if a is None or r is None:
        return False
    s = int.from_bytes(signature[32:], "little")
    if s >= L:
        return False
    if point_equal(point_mul(8, a), NEUTRAL) or point_equal(point_mul(8, r), NEUTRAL):
        return False
    k = sha512_int(signature[:32] + public + message) % L
    return point_equal(point_mul(s, G), point_add(r, point_mul(k, a)))


# --- signed/v1

SIGNED_PREFIX = b"cronch/signed/v1\x00"


class BadSignature(Exception):
    """A signed/v1 signature that does not verify."""


SIGNED_FIELDS = {"key", "audience", "signature"}


class WrongAudience(Exception):
    """signed/v1 data that names an audience other than the receiver."""


def check_signed_data(data):
    """The map of valid signed/v1 data."""
    m = decode(data)
    if not isinstance(m, dict) or not {"key", "signature"} <= set(m) <= SIGNED_FIELDS:
        raise Invalid("not a map of key, an optional audience, and signature")
    for field, size in (("key", 32), ("audience", 32), ("signature", 64)):
        if field in m and not (isinstance(m[field], bytes) and len(m[field]) == size):
            raise Invalid(f"{field} is not {size} bytes")
    return m


def signed_bytes(envelope):
    """The prefix, then the envelope with signature removed from its signed/v1 data."""
    data = check_signed_data(extension_data(envelope, "signed/v1"))
    data = {k: v for k, v in data.items() if k != "signature"}
    return SIGNED_PREFIX + encode(with_extension_data(envelope, "signed/v1", encode(data)))


def check_signed(envelope, receiver):
    """The signer's key, if the signature verifies, for a receiver with the keys `receiver`."""
    m = check_signed_data(extension_data(envelope, "signed/v1"))
    if not ed25519_verify_strict(m["key"], signed_bytes(envelope), m["signature"]):
        raise BadSignature()
    if "audience" in m and m["audience"] not in receiver:
        raise WrongAudience()
    return m["key"]


def extension_outcome(namespace, check, b):
    """None if the envelope `b` and its `namespace` data are accepted, else why not."""
    try:
        envelope = decode(b)
        check_envelope(envelope)
    except Invalid:
        return "not a valid envelope"
    if extension_data(envelope, namespace) is None:
        return "no extension data"
    try:
        check(envelope)
    except BadSignature:
        return "signature"
    except WrongAudience:
        return "audience"
    except Invalid:
        return "invalid"
    return None


# --- exchange/v1

RULING_PREFIX = b"cronch/exchange/v1/ruling\x00"
MASK32 = 0xFFFFFFFF


def chacha20_block(key, counter, nonce):
    """RFC 8439, Section 2.3."""

    def rotl(v, n):
        return ((v << n) & MASK32) | (v >> (32 - n))

    def quarter(s, a, b, c, d):
        s[a] = (s[a] + s[b]) & MASK32
        s[d] = rotl(s[d] ^ s[a], 16)
        s[c] = (s[c] + s[d]) & MASK32
        s[b] = rotl(s[b] ^ s[c], 12)
        s[a] = (s[a] + s[b]) & MASK32
        s[d] = rotl(s[d] ^ s[a], 8)
        s[c] = (s[c] + s[d]) & MASK32
        s[b] = rotl(s[b] ^ s[c], 7)

    words = lambda b: [int.from_bytes(b[i : i + 4], "little") for i in range(0, len(b), 4)]
    initial = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574, *words(key), counter, *words(nonce)]
    s = list(initial)
    for _ in range(10):
        for a, b, c, d in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)):
            quarter(s, a, b, c, d)
        for a, b, c, d in ((0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
            quarter(s, a, b, c, d)
    return b"".join(((x + y) & MASK32).to_bytes(4, "little") for x, y in zip(s, initial))


def chacha20(key, counter, nonce, data):
    """RFC 8439, Section 2.4."""
    out = bytearray()
    for i in range(0, len(data), 64):
        block = chacha20_block(key, counter + i // 64, nonce)
        out += bytes(x ^ y for x, y in zip(data[i : i + 64], block))
    return bytes(out)


def poly1305(key, message):
    """RFC 8439, Section 2.5."""
    r = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    s, p, acc = int.from_bytes(key[16:], "little"), (1 << 130) - 5, 0
    for i in range(0, len(message), 16):
        acc = (acc + int.from_bytes(message[i : i + 16] + b"\x01", "little")) * r % p
    return ((acc + s) % (1 << 128)).to_bytes(16, "little")


def aead_tag(key, nonce, aad, ciphertext):
    """The tag of AEAD_CHACHA20_POLY1305, RFC 8439, Section 2.8."""
    pad = lambda b: b + bytes(-len(b) % 16)
    lengths = len(aad).to_bytes(8, "little") + len(ciphertext).to_bytes(8, "little")
    return poly1305(chacha20_block(key, 0, nonce)[:32], pad(aad) + pad(ciphertext) + lengths)


def aead_open(key, nonce, aad, sealed):
    """The plaintext of AEAD_CHACHA20_POLY1305, or None if the tag does not verify."""
    ciphertext, tag = sealed[:-16], sealed[-16:]
    if len(sealed) < 16 or aead_tag(key, nonce, aad, ciphertext) != tag:
        return None
    return chacha20(key, 1, nonce, ciphertext)


def exchange_part(envelope):
    payload = envelope["payload"]
    part = payload["result"] if payload["type"] == "response" else payload
    kind = part.get("type")
    return part if isinstance(kind, str) and kind.startswith("exchange/v1:") else None


def check_key(v, size, what):
    if not (isinstance(v, bytes) and len(v) == size):
        raise Invalid(f"{what} is not {size} bytes")


def check_offer(data):
    m = decode(data)
    if not isinstance(m, dict) or not {"price"} <= set(m) <= {"price", "arbiter"}:
        raise Invalid("not a map of price and an optional arbiter")
    price = m["price"]
    if not isinstance(price, dict) or not price:
        raise Invalid("a price that is not a non-empty map")
    if not all(is_extension_name(u) and isinstance(a, int) for u, a in price.items()):
        raise Invalid("a price not of units and amounts")
    if "arbiter" in m:
        check_key(m["arbiter"], 32, "arbiter")
    return m


def check_sealed(part):
    fields(part, "exchange/v1:sealed", ("header", "ciphertext", "lock"), ("pay_to", "proof"))
    h = part["header"]
    fields(h, "construction", ("goal", "term", "holes", "deps"))
    check_hash(h["goal"])
    check_hash(h["term"])
    if h["holes"] != [] or h["deps"] != []:
        raise Invalid("a sealed construction with holes or deps")
    check_bytes(part["ciphertext"])
    if len(part["ciphertext"]) < 16:
        raise Invalid("a ciphertext shorter than its tag")
    check_hash(part["lock"])
    if "pay_to" in part and not (isinstance(part["pay_to"], str) and part["pay_to"]):
        raise Invalid("pay_to is not non-empty text")
    if "proof" in part:
        p = part["proof"]
        if not isinstance(p, dict) or set(p) != {"system", "proof"}:
            raise Invalid("a proof not of system and proof")
        if not (isinstance(p["system"], str) and p["system"]):
            raise Invalid("an empty proof system")
        if not (isinstance(p["proof"], bytes) and p["proof"]):
            raise Invalid("an empty proof")


def check_ruling(part):
    fields(part, "exchange/v1:ruling", ("request", "construction", "verdict", "arbiter", "signature"))
    check_hash(part["request"])
    check_hash(part["construction"])
    if part["verdict"] not in ("valid", "invalid"):
        raise Invalid("a verdict neither valid nor invalid")
    check_key(part["arbiter"], 32, "arbiter")
    check_key(part["signature"], 64, "signature")


def check_exchange_message(envelope):
    required = envelope["required"]
    data = extension_data(envelope, "exchange/v1")
    if data is not None:
        check_offer(data)
        if envelope["payload"]["type"] != "solve":
            raise Invalid("exchange/v1 data on a message that is not a solve")
        if "exchange/v1" not in required or "signed/v1" not in required:
            raise Invalid("an offer that does not require exchange/v1 and signed/v1")
    part = exchange_part(envelope)
    if part is None:
        return
    kind = part["type"]
    if kind == "exchange/v1:sealed" and envelope["payload"]["type"] == "response":
        check_sealed(part)
        if "signed/v1" not in required:
            raise Invalid("a sealed construction that does not require signed/v1")
    elif kind == "exchange/v1:dispute" and envelope["payload"]["type"] != "response":
        fields(part, kind, ("offer", "response", "key"))
        check_bytes(part["offer"])
        check_bytes(part["response"])
        check_key(part["key"], 32, "key")
        if "signed/v1" not in required:
            raise Invalid("a dispute that does not require signed/v1")
    elif kind == "exchange/v1:ruling" and envelope["payload"]["type"] == "response":
        check_ruling(part)
    else:
        raise Invalid("an exchange/v1 call or result that exchange-v1.md does not define")


def sealed_content_hash(sealed):
    return multihash(encode(sealed["header"]))


def open_sealed(sealed, key):
    """The term, or why the opening fails (Section 5)."""
    if len(key) != 32 or multihash(key) != sealed["lock"]:
        return None, "lock"
    term = aead_open(key, bytes(12), sealed_content_hash(sealed), sealed["ciphertext"])
    if term is None:
        return None, "tag"
    if multihash(term) != sealed["header"]["term"]:
        return None, "term"
    return term, None


def ruling_signed_bytes(ruling):
    return RULING_PREFIX + encode({k: v for k, v in ruling.items() if k != "signature"})


def signer(envelope):
    """The signer by the conditions of signed/v1 other than its audience, or None."""
    data = extension_data(envelope, "signed/v1")
    if data is None:
        return None
    try:
        m = check_signed_data(data)
        return check_signed(envelope, [m.get("audience")])
    except (Invalid, BadSignature):
        return None


def sealed_outcome(offer, response):
    """None if the requester accepts the response to the offer (Section 4.1), else why not."""
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(offer)):
        return "mismatch"
    result = payload["result"]
    if result["type"] != "exchange/v1:sealed":
        is_construction = result["type"] == "construction"
        if is_construction and result["goal"] == content_hash(offer["payload"]["goal"]):
            return None
        return None if result["type"] == "failure" else "mismatch"
    if offer["payload"]["type"] != "solve" or extension_data(offer, "exchange/v1") is None:
        return "mismatch"
    if result["header"]["goal"] != content_hash(offer["payload"]["goal"]):
        return "goal"
    if signer(response) is None:
        return "signature"
    return None


def ruling_outcome(dispute, response):
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(dispute)):
        return "mismatch"
    result = payload["result"]
    if result["type"] == "failure":
        return None
    if result["type"] != "exchange/v1:ruling" or dispute["payload"]["type"] != "exchange/v1:dispute":
        return "mismatch"
    offer_bytes = dispute["payload"]["offer"]
    offer = decode(offer_bytes)
    sealed = decode(dispute["payload"]["response"])["payload"]["result"]
    arbiter = decode(extension_data(offer, "exchange/v1")).get("arbiter")
    if (
        result["request"] != multihash(offer_bytes)
        or result["construction"] != sealed_content_hash(sealed)
        or result["arbiter"] != arbiter
    ):
        return "exchange"
    if not ed25519_verify_strict(result["arbiter"], ruling_signed_bytes(result), result["signature"]):
        return "signature"
    return None


def arbitrate(dispute, arbiter):
    """The request hash, sealed content hash, term and opening error that a dispute's evidence
    establishes (Section 8.1), or None if the arbiter responds with exchange/v1:evidence."""
    part = dispute["payload"]
    try:
        offer, response = decode(part["offer"]), decode(part["response"])
        for e in (offer, response):
            check_envelope(e)
            check_exchange_message(e)
    except Invalid:
        return None
    data = extension_data(offer, "exchange/v1")
    if data is None or decode(data).get("arbiter") != arbiter:
        return None
    requester = signer(offer)
    if requester is None or signer(dispute) != requester:
        return None
    if exchange_part(response) is None or sealed_outcome(offer, response) is not None:
        return None
    sealed = response["payload"]["result"]
    if multihash(part["key"]) != sealed["lock"]:
        return None
    term, error = open_sealed(sealed, part["key"])
    return multihash(part["offer"]), sealed_content_hash(sealed), term, error


def run_exchange(directory):
    failures, vectors = [], json.loads((directory / "exchange-v1.json").read_text())["vectors"]
    for v in vectors:
        name, b = f"exchange-v1.json: {v['name']}", bytes.fromhex(v["hex"])
        try:
            envelope = decode(b)
            check_envelope(envelope)
        except Invalid:
            failures.append(f"{name}: not a valid envelope")
            continue
        if encode(envelope) != b:
            failures.append(f"{name}: re-encodes to different bytes")
        receiver = [bytes.fromhex(v["receiver"].removeprefix("ed25519:"))] if "receiver" in v else None
        try:
            check_exchange_message(envelope)
            if receiver is not None:
                check_signed(envelope, receiver)
            result = None
        except (Invalid, BadSignature, WrongAudience):
            result = "invalid"
        kind = v["kind"]
        if kind == "message":
            if result != (None if v["valid"] else v["error"]):
                failures.append(f"{name}: outcome {result}")
                continue
            if not v["valid"]:
                continue
            if text_form(multihash(b)) != v["request_hash"]:
                failures.append(f"{name}: request hash differs")
            if "ruling_signed_bytes" in v:
                part = exchange_part(envelope)
                message = ruling_signed_bytes(part)
                if message.hex() != v["ruling_signed_bytes"]:
                    failures.append(f"{name}: ruling signed bytes differ")
                secret = bytes.fromhex(v["secret_key"])
                if ed25519_public_key(secret) != part["arbiter"]:
                    failures.append(f"{name}: not the secret key's public key")
                if ed25519_sign(secret, message) != part["signature"]:
                    failures.append(f"{name}: ruling signature differs")
            continue
        if result is not None:
            failures.append(f"{name}: not a valid message")
            continue
        if kind == "open":
            sealed = envelope["payload"]["result"]
            term, error = open_sealed(sealed, bytes.fromhex(v["key"]))
            if error != v.get("error"):
                failures.append(f"{name}: opening {error}, not {v.get('error')}")
            elif term is not None and (
                term.hex() != v["term"] or text_form(sealed_content_hash(sealed)) != v["construction"]
            ):
                failures.append(f"{name}: term or construction differs")
        elif kind == "exchange":
            request = decode(bytes.fromhex(v["request"]))
            check_envelope(request)
            if request["payload"]["type"] == "exchange/v1:dispute":
                got = ruling_outcome(request, envelope)
            else:
                got = sealed_outcome(request, envelope)
            if got != v.get("error"):
                failures.append(f"{name}: outcome {got}, not {v.get('error')}")
        elif kind == "dispute":
            got = arbitrate(envelope, receiver[0])
            if got is None:
                if v["valid"]:
                    failures.append(f"{name}: evidence not established")
                continue
            if not v["valid"]:
                failures.append(f"{name}: evidence established")
                continue
            request, construction, term, error = got
            if text_form(request) != v["request"] or text_form(construction) != v["construction"]:
                failures.append(f"{name}: request or construction differs")
            if error != v.get("opening") or (term is not None and term.hex() != v["term"]):
                failures.append(f"{name}: opening differs")
        else:
            failures.append(f"{name}: unknown kind {kind}")
    return len(vectors), failures


# --- execution/v1

RECEIPT_PREFIX = b"cronch/execution/v1/receipt\x00"


def execution_part(envelope):
    payload = envelope["payload"]
    part = payload["result"] if payload["type"] == "response" else payload
    kind = part.get("type")
    return part if isinstance(kind, str) and kind.startswith("execution/v1:") else None


def check_execution_message(envelope, receiver):
    part = execution_part(envelope)
    if part is None:
        return
    kind = part["type"]
    if kind == "execution/v1:perform":
        fields(
            part,
            kind,
            ("effect_signature", "operation", "args", "capability", "idempotency_key"),
        )
        check_hash(part["effect_signature"])
        if not isinstance(part["operation"], str) or part["operation"] == "":
            raise Invalid("operation is not non-empty text")
        for key in ("args", "capability", "idempotency_key"):
            check_bytes(part[key])
        if not 16 <= len(part["idempotency_key"]) <= 64:
            raise Invalid("idempotency key not 16 to 64 bytes long")
        if "signed/v1" not in envelope["required"]:
            raise Invalid("a perform that does not require signed/v1")
        if receiver is not None:
            check_signed(envelope, receiver)
    elif kind == "execution/v1:receipt":
        fields(
            part,
            kind,
            ("request", "response", "executor", "performed_at_ms", "signature"),
            ("attestation",),
        )
        check_hash(part["request"])
        check_bytes(part["response"])
        if not isinstance(part["performed_at_ms"], int):
            raise Invalid("performed_at_ms is not an integer")
        for key, size in (("executor", 32), ("signature", 64)):
            if not (isinstance(part[key], bytes) and len(part[key]) == size):
                raise Invalid(f"{key} is not {size} bytes")
        if "attestation" in part:
            check_bytes(part["attestation"])
            if part["attestation"] == b"":
                raise Invalid("an empty attestation")
    else:
        raise Invalid("an execution/v1 call or result that execution-v1.md does not define")


def receipt_signed_bytes(receipt):
    return RECEIPT_PREFIX + encode({k: v for k, v in receipt.items() if k != "signature"})


def execution_outcome(request, response, earlier):
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(request)):
        return "mismatch"
    is_perform = request["payload"].get("type") == "execution/v1:perform"
    result = payload["result"]
    if result["type"] == "failure":
        return None
    if result["type"] != "execution/v1:receipt" or not is_perform:
        return "mismatch"
    if result["request"] not in [payload["request"], *earlier]:
        return "request"
    if not ed25519_verify_strict(result["executor"], receipt_signed_bytes(result), result["signature"]):
        return "signature"
    return None


def run_execution(directory):
    failures, vectors = [], json.loads((directory / "execution-v1.json").read_text())["vectors"]
    for v in vectors:
        name, b = f"execution-v1.json: {v['name']}", bytes.fromhex(v["hex"])
        try:
            envelope = decode(b)
            check_envelope(envelope)
        except Invalid:
            failures.append(f"{name}: not a valid envelope")
            continue
        receiver = [bytes.fromhex(v["receiver"].removeprefix("ed25519:"))] if "receiver" in v else None
        result = None
        try:
            check_execution_message(envelope, receiver)
            if v["kind"] == "exchange":
                request = decode(bytes.fromhex(v["request"]))
                check_envelope(request)
                earlier = [b"\x12\x20" + bytes.fromhex(h.removeprefix("sha256:")) for h in v["earlier"]]
                result = execution_outcome(request, envelope, earlier)
        except (Invalid, BadSignature, WrongAudience):
            result = "invalid"
        if not v["valid"]:
            if result != v["error"]:
                failures.append(f"{name}: outcome {result}, not {v['error']}")
            continue
        if result is not None:
            failures.append(f"{name}: rejected a valid vector ({result})")
            continue
        if v["kind"] != "message":
            continue
        if encode(envelope) != b:
            failures.append(f"{name}: re-encodes to different bytes")
        if text_form(multihash(b)) != v["request_hash"]:
            failures.append(f"{name}: request hash differs")
        part = execution_part(envelope)
        if "receipt_signed_bytes" in v:
            message = receipt_signed_bytes(part)
            if message.hex() != v["receipt_signed_bytes"]:
                failures.append(f"{name}: receipt signed bytes differ")
            if not ed25519_verify_strict(part["executor"], message, part["signature"]):
                failures.append(f"{name}: receipt signature does not verify")
            secret = bytes.fromhex(v["secret_key"])
            if ed25519_public_key(secret) != part["executor"]:
                failures.append(f"{name}: not the secret key's public key")
            if ed25519_sign(secret, message) != part["signature"]:
                failures.append(f"{name}: receipt signature differs")
    return len(vectors), failures


# --- inclusion/v1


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


# For each header kind, the fields that hold hashes, and the object kinds each field can hold.
REFERENCES = {
    "goal": {"context": ("definition", "construction")},
    "construction": {"goal": ("goal",), "holes": ("goal",), "deps": ("construction", "definition")},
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
    """The root of a well-formed proof for a subject, or Unproven."""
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
            if extension_data(data, "inclusion/v1") is None:
                return None
            ext = decode(extension_data(data, "inclusion/v1"))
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


def form(b):
    """The name of a typed form, or None for text (core, Section 7.1)."""
    if not b or not 0xa0 <= b[0] <= 0xbf:
        return None
    value = decode(b)
    if not isinstance(value, dict) or not isinstance(value.get("type"), str):
        raise Invalid("a typed form without a text `type`")
    return value["type"]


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
            payload = value.get("payload", {}) if file == "messages.json" else {}
            result = payload.get("result", {}) if payload.get("type") == "response" else {}
            if result.get("type") == "failure" and result.get("reason") == "unsupported":
                try:
                    names, discard = not_understood(result), None
                except Invalid:
                    names, discard = None, True
                expect(v.get("not_understood") == names, name, "not_understood differs")
                expect(v.get("discard") == discard, name, "discard differs")
    for v in json.loads((directory / "forms.json").read_text())["vectors"]:
        total += 1
        name = f"forms.json: {v['name']}"
        try:
            got, valid = form(bytes.fromhex(v["hex"])), True
        except Invalid:
            got, valid = None, False
        expect(valid == v["valid"], name, "validity differs")
        if valid and v["valid"]:
            expect(got == v["form"], name, "form differs")
    for file, namespace, check in (
        ("deadline-v1.json", "deadline/v1", lambda e: check_deadline_data(extension_data(e, "deadline/v1"))),
        ("signed-v1.json", "signed/v1", check_signed),
    ):
        for v in json.loads((directory / file).read_text())["vectors"]:
            total += 1
            name, b = f"{file}: {v['name']}", bytes.fromhex(v["hex"])
            if namespace == "signed/v1":
                keys = [v["receiver"]] if "receiver" in v else []
                receiver = [bytes.fromhex(k.removeprefix("ed25519:")) for k in keys]
                result = extension_outcome(namespace, lambda e: check(e, receiver), b)
            else:
                result = extension_outcome(namespace, check, b)
            if not v["valid"]:
                expect(result == v["error"], name, f"outcome {result}, not {v['error']}")
                continue
            expect(result is None, name, f"rejected a valid vector ({result})")
            if result is not None:
                continue
            envelope = decode(b)
            data = extension_data(envelope, namespace)
            expect(encode(decode(data)) == data, name, "data re-encodes to different bytes")
            if "timeout_ms" in v:
                expect(check_deadline_data(data) == v["timeout_ms"], name, "timeout differs")
            if "signed_bytes" in v:
                m = check_signed_data(data)
                key, signature = m["key"], m["signature"]
                message = signed_bytes(envelope)
                expect(message.hex() == v["signed_bytes"], name, "signed bytes differ")
                expect("ed25519:" + key.hex() == v["key"], name, "key differs")
                secret = bytes.fromhex(v["secret_key"])
                expect(ed25519_public_key(secret) == key, name, "not the secret key's public key")
                expect(ed25519_sign(secret, message) == signature, name, "signature differs")
            if "request_hash" in v:
                expect(text_form(multihash(b)) == v["request_hash"], name, "request hash differs")
    return total, failures


# --- The Lean 4 language definition (spec/languages/lean4.md)


LEAN_REFERENCE = re.compile(rb"(?<=sha256_)")
LEAN_DIGEST = re.compile(rb"[0-9a-f]{64}")


def lean_text(b):
    try:
        text = b.decode("utf-8")
    except UnicodeDecodeError:
        raise Invalid("Lean text that is not UTF-8")
    if text == "":
        raise Invalid("empty Lean text")
    if any((ord(c) < 0x20 or ord(c) == 0x7F) and c not in "\t\n" for c in text):
        raise Invalid("a control character in Lean text")
    if text[0] in " \t\n" or text[-1] in " \t\n":
        raise Invalid("Lean text that begins or ends with whitespace")
    return text


def content_hash(m):
    return multihash(encode(header(m)))


def lean_goal(m):
    if not (m["spec_lang"].startswith("lean4@") and len(m["spec_lang"]) > len("lean4@")):
        raise Invalid("a goal that is not in lean4")
    lean_text(m["spec"])
    holes, citations = lean_references(m["spec"])
    if holes:
        raise Invalid("a spec that refers to a hole")
    if citations != set(m["context"]):
        raise Invalid("citations that are not the goal's context")


def lean_references(term):
    holes, citations = set(), set()
    for match in LEAN_REFERENCE.finditer(term):
        start = match.end()
        digest = LEAN_DIGEST.match(term, start)
        if digest is None:
            raise Invalid("a reference without a digest")
        whole = b"\x12\x20" + bytes.fromhex(digest.group().decode())
        is_hole = term[: start - len(b"sha256_")].endswith(b"hole_")
        (holes if is_hole else citations).add(whole)
    return holes, citations


def lean_construction(c, goal):
    lean_goal(goal)
    if c["goal"] != content_hash(goal):
        raise Invalid("a construction for another goal")
    lean_text(c["term"])
    for hole in c["holes"]:
        lean_goal(hole)
        if hole["spec_lang"] != goal["spec_lang"]:
            raise Invalid("a hole in another language")
    holes, citations = lean_references(c["term"])
    if holes != {content_hash(h) for h in c["holes"]}:
        raise Invalid("references to holes that are not the construction's holes")
    if citations != set(c["deps"]):
        raise Invalid("citations that are not the construction's deps")


def lean_hash(text):
    return b"\x12\x20" + bytes.fromhex(text.removeprefix("sha256:"))


def lean_name(prefix, h):
    return prefix + h[2:].hex()


def lean_module(c, goal, objects, filling):
    """The module that composition forms, or None if composition fails."""
    language = goal["spec_lang"]
    declarations = {}  # name -> (needs, text)
    todo = [(lean_name("sha256_", content_hash(c)), c, goal)]
    try:
        while todo:
            name, construction, its_goal = todo.pop()
            if name in declarations:
                continue
            lean_construction(construction, its_goal)
            if its_goal["spec_lang"] != language:
                return None
            for dep in construction["deps"] + its_goal["context"]:
                cited = objects[dep]
                todo.append((lean_name("sha256_", dep), cited, objects[cited["goal"]]))
            for hole in construction["holes"]:
                h = content_hash(hole)
                if h not in filling:
                    return None
                todo.append((lean_name("hole_sha256_", h), objects[filling[h]], hole))
            holes, citations = lean_references(construction["term"])
            needs = {lean_name("hole_sha256_", h) for h in holes}
            needs |= {lean_name("sha256_", h) for h in citations | set(its_goal["context"])}
            spec, term = its_goal["spec"].decode(), construction["term"].decode()
            text = f"def {name} : {spec} :=\n{term}\n\n"
            declarations[name] = (needs, text)
    except (Invalid, KeyError):
        return None
    module, placed = "", set()
    while len(placed) < len(declarations):
        ready = sorted(
            n for n, (needs, _) in declarations.items() if n not in placed and needs <= placed
        )
        if not ready:
            return None
        module += declarations[ready[0]][1]
        placed.add(ready[0])
    return module


def run_lean4(directory):
    failures, vectors = [], json.loads((directory / "lean4.json").read_text())["vectors"]
    for v in vectors:
        name = f"lean4.json: {v['name']}"
        try:
            goal = decode(bytes.fromhex(v["goal"]))
            check_object(goal)
            construction = None
            if "construction" in v:
                construction = decode(bytes.fromhex(v["construction"]))
                check_object(construction)
            try:
                if construction is None:
                    lean_goal(goal)
                else:
                    lean_construction(construction, goal)
                valid = True
            except Invalid:
                valid = False
            if valid != v["valid"]:
                failures.append(f"{name}: valid is {valid}")
                continue
            if not valid:
                continue
            if construction is None:
                if lean_name("hole_sha256_", content_hash(goal)) != v["hole_name"]:
                    failures.append(f"{name}: hole name")
                continue
            if lean_name("sha256_", content_hash(construction)) != v["citation_name"]:
                failures.append(f"{name}: citation name")
            objects = {}
            for hex_object in v["objects"]:
                o = decode(bytes.fromhex(hex_object))
                check_object(o)
                objects[content_hash(o)] = o
            objects[content_hash(goal)] = goal
            filling = {
                lean_hash(g): lean_hash(c) for g, c in v["filling"].items()
            }
            if lean_module(construction, goal, objects, filling) != v["module"]:
                failures.append(f"{name}: module")
        except Invalid as e:
            failures.append(f"{name}: {e}")
    return len(vectors), failures


# --- The HTTP transport


def ascending(items):
    encoded = [encode(i) for i in items]
    if any(not a < b for a, b in zip(encoded, encoded[1:])):
        raise Invalid("a list not in strictly ascending order")


def check_descriptor(m):
    fields(m, "node", ("endpoint", "versions", "extensions", "spec_langs", "keys"))
    endpoint = m["endpoint"]
    if not isinstance(endpoint, str) or not endpoint.startswith("https://"):
        raise Invalid("an endpoint that is not an https URI")
    authority = re.split(r"[/?#]", endpoint[len("https://"):], maxsplit=1)[0]
    if authority == "":
        raise Invalid("an endpoint with an empty authority")
    lists = {k: m[k] for k in ("versions", "extensions", "spec_langs", "keys")}
    if not all(isinstance(v, list) for v in lists.values()):
        raise Invalid("a descriptor field that is not a list")
    if not lists["versions"] or not all(isinstance(v, int) for v in lists["versions"]):
        raise Invalid("versions are not a non-empty list of integers")
    if not all(isinstance(e, str) and is_namespace(e) for e in lists["extensions"]):
        raise Invalid("an extension that is not a namespace")
    for s in lists["spec_langs"]:
        check_spec_lang(s)
    if not all(isinstance(k, bytes) and len(k) == 32 for k in lists["keys"]):
        raise Invalid("a key that is not 32 bytes")
    for items in lists.values():
        ascending(items)


def run_http(directory):
    failures, vectors = [], json.loads((directory / "http.json").read_text())["vectors"]
    for v in vectors:
        name = f"http.json: {v['name']}"
        b = bytes.fromhex(v["hex"])
        try:
            m = decode(b)
            check_descriptor(m)
        except Invalid as e:
            if v["valid"]:
                failures.append(f"{name}: {e}")
            continue
        if not v["valid"]:
            failures.append(f"{name}: accepted")
            continue
        if encode(m) != b:
            failures.append(f"{name}: does not re-encode")
        stated = {k: sorted(m[k]) for k in ("versions", "extensions", "spec_langs")}
        stated["keys"] = sorted(k.hex() for k in m["keys"])
        if m["endpoint"] != v["endpoint"] or any(stated[k] != sorted(v[k]) for k in stated):
            failures.append(f"{name}: the descriptor's fields")
    return len(vectors), failures


# --- The identity function of lean4 (spec/languages/lean4.md, Section 6)


def lean_identity_key(spec_lang, export, root, params):
    """The identity key of the elaborated type that `export` states, with `root` as its type."""
    names, levels, exprs = {0: []}, {0: ("zero", None)}, {}
    for line in export:
        if "in" in line:
            if "str" in line:
                names[line["in"]] = names[line["str"]["pre"]] + [line["str"]["str"]]
            else:
                names[line["in"]] = names[line["num"]["pre"]] + [line["num"]["i"]]
        elif "il" in line:
            kind = next(k for k in line if k != "il")
            levels[line["il"]] = (kind, line[kind])
        elif "ie" in line:
            kind = next(k for k in line if k != "ie")
            exprs[line["ie"]] = (kind, line[kind])
    position = {tuple(names[p]): i for i, p in enumerate(params)}
    level_keys, keys = {}, {}

    def digest(array):
        return hashlib.sha256(encode(array)).digest()

    def level(i):
        if i not in level_keys:
            kind, v = levels[i]
            if kind == "zero":
                level_keys[i] = digest(["zero"])
            elif kind == "succ":
                level_keys[i] = digest(["succ", level(v)])
            elif kind in ("max", "imax"):
                level_keys[i] = digest([kind, level(v[0]), level(v[1])])
            else:
                level_keys[i] = digest(["param", position[tuple(names[v])]])
        return level_keys[i]

    def const_key(name, us):
        return digest(["const", name, [level(u) for u in us]])

    false = const_key(["False"], [])

    def head(i):
        """The expression `i` is, through any metadata, and its arguments if it is applied."""
        args = []
        while exprs[i][0] in ("app", "mdata"):
            kind, v = exprs[i]
            if kind == "app":
                args.insert(0, v["arg"])
                i = v["fn"]
            else:
                i = v["expr"]
        kind, v = exprs[i]
        f = ("const", names[v["name"]], v["us"]) if kind == "const" else ("expr", i)
        return f, args

    def application(f, args):
        """The key of `f`, a constant or an expression that is not applied, applied to `args`."""
        if f[0] == "const":
            name, us = f[1], f[2]
            if name == ["Not"] and not us and len(args) == 1:
                return digest(["forall", key(args[0]), false])
            if name == ["Ne"] and len(us) == 1 and len(args) == 3:
                return digest(["forall", application(("const", ["Eq"], us), args), false])
            if name == ["GT", "gt"] and len(us) == 1 and len(args) == 4:
                return application(("const", ["LT", "lt"], us), args[:2] + [args[3], args[2]])
            if name == ["GE", "ge"] and len(us) == 1 and len(args) == 4:
                return application(("const", ["LE", "le"], us), args[:2] + [args[3], args[2]])
        if not args:
            return const_key(f[1], f[2]) if f[0] == "const" else key(f[1])
        return digest(["app", application(f, args[:-1]), key(args[-1])])

    def key(i):
        if i in keys:
            return keys[i]
        kind, v = exprs[i]
        if kind in ("app", "mdata", "const"):
            k = application(*head(i))
        elif kind == "bvar":
            k = digest(["bvar", v])
        elif kind == "sort":
            k = digest(["sort", level(v)])
        elif kind == "forallE":
            k = digest(["forall", key(v["type"]), key(v["body"])])
        elif kind == "lam":
            k = digest(["lam", key(v["type"]), key(v["body"])])
        elif kind == "letE":
            k = digest(["let", key(v["type"]), key(v["value"]), key(v["body"])])
        elif kind == "natVal":
            k = digest(["nat", str(int(v))])
        elif kind == "strVal":
            k = digest(["str", v])
        elif kind == "proj":
            k = digest(["proj", names[v["typeName"]], v["idx"], key(v["struct"])])
        else:
            raise Invalid(f"an expression of kind {kind}")
        keys[i] = k
        return k

    def children(i):
        kind, v = exprs[i]
        if kind == "app":
            return [v["fn"], v["arg"]]
        if kind == "mdata":
            return [v["expr"]]
        if kind in ("forallE", "lam"):
            return [v["type"], v["body"]]
        if kind == "letE":
            return [v["type"], v["value"], v["body"]]
        if kind == "proj":
            return [v["struct"]]
        return []

    # Only the expressions `root` reaches are keyed. Each refers only to earlier ones, so taking
    # them in order bounds the recursion.
    reached, stack = set(), [root]
    while stack:
        i = stack.pop()
        if i not in reached:
            reached.add(i)
            stack.extend(children(i))
    for i in sorted(reached):
        key(i)
    return encode(["lean4/identity", spec_lang, key(root)])


def run_lean4_identity(directory):
    failures, file = [], "lean4-identity.json"
    vectors = json.loads((directory / file).read_text())["vectors"]
    for v in vectors:
        name = f"{file}: {v['name']}"
        try:
            k = lean_identity_key(v["spec_lang"], v["export"], v["type"], v["level_params"])
        except (Invalid, KeyError) as e:
            failures.append(f"{name}: {e!r}")
            continue
        if k.hex() != v["identity_key"]:
            failures.append(f"{name}: identity key differs")
        if text_form(multihash(k)) != v["identity"]:
            failures.append(f"{name}: identity hash differs")
    return len(vectors), failures


# --- The Verus language definition (spec/languages/verus.md)


VERUS_EXCLUDED = {
    "admit", "asm", "assume", "assume_specification", "env", "extern", "global_asm", "include",
    "include_bytes", "include_str", "macro_rules", "mod", "naked_asm", "option_env", "unsafe",
    "verus",
}
VERUS_KEYWORDS = ("fn", "proof fn", "spec fn")
VERUS_START = (
    "#![no_std]\nextern crate alloc;\nuse alloc::vec::Vec;\nuse vstd::prelude::*;\n\nverus! {\n\n"
)


def verus_text(b):
    try:
        text = b.decode("utf-8")
    except UnicodeDecodeError:
        raise Invalid("Verus text that is not UTF-8")
    if text == "":
        raise Invalid("empty Verus text")
    if any((ord(c) < 0x20 or ord(c) == 0x7F) and c not in "\t\n" for c in text):
        raise Invalid("a control character in Verus text")
    if text[0] in " \t\n" or text[-1] in " \t\n":
        raise Invalid("Verus text that begins or ends with whitespace")
    if "#" in text:
        raise Invalid("Verus text with #")
    if VERUS_EXCLUDED & set(re.findall(r"[A-Za-z0-9_]+", text)):
        raise Invalid("Verus text with an excluded word")
    return text


def verus_keyword(text):
    """The keyword that `text` begins with, directly followed by `(`, or None."""
    return next((k for k in VERUS_KEYWORDS if text.startswith(k + "(")), None)


def verus_language(m):
    if not (m["spec_lang"].startswith("verus@") and len(m["spec_lang"]) > len("verus@")):
        raise Invalid("an object that is not in verus")


def verus_cites_only(text, context):
    holes, citations = lean_references(text)
    if holes:
        raise Invalid("a spec or body that refers to a hole")
    if citations != set(context):
        raise Invalid("citations that are not the context")


def verus_goal(m):
    verus_language(m)
    text = verus_text(m["spec"])
    if verus_keyword(text) not in ("fn", "proof fn"):
        raise Invalid("a spec that does not begin with fn( or proof fn(")
    verus_cites_only(m["spec"], m["context"])


def verus_definition(m):
    verus_language(m)
    text = verus_text(m["body"])
    if verus_keyword(text) != "spec fn":
        raise Invalid("a body that does not begin with spec fn(")
    verus_cites_only(m["body"], m["context"])


def verus_construction(c, goal):
    verus_goal(goal)
    if c["goal"] != content_hash(goal):
        raise Invalid("a construction for another goal")
    term = verus_text(c["term"])
    if not (term.startswith("{") and term.endswith("}")):
        raise Invalid("a term that is not a block")
    for hole in c["holes"]:
        verus_goal(hole)
        if hole["spec_lang"] != goal["spec_lang"]:
            raise Invalid("a hole in another language")
    holes, citations = lean_references(c["term"])
    if holes != {content_hash(h) for h in c["holes"]}:
        raise Invalid("references to holes that are not the construction's holes")
    if not set(c["deps"]) <= citations:
        raise Invalid("deps that the term does not cite")
    if not citations <= set(c["deps"]) | set(goal["context"]):
        raise Invalid("a citation in neither deps nor the goal's context")


def verus_named(text, name):
    keyword = verus_keyword(text)
    return f"{keyword} {name}{text[len(keyword):]}"


def verus_needs(*texts):
    needs = set()
    for text in texts:
        holes, citations = lean_references(text)
        needs |= {lean_name("hole_sha256_", h) for h in holes}
        needs |= {lean_name("sha256_", h) for h in citations}
    return needs


def verus_module(c, goal, objects, filling):
    """The module that composition forms, or None if composition fails."""
    language = goal["spec_lang"]
    declarations = {}  # name -> (needs, text)
    functions = [(lean_name("sha256_", content_hash(c)), c, goal)]
    definitions = []
    try:
        while functions:
            name, construction, its_goal = functions.pop()
            if name in declarations:
                continue
            verus_construction(construction, its_goal)
            if its_goal["spec_lang"] != language:
                return None
            for dep in construction["deps"]:
                cited = objects[dep]
                if "term" not in cited:
                    definitions.append(dep)
                    continue
                functions.append((lean_name("sha256_", dep), cited, objects[cited["goal"]]))
            definitions += its_goal["context"]
            for hole in construction["holes"]:
                h = content_hash(hole)
                if h not in filling:
                    return None
                definitions += hole["context"]
                functions.append((lean_name("hole_sha256_", h), objects[filling[h]], hole))
            spec, term = its_goal["spec"].decode(), construction["term"].decode()
            text = f"{verus_named(spec, name)}\n{term}\n\n"
            declarations[name] = (verus_needs(its_goal["spec"], construction["term"]), text)
        verus_declare_definitions(declarations, definitions, objects, language)
    except (Invalid, KeyError):
        return None
    return verus_place(declarations)


def verus_definition_module(d, objects):
    """A definition's own module, or None if composition fails."""
    declarations = {}
    try:
        verus_declare_definitions(
            declarations, [content_hash(d)], {**objects, content_hash(d): d}, d["spec_lang"]
        )
    except (Invalid, KeyError):
        return None
    return verus_place(declarations)


def verus_declare_definitions(declarations, definitions, objects, language):
    """Declares each definition in `definitions` and those they cite, recursively."""
    while definitions:
        h = definitions.pop()
        name = lean_name("sha256_", h)
        if name in declarations:
            continue
        d = objects[h]
        if "body" not in d or "term" in d:
            raise Invalid("a definition that names a construction")
        verus_definition(d)
        if d["spec_lang"] != language:
            raise Invalid("a definition in another language")
        definitions += d["context"]
        text = f"{verus_named(d['body'].decode(), name)}\n\n"
        declarations[name] = (verus_needs(d["body"]), text)


def verus_place(declarations):
    """The module of `declarations`, each placed once its needs are, or None for a cycle."""
    module, placed = VERUS_START, set()
    while len(placed) < len(declarations):
        ready = sorted(
            n for n, (needs, _) in declarations.items() if n not in placed and needs <= placed
        )
        if not ready:
            return None
        module += declarations[ready[0]][1]
        placed.add(ready[0])
    return module + "}\n"


def run_verus(directory):
    failures, vectors = [], json.loads((directory / "verus.json").read_text())["vectors"]
    for v in vectors:
        name = f"verus.json: {v['name']}"
        try:
            if "definition" in v:
                d = decode(bytes.fromhex(v["definition"]))
                check_object(d)
                try:
                    verus_definition(d)
                    valid = True
                except Invalid:
                    valid = False
                if valid != v["valid"]:
                    failures.append(f"{name}: valid is {valid}")
                elif valid and lean_name("sha256_", content_hash(d)) != v["citation_name"]:
                    failures.append(f"{name}: citation name")
                elif "module" in v:
                    objects = {}
                    for hex_object in v["objects"]:
                        o = decode(bytes.fromhex(hex_object))
                        check_object(o)
                        objects[content_hash(o)] = o
                    if verus_definition_module(d, objects) != v["module"]:
                        failures.append(f"{name}: module")
                continue
            goal = decode(bytes.fromhex(v["goal"]))
            check_object(goal)
            construction = None
            if "construction" in v:
                construction = decode(bytes.fromhex(v["construction"]))
                check_object(construction)
            try:
                if construction is None:
                    verus_goal(goal)
                else:
                    verus_construction(construction, goal)
                valid = True
            except Invalid:
                valid = False
            if valid != v["valid"]:
                failures.append(f"{name}: valid is {valid}")
                continue
            if not valid:
                continue
            if construction is None:
                if lean_name("hole_sha256_", content_hash(goal)) != v["hole_name"]:
                    failures.append(f"{name}: hole name")
                continue
            if lean_name("sha256_", content_hash(construction)) != v["citation_name"]:
                failures.append(f"{name}: citation name")
            objects = {}
            for hex_object in v["objects"]:
                o = decode(bytes.fromhex(hex_object))
                check_object(o)
                objects[content_hash(o)] = o
            objects[content_hash(goal)] = goal
            filling = {lean_hash(g): lean_hash(c) for g, c in v["filling"].items()}
            if verus_module(construction, goal, objects, filling) != v["module"]:
                failures.append(f"{name}: module")
        except Invalid as e:
            failures.append(f"{name}: {e}")
    return len(vectors), failures


def main():
    directory = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).parent)
    total, failures = run(directory)
    for run_extension in (
        run_budget,
        run_exchange,
        run_execution,
        run_http,
        run_inclusion,
        run_jobs,
        run_lean4,
        run_lean4_identity,
        run_reuse,
        run_revocation,
        run_verus,
    ):
        extension_total, extension_failures = run_extension(directory)
        total, failures = total + extension_total, failures + extension_failures
    for failure in failures:
        print(f"FAIL {failure}")
    print(f"{total - len(failures)} of {total} vectors conform")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
