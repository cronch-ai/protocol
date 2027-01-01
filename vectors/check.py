#!/usr/bin/env python3
"""An independent checker for the conformance vectors.

Implements the specifications in spec/ from the text alone, using only the Python standard library
and sharing no code with the reference implementation: a strict decoder for the encoding profile,
validation of objects and messages, links and content hashes, the extension data, the HTTP
transport's node descriptors, Merkle trees and checkpoints (C2SP and
https://www.rfc-editor.org/rfc/rfc9162), the rules of the Lean 4 language definition that bytes can
show, Ed25519 (https://www.rfc-editor.org/rfc/rfc8032) with the strict verification signed/v1
requires, ML-DSA-65 (FIPS 204), and ChaCha20-Poly1305 (https://www.rfc-editor.org/rfc/rfc8439).
Every vector in this directory is checked against it.

Usage: python3 vectors/check.py [VECTORS_DIR]
"""

import base64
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


class Link:
    """A link: tag 42 around the bytes of a CID. `hash` is the content hash
    it links to."""

    PREFIX = b"\x00\x01\x71"

    def __init__(self, h):
        check_hash(h)
        self.hash = h

    def __eq__(self, other):
        return isinstance(other, Link) and other.hash == self.hash

    def __hash__(self):
        return hash(("link", self.hash))

    def __repr__(self):
        return f"Link({text_form(self.hash)})"


def read_item(b, p, depth):
    major, n, p = read_head(b, p)
    if major == 0:
        return n, p
    if major == 6:
        if n != 42:
            raise Invalid("a tag other than 42")
        start = p
        inner_major, length, p = read_head(b, p)
        if inner_major != 2 or length != 37 or p + 37 > len(b):
            raise Invalid("a link that isn't 37 bytes")
        raw = bytes(b[p : p + 37])
        if raw[:3] != Link.PREFIX or raw[3:5] != b"\x12\x20":
            raise Invalid("a link that isn't a dag-cbor CID of a SHA2-256 hash")
        return Link(raw[3:]), p + 37
    if major in (2, 3):
        if p + n > len(b):
            raise Invalid("truncated")
        raw = bytes(b[p : p + n])
        if major == 2:
            return raw, p + n
        try:
            # Python's strict UTF-8 codec rejects overlong forms, surrogates and code points
            # above U+10FFFF, as https://www.rfc-editor.org/rfc/rfc3629#section-3 requires.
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
    if isinstance(v, Link):
        return head(6, 42) + head(2, 37) + Link.PREFIX + v.hash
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


# The text form is a CIDv1 string: "b" (base32), then the CID's bytes, which are version 1, the
# dag-cbor codec 0x71, and the multihash, in lowercase base32 without padding
# (https://github.com/multiformats/cid, https://www.rfc-editor.org/rfc/rfc4648#section-6).
CID_PREFIX = b"\x01\x71"


def text_form(h):
    return "b" + base64.b32encode(CID_PREFIX + h).decode().lower().rstrip("=")


def from_text(text):
    if not text.startswith("b") or len(text) != 59:
        raise Invalid("not a hash's text form")
    cid = base64.b32decode(text[1:].upper() + "======")
    h = cid[2:]
    if cid[:2] != CID_PREFIX or text_form(h) != text:
        raise Invalid("not a hash's text form")
    check_hash(h)
    return h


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


def check_text(v, what):
    if not isinstance(v, str) or v == "":
        raise Invalid(f"{what} is not non-empty text")


def check_link(v, what="a link"):
    if not isinstance(v, Link):
        raise Invalid(f"{what} is not a link")


def check_form(v):
    """A form: a map whose `type` is non-empty text."""
    if not isinstance(v, dict):
        raise Invalid("a form that isn't a map")
    check_text(v.get("type"), "a form's type")


def check_language_family(m):
    fields(m, "language_family", ("name", "forms"))
    check_text(m["name"], "name")
    if not isinstance(m["forms"], str):
        raise Invalid("forms that are not text")


def check_language(m):
    fields(m, "language", ("family", "prelude"))
    check_link(m["family"], "family")
    check_form(m["prelude"])


def check_goal(m):
    fields(m, "goal", ("language", "spec"))
    check_link(m["language"], "language")
    check_form(m["spec"])


def check_construction(m):
    fields(m, "construction", ("term",))
    check_form(m["term"])


def check_definition(m):
    fields(m, "definition", ("language", "body"))
    check_link(m["language"], "language")
    check_form(m["body"])


# The field that holds a check receipt's result, in each of its forms (core, Section 4.5): a check
# run is the form that earlier versions of the protocol wrote.
RESULT_FIELD = {"check_receipt": "result", "check_run": "verdict"}


def check_check_receipt(m, kind="check_receipt"):
    result = RESULT_FIELD[kind]
    fields(m, kind, ("construction", "goal", "checker", result, "signed"))
    for key in ("construction", "goal", "checker"):
        check_link(m[key], key)
    if m[result] not in ("passed", "failed"):
        raise Invalid(f"a {result} is passed or failed")
    check_bytes(m["signed"])


def check_check_run(m):
    check_check_receipt(m, "check_run")


def check_tool(m):
    fields(m, "tool", ("role", "language", "program", "built_from", "signed"))
    if not isinstance(m["role"], str) or not m["role"]:
        raise Invalid("a role is non-empty text")
    for key in ("language", "program", "built_from"):
        check_link(m[key], key)
    check_bytes(m["signed"])


OBJECTS = {
    "language_family": check_language_family, "language": check_language, "tool": check_tool,
    "goal": check_goal, "construction": check_construction, "definition": check_definition,
    "check_receipt": check_check_receipt, "check_run": check_check_run}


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
        core = reason in ("unsolved", "unsupported", "refused", "missing")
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
        fields(m, "solve", ("goal",), ("objects",))
        check_goal(m["goal"])
        if "objects" in m:
            check_carried(links(m["goal"]), m["objects"])
    elif kind == "fetch":
        fields(m, "fetch", ("hash",))
        check_hash(m["hash"])
    elif kind == "response":
        fields(m, "response", ("request", "result"), ("objects",))
        check_hash(m["request"])
        check_result(m["result"])
        if "objects" in m:
            is_object = m["result"]["type"] in OBJECTS
            check_carried(links(m["result"]) if is_object else [], m["objects"])
    elif not is_extension_name(kind):
        check_object(m)


def check_carried(roots, objects):
    """What a solve or a response carries: some objects, in strictly ascending order of content
    hash, each reachable from `roots`, the links of the goal or the result, through links of the
    others (Section 6)."""
    if not isinstance(objects, list) or not objects:
        raise Invalid("objects is not a non-empty array")
    for o in objects:
        check_object(o)
    hashes = [content_hash(o) for o in objects]
    if any(a >= b for a, b in zip(hashes, hashes[1:])):
        raise Invalid("objects not in strictly ascending order of content hash")
    reached, left = set(roots), dict(zip(hashes, objects))
    while True:
        found = [h for h in left if h in reached]
        if not found:
            break
        for h in found:
            reached.update(links(left.pop(h)))
    if left:
        raise Invalid("a carried object not reachable")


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
    """A list of requirements, strictly ascending in the order of their encodings (core,
    Extensions)."""
    if not isinstance(items, list):
        raise Invalid("not a list of requirements")
    if not all(is_namespace(r) or is_extension_name(r) for r in items):
        raise Invalid("a requirement neither a namespace nor an extension name")
    encoded = [encode(r) for r in items]
    if any(not a < b for a, b in zip(encoded, encoded[1:])):
        raise Invalid("requirements not in strictly ascending order")
    return items


def not_understood(failure):
    """The requirements an `unsupported` failure lists (core, Failure)."""
    if "detail" not in failure:
        return []
    items = check_requirements(decode(failure["detail"]))
    if not items:
        raise Invalid("an empty unsupported detail")
    return items


def lacks(failure):
    """The content hashes a `missing` failure lists: at least one, strictly ascending (core,
    Failure)."""
    if "detail" not in failure:
        raise Invalid("a missing failure without a detail")
    items = decode(failure["detail"])
    if not isinstance(items, list) or not items:
        raise Invalid("a missing detail that isn't a non-empty array")
    for h in items:
        check_hash(h)
    if any(a >= b for a, b in zip(items, items[1:])):
        raise Invalid("missing hashes not in strictly ascending order")
    return [text_form(h) for h in items]


def extension_data(envelope, namespace):
    """The data of the extension `namespace`, or None if it is absent."""
    return envelope["ext"].get(namespace)


def with_extension_data(envelope, namespace, data):
    """The envelope with the data of `namespace` replaced."""
    return {**envelope, "ext": {**envelope["ext"], namespace: data}}


# --- Links and content hashes


def links(v, out=None):
    """The content hashes that the links in `v` name, in the order they are encoded, each once."""
    out = [] if out is None else out
    if isinstance(v, Link):
        if v.hash not in out:
            out.append(v.hash)
    elif isinstance(v, list):
        for x in v:
            links(x, out)
    elif isinstance(v, dict):
        for k in sorted(v, key=lambda k: encode(k)):
            links(v[k], out)
    return out


def content_hash(m):
    return multihash(encode(m))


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
    elif part["type"] == "reuse/v1:receipts":
        fields(part, "reuse/v1:receipts", ("construction", "goal", "checker"))
        for key in ("construction", "goal", "checker"):
            check_hash(part[key])
    elif part["type"] == "reuse/v1:found":
        fields(part, "reuse/v1:found", ("receipts",))
        check_hash_set(part["receipts"])
    else:
        raise Invalid("a reuse/v1 call or result that reuse-v1.md does not define")


def reuse_accepts(request, response):
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(request)):
        return False
    asked = request["payload"].get("type")
    ours = asked in ("reuse/v1:lookup", "reuse/v1:receipts")
    kind = payload["result"]["type"]
    if kind == "failure":
        return True
    if kind == "reuse/v1:matches":
        return asked == "reuse/v1:lookup"
    if kind == "reuse/v1:found":
        return asked == "reuse/v1:receipts"
    if ours:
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
        for key in ("construction", "goal", "checker"):
            if key in v and text_form(part[key]) != v[key]:
                failures.append(f"{name}: {key} differs")
        if "receipts" in v and [text_form(h) for h in part["receipts"]] != v["receipts"]:
            failures.append(f"{name}: receipts differ")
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


# --- Ed25519, after the reference implementation of https://www.rfc-editor.org/rfc/rfc8032#section-6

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
    """The point an encoding denotes, or None
    (https://www.rfc-editor.org/rfc/rfc8032#section-5.1.3), which refuses a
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


# --- ML-DSA-65: FIPS 204, https://doi.org/10.6028/NIST.FIPS.204

MLDSA_Q = 8380417
MLDSA_D = 13
MLDSA_K, MLDSA_L = 6, 5
MLDSA_ETA = 4
MLDSA_TAU = 49
MLDSA_LAMBDA = 192
MLDSA_GAMMA1 = 1 << 19
MLDSA_GAMMA2 = (MLDSA_Q - 1) // 32
MLDSA_BETA = MLDSA_TAU * MLDSA_ETA
MLDSA_OMEGA = 55
MLDSA_ZETAS = [pow(1753, int(f"{m:08b}"[::-1], 2), MLDSA_Q) for m in range(256)]


def mldsa_h(data, length):
    return hashlib.shake_256(data).digest(length)


def mldsa_mod_pm(r, m):
    """r mod± m: the representative in (-m/2, m/2]."""
    r %= m
    return r - m if r > m // 2 else r


def mldsa_ntt(w):
    """Algorithm 41."""
    w = list(w)
    m, length = 0, 128
    while length >= 1:
        for start in range(0, 256, 2 * length):
            m += 1
            z = MLDSA_ZETAS[m]
            for j in range(start, start + length):
                t = z * w[j + length] % MLDSA_Q
                w[j + length] = (w[j] - t) % MLDSA_Q
                w[j] = (w[j] + t) % MLDSA_Q
        length //= 2
    return w


def mldsa_ntt_inverse(w):
    """Algorithm 42."""
    w = list(w)
    m, length = 256, 1
    while length < 256:
        for start in range(0, 256, 2 * length):
            m -= 1
            z = -MLDSA_ZETAS[m]
            for j in range(start, start + length):
                t = w[j]
                w[j] = (t + w[j + length]) % MLDSA_Q
                w[j + length] = z * (t - w[j + length]) % MLDSA_Q
        length *= 2
    return [8347681 * x % MLDSA_Q for x in w]


def mldsa_pointwise(a, b):
    return [x * y % MLDSA_Q for x, y in zip(a, b)]


def mldsa_add(a, b):
    return [(x + y) % MLDSA_Q for x, y in zip(a, b)]


def mldsa_sub(a, b):
    return [(x - y) % MLDSA_Q for x, y in zip(a, b)]


def mldsa_matrix_ntt(a_hat, v_hat):
    """Â ∘ v̂: each row's sum of products, in the NTT domain."""
    out = []
    for row in a_hat:
        acc = [0] * 256
        for a, v in zip(row, v_hat):
            acc = mldsa_add(acc, mldsa_pointwise(a, v))
        out.append(acc)
    return out


def mldsa_rej_ntt_poly(seed):
    """Algorithm 30."""
    stream = hashlib.shake_128(seed).digest(2048 * 3)
    out, i = [], 0
    while len(out) < 256:
        z = stream[i] | stream[i + 1] << 8 | (stream[i + 2] & 0x7F) << 16
        i += 3
        if z < MLDSA_Q:
            out.append(z)
    return out


def mldsa_rej_bounded_poly(seed):
    """Algorithm 31, for η = 4."""
    stream = hashlib.shake_256(seed).digest(1024)
    out, i = [], 0
    while len(out) < 256:
        for nibble in (stream[i] & 15, stream[i] >> 4):
            if nibble < 9 and len(out) < 256:
                out.append((MLDSA_ETA - nibble) % MLDSA_Q)
        i += 1
    return out


def mldsa_expand_a(rho):
    """Algorithm 32."""
    return [[mldsa_rej_ntt_poly(rho + bytes([s, r])) for s in range(MLDSA_L)] for r in range(MLDSA_K)]


def mldsa_bit_pack(w, a, b):
    """Algorithm 17: each coefficient as b - w in bitlen(a + b) bits, little-endian."""
    c = (a + b).bit_length()
    acc = 0
    for i, x in enumerate(w):
        acc |= ((b - mldsa_mod_pm(x, MLDSA_Q)) % (1 << c)) << (c * i)
    return acc.to_bytes(32 * c, "little")


def mldsa_bit_unpack(v, a, b):
    """Algorithm 19."""
    c = (a + b).bit_length()
    acc = int.from_bytes(v, "little")
    return [(b - (acc >> (c * i) & ((1 << c) - 1))) % MLDSA_Q for i in range(256)]


def mldsa_simple_bit_pack(w, bits):
    acc = 0
    for i, x in enumerate(w):
        acc |= x << (bits * i)
    return acc.to_bytes(32 * bits, "little")


def mldsa_simple_bit_unpack(v, bits):
    acc = int.from_bytes(v, "little")
    return [acc >> (bits * i) & ((1 << bits) - 1) for i in range(256)]


def mldsa_power2round(r):
    """Algorithm 35."""
    r0 = mldsa_mod_pm(r, 1 << MLDSA_D)
    return (r - r0) >> MLDSA_D, r0


def mldsa_decompose(r):
    """Algorithm 36."""
    r0 = mldsa_mod_pm(r, 2 * MLDSA_GAMMA2)
    if r - r0 == MLDSA_Q - 1:
        return 0, r0 - 1
    return (r - r0) // (2 * MLDSA_GAMMA2), r0


def mldsa_use_hint(h, r):
    """Algorithm 40."""
    r1, r0 = mldsa_decompose(r)
    if h and r0 > 0:
        return (r1 + 1) % 16
    if h:
        return (r1 - 1) % 16
    return r1


def mldsa_sample_in_ball(rho):
    """Algorithm 29."""
    stream = hashlib.shake_256(rho).digest(8 + 256 * 4)
    signs = int.from_bytes(stream[:8], "little")
    c = [0] * 256
    k = 8
    for i in range(256 - MLDSA_TAU, 256):
        while stream[k] > i:
            k += 1
        j = stream[k]
        k += 1
        c[i] = c[j]
        c[j] = MLDSA_Q - 1 if signs >> (i + MLDSA_TAU - 256) & 1 else 1
    return c


def mldsa_w1_encode(w1):
    """Algorithm 28."""
    return b"".join(mldsa_simple_bit_pack(p, 4) for p in w1)


def mldsa_norm(w):
    return max(abs(mldsa_mod_pm(x, MLDSA_Q)) for x in w)


def mldsa_keygen(seed):
    """Algorithm 6, ML-DSA.KeyGen_internal: the public key and what signing needs."""
    expanded = mldsa_h(seed + bytes([MLDSA_K, MLDSA_L]), 128)
    rho, rho_prime, key = expanded[:32], expanded[32:96], expanded[96:]
    a_hat = mldsa_expand_a(rho)
    s1 = [mldsa_rej_bounded_poly(rho_prime + r.to_bytes(2, "little")) for r in range(MLDSA_L)]
    s2 = [mldsa_rej_bounded_poly(rho_prime + (r + MLDSA_L).to_bytes(2, "little")) for r in range(MLDSA_K)]
    as1 = mldsa_matrix_ntt(a_hat, [mldsa_ntt(p) for p in s1])
    t = [mldsa_add(mldsa_ntt_inverse(p), e) for p, e in zip(as1, s2)]
    t1 = [[mldsa_power2round(x)[0] for x in p] for p in t]
    t0 = [[mldsa_power2round(x)[1] % MLDSA_Q for x in p] for p in t]
    public = rho + b"".join(mldsa_simple_bit_pack(p, 10) for p in t1)
    return public, (rho, key, mldsa_h(public, 64), s1, s2, t0, a_hat)


def mldsa_public_key(seed):
    return mldsa_keygen(seed)[0]


def mldsa_message(message, context=b""):
    """M' of Algorithms 2 and 3: pure ML-DSA, with the context string `context`."""
    return bytes([0, len(context)]) + context + message


def mldsa_sign(seed, message, context=b"", rnd=bytes(32)):
    """Algorithms 2 and 7. The default `rnd` is the deterministic variant."""
    _, (rho, key, tr, s1, s2, t0, a_hat) = mldsa_keygen(seed)
    s1_hat = [mldsa_ntt(p) for p in s1]
    s2_hat = [mldsa_ntt(p) for p in s2]
    t0_hat = [mldsa_ntt(p) for p in t0]
    mu = mldsa_h(tr + mldsa_message(message, context), 64)
    rho2 = mldsa_h(key + rnd + mu, 64)
    kappa = 0
    while True:
        y = [
            mldsa_bit_unpack(mldsa_h(rho2 + (kappa + r).to_bytes(2, "little"), 640), MLDSA_GAMMA1 - 1, MLDSA_GAMMA1)
            for r in range(MLDSA_L)
        ]
        kappa += MLDSA_L
        w = [mldsa_ntt_inverse(p) for p in mldsa_matrix_ntt(a_hat, [mldsa_ntt(p) for p in y])]
        w1 = [[mldsa_decompose(x)[0] for x in p] for p in w]
        c_tilde = mldsa_h(mu + mldsa_w1_encode(w1), MLDSA_LAMBDA // 4)
        c_hat = mldsa_ntt(mldsa_sample_in_ball(c_tilde))
        cs1 = [mldsa_ntt_inverse(mldsa_pointwise(c_hat, p)) for p in s1_hat]
        cs2 = [mldsa_ntt_inverse(mldsa_pointwise(c_hat, p)) for p in s2_hat]
        z = [mldsa_add(a, b) for a, b in zip(y, cs1)]
        r = [mldsa_sub(a, b) for a, b in zip(w, cs2)]
        if max(map(mldsa_norm, z)) >= MLDSA_GAMMA1 - MLDSA_BETA:
            continue
        if max(abs(mldsa_decompose(x)[1]) for p in r for x in p) >= MLDSA_GAMMA2 - MLDSA_BETA:
            continue
        ct0 = [mldsa_ntt_inverse(mldsa_pointwise(c_hat, p)) for p in t0_hat]
        if max(map(mldsa_norm, ct0)) >= MLDSA_GAMMA2:
            continue
        h = [
            [int(mldsa_decompose(x)[0] != mldsa_decompose((x + c) % MLDSA_Q)[0]) for x, c in zip(rp, cp)]
            for rp, cp in zip(r, ct0)
        ]
        if sum(map(sum, h)) > MLDSA_OMEGA:
            continue
        hint = bytearray(MLDSA_OMEGA + MLDSA_K)
        index = 0
        for i, p in enumerate(h):
            for j, bit in enumerate(p):
                if bit:
                    hint[index] = j
                    index += 1
            hint[MLDSA_OMEGA + i] = index
        packed_z = b"".join(mldsa_bit_pack(p, MLDSA_GAMMA1 - 1, MLDSA_GAMMA1) for p in z)
        return c_tilde + packed_z + bytes(hint)


def mldsa_hint_unpack(y):
    """Algorithm 21: the hint, or None if `y` does not encode one."""
    h = [[0] * 256 for _ in range(MLDSA_K)]
    index = 0
    for i in range(MLDSA_K):
        end = y[MLDSA_OMEGA + i]
        if end < index or end > MLDSA_OMEGA:
            return None
        first = index
        while index < end:
            if index > first and y[index - 1] >= y[index]:
                return None
            h[i][y[index]] = 1
            index += 1
    if any(y[index:MLDSA_OMEGA]):
        return None
    return h


def mldsa_verify(public, message, signature, context=b""):
    """Algorithms 3 and 8."""
    if len(public) != 1952 or len(signature) != 3309:
        return False
    rho, t1 = public[:32], [mldsa_simple_bit_unpack(public[32 + 320 * i : 352 + 320 * i], 10) for i in range(MLDSA_K)]
    c_tilde = signature[:48]
    z = [mldsa_bit_unpack(signature[48 + 640 * i : 688 + 640 * i], MLDSA_GAMMA1 - 1, MLDSA_GAMMA1) for i in range(MLDSA_L)]
    h = mldsa_hint_unpack(signature[48 + 640 * MLDSA_L :])
    if h is None:
        return False
    if max(map(mldsa_norm, z)) >= MLDSA_GAMMA1 - MLDSA_BETA:
        return False
    a_hat = mldsa_expand_a(rho)
    mu = mldsa_h(mldsa_h(public, 64) + mldsa_message(message, context), 64)
    c_hat = mldsa_ntt(mldsa_sample_in_ball(c_tilde))
    az = mldsa_matrix_ntt(a_hat, [mldsa_ntt(p) for p in z])
    ct1 = [mldsa_pointwise(c_hat, mldsa_ntt([x << MLDSA_D for x in p])) for p in t1]
    w_approx = [mldsa_ntt_inverse(mldsa_sub(a, b)) for a, b in zip(az, ct1)]
    w1 = [[mldsa_use_hint(hb, x) for hb, x in zip(hp, wp)] for hp, wp in zip(h, w_approx)]
    return mldsa_h(mu + mldsa_w1_encode(w1), MLDSA_LAMBDA // 4) == c_tilde


# --- signed/v1

SIGNED_PREFIX = b"cronch/signed/v1\x00"
CHECK_RECEIPT_PREFIX = b"cronch/check-receipt/v1\x00"
CHECK_RUN_PREFIX = b"cronch/check-run/v1\x00"
TOOL_PREFIX = b"cronch/tool/v1\x00"
# What the signatures of each signed object begin with (signed-v1, Sections 10, 10.4 and 11).
OBJECT_PREFIX = {
    "check_receipt": CHECK_RECEIPT_PREFIX, "check_run": CHECK_RUN_PREFIX, "tool": TOOL_PREFIX}

# Each algorithm's sizes of public key and signature, under its JOSE name.
SIGNED_ALGORITHMS = {"Ed25519": (32, 64), "ML-DSA-65": (1952, 3309)}


class BadSignature(Exception):
    """A signed/v1 signature that does not verify."""


SIGNED_FIELDS = {"key", "audience", "signature"}


class WrongAudience(Exception):
    """signed/v1 data that names an audience other than the receiver."""


def check_signer_key(key, what="key", sizes=0):
    """A key: a public key, or a signature with sizes=1, of one or both algorithms by name."""
    if not isinstance(key, dict) or not key or not set(key) <= set(SIGNED_ALGORITHMS):
        raise Invalid(f"{what} is not a map of Ed25519, ML-DSA-65 or both")
    for name, value in key.items():
        size = SIGNED_ALGORITHMS[name][sizes]
        if not (isinstance(value, bytes) and len(value) == size):
            raise Invalid(f"{what}'s {name} is not {size} bytes")
    return key


def check_signatures(signatures, key, what="signature"):
    check_signer_key(signatures, what, sizes=1)
    if set(signatures) != set(key):
        raise Invalid(f"{what} is not for the algorithms of the key")


def verify_signatures(key, message, signatures):
    """Whether every signature verifies under its public key
    (https://www.rfc-editor.org/rfc/rfc10073#section-3.3)."""
    verify = {"Ed25519": ed25519_verify_strict, "ML-DSA-65": mldsa_verify}
    return set(key) == set(signatures) and all(
        verify[name](key[name], message, signatures[name]) for name in key
    )


def secret_key(text):
    """A secret key as the vectors write it: each algorithm's seed, in hex, under its name."""
    return {name: bytes.fromhex(seed) for name, seed in text.items()}


def public_key_of(secret):
    derive = {"Ed25519": ed25519_public_key, "ML-DSA-65": mldsa_public_key}
    return {name: derive[name](seed) for name, seed in secret.items()}


def sign_with(secret, message):
    """Ed25519 and the deterministic variant of ML-DSA-65, with the empty context string."""
    sign = {"Ed25519": ed25519_sign, "ML-DSA-65": mldsa_sign}
    return {name: sign[name](seed, message) for name, seed in secret.items()}


def key_text(key):
    return encode(key).hex()


def key_of_text(text):
    return check_signer_key(decode(bytes.fromhex(text)))


def check_signed_data(data):
    """The map of valid signed/v1 data."""
    m = decode(data)
    if not isinstance(m, dict) or not {"key", "signature"} <= set(m) <= SIGNED_FIELDS:
        raise Invalid("not a map of key, an optional audience, and signature")
    check_signer_key(m["key"])
    if "audience" in m:
        check_signer_key(m["audience"], "audience")
    check_signatures(m["signature"], m["key"])
    return m


def signed_bytes(envelope):
    """The prefix, then the envelope with signature removed from its signed/v1 data."""
    data = check_signed_data(extension_data(envelope, "signed/v1"))
    data = {k: v for k, v in data.items() if k != "signature"}
    return SIGNED_PREFIX + encode(with_extension_data(envelope, "signed/v1", encode(data)))


def check_signed(envelope, receiver):
    """The signer's key, if the signatures verify, for a receiver with the keys `receiver`."""
    m = check_signed_data(extension_data(envelope, "signed/v1"))
    if not verify_signatures(m["key"], signed_bytes(envelope), m["signature"]):
        raise BadSignature()
    if "audience" in m and m["audience"] not in receiver:
        raise WrongAudience()
    return m["key"]


def object_signed(obj):
    """The key and signatures in a check receipt's, a check run's or a tool's `signed`."""
    m = decode(obj["signed"])
    if not isinstance(m, dict) or set(m) != {"key", "signature"}:
        raise Invalid("not a map of key and signature")
    check_signer_key(m["key"])
    check_signatures(m["signature"], m["key"])
    return m


def object_signed_bytes(obj):
    """The prefix of its kind, then the object with signature removed from its `signed`."""
    unsigned = {"key": object_signed(obj)["key"]}
    return OBJECT_PREFIX[obj["type"]] + encode({**obj, "signed": encode(unsigned)})


def object_signer(obj):
    """The signer's key, if the object's signatures verify."""
    m = object_signed(obj)
    if not verify_signatures(m["key"], object_signed_bytes(obj), m["signature"]):
        raise BadSignature()
    return m["key"]


def signed_object_outcome(b, kinds):
    """None if `b` is an object of one of `kinds` whose signatures verify, else why not."""
    try:
        obj = decode(b)
        if not isinstance(obj, dict) or obj.get("type") not in kinds:
            raise Invalid("not an object of the file's kinds")
        OBJECTS[obj["type"]](obj)
    except Invalid:
        return f"not a valid {' or '.join(kinds)}"
    try:
        object_signer(obj)
    except BadSignature:
        return "signature"
    except Invalid:
        return "invalid"
    return None


def run_signed_objects(directory, file, kinds):
    failures, total = [], 0

    def expect(condition, name, what):
        if not condition:
            failures.append(f"{name}: {what}")

    for v in json.loads((directory / file).read_text())["vectors"]:
        total += 1
        name, b = f"{file}: {v['name']}", bytes.fromhex(v["hex"])
        result = signed_object_outcome(b, kinds)
        if not v["valid"]:
            expect(result == v["error"], name, f"outcome {result}, not {v['error']}")
            continue
        expect(result is None, name, f"rejected a valid vector ({result})")
        if result is not None:
            continue
        obj = decode(b)
        m = object_signed(obj)
        message = object_signed_bytes(obj)
        expect(encode(m) == obj["signed"], name, "signed re-encodes to different bytes")
        expect(message.hex() == v["signed_bytes"], name, "signed bytes differ")
        expect(key_text(m["key"]) == v["key"], name, "key differs")
        secret = secret_key(v["secret_key"])
        expect(public_key_of(secret) == m["key"], name, "not the secret key's public key")
        expect(sign_with(secret, message) == m["signature"], name, "signature differs")
        expect(text_form(multihash(b)) == v["hash"], name, "content hash differs")
    return total, failures


def run_check_receipts(directory):
    return run_signed_objects(
        directory, "signed-v1-check-receipts.json", ("check_receipt", "check_run"))


def run_tools(directory):
    return run_signed_objects(directory, "signed-v1-tools.json", ("tool",))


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
HEAD_PREFIX = b"cronch/exchange/v1/head\x00"
PARTY = re.compile(r"did:[a-z0-9]+:[A-Za-z0-9._%:-]+")
CLOCKS = {f"e{b}": b for b in range(10) if b != 3}
POSTED = ("exchange/v1:commit", "exchange/v1:reveal", "exchange/v1:head")
READ = "exchange/v1:read"
ENTRIES = "exchange/v1:entries"
MASK32 = 0xFFFFFFFF


def chacha20_block(key, counter, nonce):
    """https://www.rfc-editor.org/rfc/rfc8439#section-2.3"""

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
    """https://www.rfc-editor.org/rfc/rfc8439#section-2.4"""
    out = bytearray()
    for i in range(0, len(data), 64):
        block = chacha20_block(key, counter + i // 64, nonce)
        out += bytes(x ^ y for x, y in zip(data[i : i + 64], block))
    return bytes(out)


def poly1305(key, message):
    """https://www.rfc-editor.org/rfc/rfc8439#section-2.5"""
    r = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    s, p, acc = int.from_bytes(key[16:], "little"), (1 << 130) - 5, 0
    for i in range(0, len(message), 16):
        acc = (acc + int.from_bytes(message[i : i + 16] + b"\x01", "little")) * r % p
    return ((acc + s) % (1 << 128)).to_bytes(16, "little")


def aead_tag(key, nonce, aad, ciphertext):
    """The tag of AEAD_CHACHA20_POLY1305: https://www.rfc-editor.org/rfc/rfc8439#section-2.8"""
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


def check_party(v):
    if not (isinstance(v, str) and PARTY.fullmatch(v)):
        raise Invalid("a party that is not a decentralized identifier")


def check_duration(v):
    if not (isinstance(v, int) and v >= 1):
        raise Invalid("a duration that is not a positive integer")


def check_checkers(v):
    """A bounty's checkers: a rule for each language (exchange/v1, Offers)."""
    if not isinstance(v, dict) or not v:
        raise Invalid("checkers that are not a non-empty map")
    for language, rule in v.items():
        from_text(language)
        if not isinstance(rule, dict) or set(rule) not in ({"any"}, {"all"}):
            raise Invalid("a rule that is neither any nor all")
        (links,) = rule.values()
        if not isinstance(links, list) or not links:
            raise Invalid("a rule that lists no checker")
        for link in links:
            check_link(link, "a checker")
        if any(not a.hash < b.hash for a, b in zip(links, links[1:])):
            raise Invalid("checkers not in strictly ascending order")


def rule_met(offer, language, passed):
    """Whether the offer's rule for `language` is met when exactly the checkers in `passed` pass
    an answer (exchange/v1, Acceptance)."""
    rule = offer["checkers"].get(text_form(language))
    if rule is None:
        return False
    if "any" in rule:
        return any(link.hash in passed for link in rule["any"])
    return all(link.hash in passed for link in rule["all"])


def accepts(offer, goal, construction, receipts, holder):
    """Whether the answer `construction` to `goal` is accepted by those of the check receipts
    `receipts`, each a check receipt or a check run, whose signatures verify under a key in
    `holder` (exchange/v1, Acceptance)."""
    goal_hash, results = content_hash(goal), {"passed": set(), "failed": set()}
    for receipt in receipts:
        if receipt["construction"].hash != construction or receipt["goal"].hash != goal_hash:
            continue
        try:
            signer = object_signer(receipt)
        except (Invalid, BadSignature):
            continue
        if signer in holder:
            results[receipt[RESULT_FIELD[receipt["type"]]]].add(receipt["checker"].hash)
    return rule_met(offer, goal["language"].hash, results["passed"] - results["failed"])


def check_offer(data):
    """The offer of a sale or of a bounty (exchange/v1, Offers)."""
    m = decode(data)
    sale = isinstance(m, dict) and {"price"} <= set(m) <= {"price", "arbiter"}
    posting = {"price", "holder", "log", "checkers"}
    bounty = isinstance(m, dict) and posting <= set(m) <= posting | {"expiry"}
    if not (sale or bounty):
        raise Invalid("neither an offer of a sale nor of a bounty")
    price = m["price"]
    if not isinstance(price, dict) or not price:
        raise Invalid("a price that is not a non-empty map")
    if not all(is_extension_name(u) and isinstance(a, int) for u, a in price.items()):
        raise Invalid("a price not of units and amounts")
    if "arbiter" in m:
        check_signer_key(m["arbiter"], "arbiter")
    if bounty:
        if len(price) != 1:
            raise Invalid("a bounty not priced in exactly one unit")
        check_party(m["holder"])
        check_hash(m["log"])
        check_checkers(m["checkers"])
        if "expiry" in m:
            check_duration(m["expiry"])
    return m


def is_bounty(envelope):
    data = extension_data(envelope, "exchange/v1")
    return envelope["payload"]["type"] == "solve" and data is not None and "log" in decode(data)


def check_terms(data):
    m = decode(data)
    if not isinstance(m, dict) or not {"host", "reveal"} <= set(m) <= {"host", "reveal", "clock"}:
        raise Invalid("not a map of host, reveal and an optional clock")
    check_signer_key(m["host"], "host")
    check_duration(m["reveal"])
    if "clock" in m and m["clock"] not in CLOCKS:
        raise Invalid("a clock that is not e0 to e9, or that states e3")
    return m


def check_entry(part):
    fields(part, "exchange/v1:entry", ("time", "body"), ("prev",))
    if not isinstance(part["time"], int):
        raise Invalid("a time that is not an integer")
    check_bytes(part["body"])
    if "prev" in part:
        check_hash(part["prev"])


def check_posted(part):
    """A commit, a reveal or a head (exchange/v1, Answers and Heads)."""
    kind = part["type"]
    if kind == "exchange/v1:commit":
        fields(part, kind, ("log", "digest"))
        check_hash(part["digest"])
    elif kind == "exchange/v1:reveal":
        fields(part, kind, ("log", "party", "goal", "construction"))
        check_party(part["party"])
        check_hash(part["goal"])
        if not isinstance(part["construction"], dict) or part["construction"].get("type") != "construction":
            raise Invalid("a reveal of something other than a construction")
        check_object(part["construction"])
    else:
        fields(part, kind, ("log", "size", "entry", "witness", "signature"))
        if not (isinstance(part["size"], int) and part["size"] >= 1):
            raise Invalid("a head of no entries")
        check_hash(part["entry"])
        check_signer_key(part["witness"], "witness")
        check_signatures(part["signature"], part["witness"])
    check_hash(part["log"])


def check_sealed(part):
    fields(part, "exchange/v1:sealed", ("construction", "ciphertext", "lock"), ("pay_to", "proof"))
    check_hash(part["construction"])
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
    check_signer_key(part["arbiter"], "arbiter")
    check_signatures(part["signature"], part["arbiter"])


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
    elif kind == "exchange/v1:entry" and envelope["payload"]["type"] == "response":
        check_entry(part)
        if "signed/v1" not in required:
            raise Invalid("an entry that does not require signed/v1")
    elif kind in POSTED and envelope["payload"]["type"] != "response":
        check_posted(part)
    elif kind == READ and envelope["payload"]["type"] != "response":
        fields(part, kind, ("log", "from"))
        check_hash(part["log"])
        if not isinstance(part["from"], int):
            raise Invalid("a from that is not an integer")
    elif kind == ENTRIES and envelope["payload"]["type"] == "response":
        fields(part, kind, ("log", "from", "entries"))
        check_hash(part["log"])
        if not isinstance(part["from"], int):
            raise Invalid("a from that is not an integer")
        if not isinstance(part["entries"], list):
            raise Invalid("entries that are not a list")
        for e in part["entries"]:
            check_bytes(e)
        if "signed/v1" not in required:
            raise Invalid("entries that do not require signed/v1")
    else:
        raise Invalid("an exchange/v1 call or result that exchange-v1.md does not define")


def sealed_content_hash(sealed):
    return sealed["construction"]


def open_sealed(sealed, key):
    """The construction, or why the opening fails (exchange/v1, Opening)."""
    if len(key) != 32 or multihash(key) != sealed["lock"]:
        return None, "lock"
    plaintext = aead_open(key, bytes(12), sealed_content_hash(sealed), sealed["ciphertext"])
    if plaintext is None:
        return None, "tag"
    if multihash(plaintext) != sealed["construction"]:
        return None, "construction"
    try:
        construction = decode(plaintext)
        check_object(construction)
    except Invalid:
        return None, "construction"
    if construction["type"] != "construction" or links(construction):
        return None, "construction"
    return construction, None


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
    """None if the requester accepts the response to the offer, else why not (exchange/v1,
    Processing by the Requester)."""
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(offer)):
        return "mismatch"
    result = payload["result"]
    if result["type"] != "exchange/v1:sealed":
        return None if result["type"] in ("construction", "failure") else "mismatch"
    if offer["payload"]["type"] != "solve" or extension_data(offer, "exchange/v1") is None:
        return "mismatch"
    if is_bounty(offer):
        return "mismatch"
    if signer(response) is None:
        return "signature"
    return None


def entry_outcome(call, response):
    """None if the sender of the call accepts the entry that answers it, else why not (exchange/v1,
    Appending)."""
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(call)):
        return "mismatch"
    if not (is_bounty(call) or call["payload"]["type"] in POSTED):
        return "mismatch"
    if payload["result"]["body"] != encode(call):
        return "mismatch"
    if signer(response) is None:
        return "signature"
    return None


def entries_outcome(call, response, host):
    """None if a reader of a log whose host's key is `host` accepts the entries that answer the
    read, else why not (exchange/v1, Reading by a Call)."""
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(call)):
        return "mismatch"
    read, entries = call["payload"], payload["result"]
    if read["type"] != READ:
        return "mismatch"
    if entries["log"] != read["log"] or entries["from"] != read["from"]:
        return "mismatch"
    if read["from"] == 0 and entries["entries"] and multihash(entries["entries"][0]) != read["log"]:
        return "mismatch"
    if signer(response) != host:
        return "signature"
    return None


def head_signed_bytes(head):
    return HEAD_PREFIX + encode({k: v for k, v in head.items() if k != "signature"})


def head_verifies(head, entries):
    """Whether a head verifies against the encodings of a log's first entries (exchange/v1, Heads)."""
    size = head["size"]
    return (
        bool(entries)
        and multihash(entries[0]) == head["log"]
        and size <= len(entries)
        and multihash(entries[size - 1]) == head["entry"]
        and verify_signatures(head["witness"], head_signed_bytes(head), head["signature"])
    )


class Rejected(Exception):
    """A log that its reader rejects (exchange/v1, Reading)."""


def read_log(encodings):
    """The name and terms of a log, and for each entry its time and the call or terms of its body."""
    entries = []
    for b in encodings:
        try:
            entry = decode(b)
            if not isinstance(entry, dict):
                raise Invalid("an entry that is not a map")
            check_entry(entry)
        except Invalid:
            raise Rejected("entry")
        entries.append(entry)
    try:
        if not entries or "prev" in entries[0]:
            raise Invalid("a first entry with a prev")
        terms = check_terms(entries[0]["body"])
    except Invalid:
        raise Rejected("terms")
    name, read = multihash(encodings[0]), [(entries[0]["time"], terms)]
    for at in range(1, len(entries)):
        entry, before = entries[at], entries[at - 1]
        if entry.get("prev") != multihash(encodings[at - 1]):
            raise Rejected("chain")
        if entry["time"] < before["time"]:
            raise Rejected("time")
        try:
            envelope = decode(entry["body"])
            check_envelope(envelope)
            check_exchange_message(envelope)
            call = envelope["payload"]
            if is_bounty(envelope):
                offer = decode(extension_data(envelope, "exchange/v1"))
                if signer(envelope) is None:
                    raise Invalid("an offer whose signature does not verify")
                call = {"type": "offer", "log": offer["log"], "offer": offer, "goal": content_hash(call["goal"])}
            elif call["type"] not in POSTED:
                raise Invalid("a call that a host does not append")
            if call["log"] != name:
                raise Invalid("a call for another log")
            if call["type"] == "exchange/v1:head" and not head_verifies(call, encodings[:at]):
                raise Invalid("a head that does not verify against the entries before it")
        except Invalid:
            raise Rejected("body")
        read.append((entry["time"], call))
    return name, terms, read


def log_answers(terms, read, accepted):
    """The accepted answers of a log, in order (exchange/v1, The Answers of a Log and Acceptance)."""
    answers = []
    for order, (time, call) in enumerate(read):
        if call.get("type") != "exchange/v1:commit":
            continue
        for at in range(order + 1, len(read)):
            revealed, reveal = read[at]
            if reveal["type"] == "exchange/v1:reveal" and multihash(encode(reveal)) == call["digest"]:
                if revealed - time <= terms["reveal"] and at in accepted:
                    answers.append(
                        {
                            "order": order,
                            "time": time,
                            "revealed": revealed,
                            "party": reveal["party"],
                            "goal": reveal["goal"],
                            "holes": accepted[at],
                        }
                    )
                break
    return answers


def first_answer(answers, goal, opened, above):
    """The first answer of an opening, with the time it closes at and each (answer, opening time) it
    pays, or None if the opening does not close (exchange/v1, Closing and Effort)."""
    best = None
    for a in answers:
        if a["goal"] != goal or a["time"] < opened or any(h in above + [goal] for h in a["holes"]):
            continue
        closes, paid = a["time"], [(a, opened)]
        for hole in a["holes"]:
            below = first_answer(answers, hole, a["revealed"], above + [goal])
            if below is None:
                break
            closes, paid = max(closes, below[0]), paid + below[1]
        else:
            if best is None or closes < best[0]:
                best = (closes, paid)
    return best


def payout(terms, read, position, accepted):
    """The state of a bounty as of the last entry read, the time it closed at, and its payments
    (exchange/v1, Payout)."""
    opened, bounty = read[position]
    offer = bounty["offer"]
    (amount,) = offer["price"].values()
    last, deadline = read[-1][0], terms["reveal"]
    expires = opened + offer["expiry"] if "expiry" in offer else None
    first = first_answer(log_answers(terms, read, accepted), bounty["goal"], opened, [])
    if first is not None and expires is not None and first[0] > expires:
        first = None
    if first is None:
        return ("expired" if expires is not None and last > expires + deadline else "open"), None, []
    closed, paid = first
    if last <= closed + deadline:
        return "open", None, []
    efforts = {}
    for a, at in paid:
        effort = 0 if a["party"] == offer["holder"] else a["time"] - at
        efforts[a["order"]] = (a["party"], efforts.get(a["order"], (None, 0))[1] + effort)
    total = sum(e for _, e in efforts.values())
    rows = [[order, party, e, amount * e // total if total else 0] for order, (party, e) in sorted(efforts.items())]
    if total:
        left = amount - sum(r[3] for r in rows)
        for r in sorted(rows, key=lambda r: (-(amount * r[2] % total), r[0]))[:left]:
            r[3] += 1
    return "settled", closed, rows


def run_exchange_log(directory):
    failures, vectors = [], json.loads((directory / "exchange-v1-log.json").read_text())["vectors"]
    for v in vectors:
        name = f"exchange-v1-log.json: {v['name']}"
        encodings = decode(bytes.fromhex(v["hex"]))
        try:
            log, terms, read = read_log(encodings)
            error = None
        except Rejected as e:
            error = str(e)
        if error != v.get("error") or (error is None) != v["valid"]:
            failures.append(f"{name}: read as {error}, not {v.get('error')}")
        elif v["kind"] == "log" and error is None:
            got = [text_form(log), terms["reveal"], terms.get("clock", "e3")]
            if got != [v["log"], v["reveal"], v["clock"]]:
                failures.append(f"{name}: name, reveal deadline or clock differs")
        elif v["kind"] == "payout":
            accepted = {int(at): [from_text(h) for h in holes] for at, holes in v["accepted"].items()}
            if "passed" in v:
                offer, language = read[v["bounty"]][1]["offer"], from_text(v["language"])
                met = {
                    int(at)
                    for at, passed in v["passed"].items()
                    if rule_met(offer, language, {from_text(c) for c in passed})
                }
                if met != set(accepted):
                    failures.append(f"{name}: the offer's rule accepts the reveals at {sorted(met)}")
            state, closed, rows = payout(terms, read, v["bounty"], accepted)
            payments = [dict(zip(("commit", "party", "effort", "amount"), r)) for r in rows]
            if [state, closed, payments] != [v["state"], v.get("closed"), v.get("payments", [])]:
                failures.append(f"{name}: {state} at {closed}, paying {payments}")
    return len(vectors), failures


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
    if not verify_signatures(result["arbiter"], ruling_signed_bytes(result), result["signature"]):
        return "signature"
    return None


def arbitrate(dispute, arbiter):
    """The request hash, sealed content hash, construction and opening error that a dispute's evidence
    establishes, or None if the arbiter responds with exchange/v1:evidence (exchange/v1, Processing
    by the Arbiter)."""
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
    construction, error = open_sealed(sealed, part["key"])
    return multihash(part["offer"]), sealed_content_hash(sealed), construction, error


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
        receiver = [key_of_text(v["receiver"])] if "receiver" in v else None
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
                secret = secret_key(v["secret_key"])
                if public_key_of(secret) != part["arbiter"]:
                    failures.append(f"{name}: not the secret key's public key")
                if sign_with(secret, message) != part["signature"]:
                    failures.append(f"{name}: ruling signature differs")
            if "head_signed_bytes" in v:
                part = exchange_part(envelope)
                message = head_signed_bytes(part)
                if message.hex() != v["head_signed_bytes"]:
                    failures.append(f"{name}: head signed bytes differ")
                secret = secret_key(v["secret_key"])
                if public_key_of(secret) != part["witness"]:
                    failures.append(f"{name}: not the secret key's public key")
                if sign_with(secret, message) != part["signature"]:
                    failures.append(f"{name}: head signature differs")
            if "digest" in v and text_form(multihash(encode(exchange_part(envelope)))) != v["digest"]:
                failures.append(f"{name}: digest of the reveal differs")
            continue
        if result is not None:
            failures.append(f"{name}: not a valid message")
            continue
        if kind == "acceptance":
            offer = check_offer(extension_data(envelope, "exchange/v1"))
            goal = decode(bytes.fromhex(v["goal"]))
            check_goal(goal)
            receipts = [decode(bytes.fromhex(r)) for r in v["receipts"]]
            for receipt in receipts:
                if receipt.get("type") not in RESULT_FIELD:
                    raise Invalid("neither a check receipt nor a check run")
                OBJECTS[receipt["type"]](receipt)
            holder = [key_of_text(k) for k in v["holder"]]
            if accepts(offer, goal, from_text(v["construction"]), receipts, holder) != v["accepted"]:
                failures.append(f"{name}: accepted is not {v['accepted']}")
        elif kind == "open":
            sealed = envelope["payload"]["result"]
            construction, error = open_sealed(sealed, bytes.fromhex(v["key"]))
            if error != v.get("error"):
                failures.append(f"{name}: opening {error}, not {v.get('error')}")
            elif construction is not None and text_form(content_hash(construction)) != v["construction"]:
                failures.append(f"{name}: construction differs")
        elif kind == "exchange":
            request = decode(bytes.fromhex(v["request"]))
            check_envelope(request)
            if envelope["payload"]["result"]["type"] == "exchange/v1:entry":
                got = entry_outcome(request, envelope)
            elif envelope["payload"]["result"]["type"] == ENTRIES:
                got = entries_outcome(request, envelope, key_of_text(v["host"]))
            elif request["payload"]["type"] == "exchange/v1:dispute":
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
            request, sealed_hash, construction, error = got
            if text_form(request) != v["request"] or text_form(sealed_hash) != v["construction"]:
                failures.append(f"{name}: request or construction differs")
            opened = construction is None or text_form(content_hash(construction)) == v["construction"]
            if error != v.get("opening") or not opened:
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
        check_receipt(part)
    else:
        raise Invalid("an execution/v1 call or result that execution-v1.md does not define")


def check_receipt(part):
    fields(
        part,
        "execution/v1:receipt",
        ("request", "response", "executor", "performed_at_ms", "signature"),
        ("attestation", "subcontracts"),
    )
    check_hash(part["request"])
    check_bytes(part["response"])
    if not isinstance(part["performed_at_ms"], int):
        raise Invalid("performed_at_ms is not an integer")
    check_signer_key(part["executor"], "executor")
    check_signatures(part["signature"], part["executor"])
    if "attestation" in part:
        check_bytes(part["attestation"])
        if part["attestation"] == b"":
            raise Invalid("an empty attestation")
    if "subcontracts" in part:
        if not isinstance(part["subcontracts"], list) or part["subcontracts"] == []:
            raise Invalid("subcontracts is not a non-empty array")
        for inner in part["subcontracts"]:
            check_receipt(inner)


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
    if not receipt_verifies(result):
        return "signature"
    return None


def receipt_verifies(receipt):
    """Whether the receipt's signature, and those of the receipts in its subcontracts, verify."""
    return verify_signatures(
        receipt["executor"], receipt_signed_bytes(receipt), receipt["signature"]
    ) and all(receipt_verifies(inner) for inner in receipt.get("subcontracts", []))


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
        receiver = [key_of_text(v["receiver"])] if "receiver" in v else None
        result = None
        try:
            check_execution_message(envelope, receiver)
            if v["kind"] == "exchange":
                request = decode(bytes.fromhex(v["request"]))
                check_envelope(request)
                earlier = [from_text(h) for h in v["earlier"]]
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
            if not receipt_verifies(part):
                failures.append(f"{name}: receipt signature does not verify")
            secret = secret_key(v["secret_key"])
            if public_key_of(secret) != part["executor"]:
                failures.append(f"{name}: not the secret key's public key")
            if sign_with(secret, message) != part["signature"]:
                failures.append(f"{name}: receipt signature differs")
    return len(vectors), failures


# --- effects/v1

OUTCOME_PREFIX = b"cronch/effects/v1/outcome\x00"
OPERATION_NAME = r"[a-z][a-z0-9_]*"


def effects_part(envelope):
    payload = envelope["payload"]
    part = payload["result"] if payload["type"] == "response" else payload
    kind = part.get("type")
    return part if isinstance(kind, str) and kind.startswith("effects/v1:") else None


def exact_keys(m, what, required, optional=()):
    """An untyped map with every required key and no undefined one."""
    if not isinstance(m, dict):
        raise Invalid(f"{what} is not a map")
    if not set(required) <= set(m) <= set(required) | set(optional):
        raise Invalid(f"{what} without a required key, or with an undefined key")


def check_operation(v):
    if not isinstance(v, str) or re.fullmatch(OPERATION_NAME, v) is None:
        raise Invalid("not an operation name")


def strictly_ascending(items):
    return all(a < b for a, b in zip(items, items[1:]))


def check_grant(grant):
    if not isinstance(grant, list):
        raise Invalid("a grant is not an array")
    for permission in grant:
        exact_keys(permission, "a permission", ("signature", "operations", "executor"), ("capability",))
        check_hash(permission["signature"])
        operations = permission["operations"]
        if not isinstance(operations, list) or operations == []:
            raise Invalid("operations are not a non-empty array")
        for operation in operations:
            check_operation(operation)
        if not strictly_ascending([encode(o) for o in operations]):
            raise Invalid("operations not in strictly ascending order of their encodings")
        check_signer_key(permission["executor"], "executor")
        if "capability" in permission:
            check_bytes(permission["capability"])
    if not strictly_ascending([p["signature"] for p in grant]):
        raise Invalid("permissions not in strictly ascending order of signature")


def check_failure(m):
    if not isinstance(m, dict) or m.get("type") != "failure":
        raise Invalid("not a failure")
    check_result(m)


def check_outcome(part):
    fields(
        part,
        "effects/v1:outcome",
        ("request", "program", "end", "transcript", "spent", "runner", "signature"),
    )
    check_hash(part["request"])
    check_hash(part["program"])
    end = part["end"]
    if not isinstance(end, dict) or len(end) != 1:
        raise Invalid("an end that is not one of result or stopped")
    if "stopped" in end:
        check_failure(end["stopped"])
    elif "result" not in end:
        raise Invalid("an end that is not one of result or stopped")
    head = part["transcript"]
    exact_keys(head, "a tree head", ("size", "root"))
    if not isinstance(head["size"], int) or head["size"] < 0:
        raise Invalid("a tree head's size is not an unsigned integer")
    if not isinstance(head["root"], bytes) or len(head["root"]) != 32:
        raise Invalid("a tree head's root is not 32 bytes")
    spent = part["spent"]
    if not isinstance(spent, dict):
        raise Invalid("spent is not a map")
    for unit, amount in spent.items():
        if not is_extension_name(unit):
            raise Invalid("not a unit")
        if not isinstance(amount, int) or amount < 0:
            raise Invalid("an amount that is not an unsigned integer")
    check_signer_key(part["runner"], "runner")
    check_signatures(part["signature"], part["runner"])


def check_effects_message(envelope, receiver):
    part = effects_part(envelope)
    if part is None:
        return
    kind = part["type"]
    if kind == "effects/v1:run":
        fields(part, kind, ("program", "input", "grant"))
        check_hash(part["program"])
        check_grant(part["grant"])
        if "signed/v1" not in envelope["required"]:
            raise Invalid("a run that does not require signed/v1")
        if receiver is not None:
            check_signed(envelope, receiver)
    elif kind == "effects/v1:outcome":
        check_outcome(part)
    else:
        raise Invalid("an effects/v1 call or result that effects-v1.md does not define")


def outcome_signed_bytes(outcome):
    return OUTCOME_PREFIX + encode({k: v for k, v in outcome.items() if k != "signature"})


def effects_outcome(request, response):
    payload = response["payload"]
    if payload["type"] != "response" or payload["request"] != multihash(encode(request)):
        return "mismatch"
    run = request["payload"]
    result = payload["result"]
    if result["type"] == "failure":
        return None
    if result["type"] != "effects/v1:outcome" or run.get("type") != "effects/v1:run":
        return "mismatch"
    if result["request"] != payload["request"]:
        return "request"
    if result["program"] != run["program"]:
        return "program"
    if not verify_signatures(result["runner"], outcome_signed_bytes(result), result["signature"]):
        return "signature"
    return None


def check_transcript_entry(entry):
    kind = entry.get("type") if isinstance(entry, dict) else None
    if kind == "effects/v1:started":
        fields(entry, kind, ("run", "program", "input"))
        check_hash(entry["run"])
        check_hash(entry["program"])
    elif kind == "effects/v1:requested":
        fields(entry, kind, ("signature", "operation", "args"))
        check_hash(entry["signature"])
        check_operation(entry["operation"])
    elif kind == "effects/v1:answered":
        fields(entry, kind, ("response",), ("receipt",))
        if "receipt" in entry:
            check_receipt(entry["receipt"])
    elif kind == "effects/v1:halted":
        fields(entry, kind, ("result",))
    elif kind == "effects/v1:stopped":
        fields(entry, kind, ("reason",))
        check_failure(entry["reason"])
    else:
        raise Invalid("not a transcript entry")


def merkle_tree_hash(leaves):
    """RFC 9162, Section 2.1.1."""
    if not leaves:
        return hashlib.sha256(b"").digest()
    if len(leaves) == 1:
        return hashlib.sha256(b"\x00" + leaves[0]).digest()
    k = 1
    while 2 * k < len(leaves):
        k *= 2
    return hashlib.sha256(b"\x01" + merkle_tree_hash(leaves[:k]) + merkle_tree_hash(leaves[k:])).digest()


def run_effects(directory):
    failures, vectors = [], json.loads((directory / "effects-v1.json").read_text())["vectors"]
    for v in vectors:
        name = f"effects-v1.json: {v['name']}"
        if v["kind"] in ("tree", "transcript"):
            leaves = [bytes.fromhex(x) for x in v.get("leaves", v.get("entries", []))]
            result = None
            if v["kind"] == "transcript":
                try:
                    for leaf in leaves:
                        entry = decode(leaf)
                        check_transcript_entry(entry)
                        if encode(entry) != leaf:
                            raise Invalid("not canonical")
                except Invalid:
                    result = "invalid"
            if not v["valid"]:
                if result != v["error"]:
                    failures.append(f"{name}: outcome {result}, not {v['error']}")
                continue
            if result is not None:
                failures.append(f"{name}: rejected a valid vector ({result})")
                continue
            head = {"size": len(leaves), "root": merkle_tree_hash(leaves).hex()}
            if head != v["head"]:
                failures.append(f"{name}: head {head}, not {v['head']}")
            continue
        b = bytes.fromhex(v["hex"])
        try:
            envelope = decode(b)
            check_envelope(envelope)
        except Invalid:
            failures.append(f"{name}: not a valid envelope")
            continue
        receiver = [key_of_text(v["receiver"])] if "receiver" in v else None
        result = None
        try:
            check_effects_message(envelope, receiver)
            if v["kind"] == "exchange":
                request = decode(bytes.fromhex(v["request"]))
                check_envelope(request)
                check_effects_message(request, None)
                result = effects_outcome(request, envelope)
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
        part = effects_part(envelope)
        if "outcome_signed_bytes" in v:
            message = outcome_signed_bytes(part)
            if message.hex() != v["outcome_signed_bytes"]:
                failures.append(f"{name}: outcome signed bytes differ")
            if not verify_signatures(part["runner"], message, part["signature"]):
                failures.append(f"{name}: outcome signature does not verify")
            secret = secret_key(v["secret_key"])
            if public_key_of(secret) != part["runner"]:
                failures.append(f"{name}: not the secret key's public key")
            if sign_with(secret, message) != part["signature"]:
                failures.append(f"{name}: outcome signature differs")
    return len(vectors), failures


# --- inclusion/v1


class Unproven(Invalid):
    """A well-formed proof that is invalid for its subject."""


def check_proof(m):
    """A proof's objects, from the root, without the subject."""
    fields(m, "inclusion_proof", ("path",))
    if not isinstance(m["path"], list):
        raise Invalid("path is not an array")
    objects = []
    for item in m["path"]:
        check_bytes(item)
        o = decode(item)
        check_object(o)
        objects.append(o)
    return objects


def check_request(m):
    fields(m, "inclusion_request", ("root",))
    check_hash(m["root"])


def proof_root(proof, subject):
    """The root of a well-formed proof for a subject, or Unproven."""
    objects = check_proof(proof) + [subject]
    digests = [content_hash(o) for o in objects]
    for i in range(len(objects) - 1):
        if digests[i + 1] not in links(objects[i]):
            raise Unproven(f"object {i} does not link to the next")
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
            if "hash" in v:
                expect(text_form(multihash(b)) == v["hash"], name, "content hash differs")
            if "links" in v:
                found = [text_form(h) for h in links(value)]
                expect(found == v["links"], name, "links differ")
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
            if result.get("type") == "failure" and result.get("reason") == "missing":
                try:
                    hashes, discard = lacks(result), None
                except Invalid:
                    hashes, discard = None, True
                expect(v.get("missing") == hashes, name, "missing differs")
                expect(v.get("discard") == discard, name, "discard differs")
    for file, namespace, check in (
        ("deadline-v1.json", "deadline/v1", lambda e: check_deadline_data(extension_data(e, "deadline/v1"))),
        ("signed-v1.json", "signed/v1", check_signed),
    ):
        for v in json.loads((directory / file).read_text())["vectors"]:
            total += 1
            name, b = f"{file}: {v['name']}", bytes.fromhex(v["hex"])
            if namespace == "signed/v1":
                keys = [v["receiver"]] if "receiver" in v else []
                receiver = [key_of_text(k) for k in keys]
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
                expect(key_text(key) == v["key"], name, "key differs")
                secret = secret_key(v["secret_key"])
                expect(public_key_of(secret) == key, name, "not the secret key's public key")
                expect(sign_with(secret, message) == signature, name, "signature differs")
            if "request_hash" in v:
                expect(text_form(multihash(b)) == v["request_hash"], name, "request hash differs")
    return total, failures


# --- The HTTP transport


def ascending(items):
    encoded = [encode(i) for i in items]
    if any(not a < b for a, b in zip(encoded, encoded[1:])):
        raise Invalid("a list not in strictly ascending order")


LOOPBACK = re.compile(r"(127\.0\.0\.1|\[::1\]|localhost)(:[0-9]+)?")


def check_endpoint(endpoint):
    if not isinstance(endpoint, str):
        raise Invalid("an endpoint that is not text")
    scheme, _, rest = endpoint.partition("://")
    authority = re.split(r"[/?#]", rest, maxsplit=1)[0]
    if scheme == "https" and authority != "":
        return
    if scheme == "http" and LOOPBACK.fullmatch(authority):
        return
    raise Invalid("an endpoint that is neither https nor http on a loopback authority")


def check_descriptor(m):
    fields(
        m, "node", ("endpoint", "versions", "extensions", "languages", "keys", "max_message_bytes"), ("logs",)
    )
    check_endpoint(m["endpoint"])
    size = m["max_message_bytes"]
    if not isinstance(size, int) or size < 0:
        raise Invalid("a max_message_bytes that is not an unsigned integer")
    lists = {k: m[k] for k in ("versions", "extensions", "languages", "keys")}
    if not all(isinstance(v, list) for v in lists.values()):
        raise Invalid("a descriptor field that is not a list")
    if not lists["versions"] or not all(isinstance(v, int) for v in lists["versions"]):
        raise Invalid("versions are not a non-empty list of integers")
    if not all(isinstance(e, str) and is_namespace(e) for e in lists["extensions"]):
        raise Invalid("an extension that is not a namespace")
    for language in lists["languages"]:
        check_link(language, "a language")
    for k in lists["keys"]:
        check_signer_key(k)
    for items in lists.values():
        ascending(items)
    if "logs" in m:
        check_hash_set(m["logs"])
        if not m["logs"]:
            raise Invalid("logs that list no log")
        if "exchange/v1" not in m["extensions"]:
            raise Invalid("logs without exchange/v1 among the extensions")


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
        stated = {k: sorted(m[k]) for k in ("versions", "extensions")}
        stated["languages"] = sorted(text_form(link.hash) for link in m["languages"])
        stated["keys"] = sorted(key_text(k) for k in m["keys"])
        stated["logs"] = sorted(text_form(h) for h in m.get("logs", []))
        if (
            m["endpoint"] != v["endpoint"]
            or m["max_message_bytes"] != v["max_message_bytes"]
            or any(stated[k] != sorted(v[k]) for k in stated)
        ):
            failures.append(f"{name}: the descriptor's fields")
    return len(vectors), failures


# --- The Lean 4 language definition (spec/languages/lean4.md)


LEAN_NAME = re.compile(rb"bafyrei")


SPEC = pathlib.Path(__file__).parent / "../spec"


def family_object(name, file=None):
    """The family `name` that spec/languages defines: its forms are the bytes of its CDDL."""
    return {"type": "language_family", "name": name, "forms": (SPEC / f"languages/{file or name}.cddl").read_text()}


def language_object(family, prelude):
    return {"type": "language", "family": Link(content_hash(family_object(family))), "prelude": prelude}


def lean_builtin_names():
    """The built-ins and their roles, in order (lean4, Appendix A)."""
    spec = (SPEC / "languages/lean4.md").read_text()
    table = spec[spec.index("## Appendix A."):]
    return [(m.group(1), m.group(2)) for m in re.finditer(r"^\| `([^`]+)` \| (\w+) \|$", table, re.M)]


LEAN_BUILTINS = lean_builtin_names()


def lean_later_names():
    """The built-ins that follow in the family with facts: (minor version of the first format that has
    it, name, role), in order (lean4-facts, Appendix B)."""
    spec = (SPEC / "languages/lean4-facts.md").read_text()
    rows = re.findall(r"^\| `([^`]+)` \| (\w+) \| `3\.(\d+)\.0` \|$", spec[spec.index("## Appendix B."):], re.M)
    return [(int(since), n, role) for n, role, since in rows]


LEAN_LATER = lean_later_names()
# The built-ins that each kind of literal names, in each family.
LEAN_LITERALS = {
    "lean4": {"nat": ["Nat"], "str": ["String.ofList", "Char.ofNat"]},
    "lean4-facts": {"nat": ["Nat"], "str": ["String.ofList", "Char.ofNat", "ByteArray", "UInt8.ofNat"],
                    "bytes": ["ByteArray", "UInt8.ofNat"]},
}


def lean_names_of(format):
    """The rows (name, role) of the table of a release whose exports have this format version."""
    if lean_family_of_format(format) == "lean4":
        return list(LEAN_BUILTINS)
    return list(LEAN_BUILTINS) + [(n, role) for since, n, role in LEAN_LATER if since <= int(format.split(".")[1])]


# The two families of Lean 4, by the name of their specification: lean4, and lean4-facts, whose
# definitions carry the facts that Lean states.
LEAN_FAMILIES = {name: family_object("lean4", name) for name in ("lean4", "lean4-facts")}


def lean_language_object(table, family="lean4"):
    """The language of `family` whose built-in table is `table`: (name, role, reference) rows."""
    rows = [[n, role, ref] for n, role, ref in table]
    return {"type": "language", "family": Link(content_hash(LEAN_FAMILIES[family])),
            "prelude": {"type": "lean4/builtins", "table": rows}}


LEAN_BASES = {family: lean_language_object([], family) for family in LEAN_FAMILIES}

# The languages of lean4 met so far, by content hash: their built-in tables, and their families. A
# base language's table is empty; a release's is added when translation computes it (lean4,
# Translation).
LEAN_LANGUAGES = {content_hash(base): [] for base in LEAN_BASES.values()}
LEAN_FAMILY_OF = {content_hash(base): family for family, base in LEAN_BASES.items()}


def lean_register(language):
    """Adds a language object of lean4 to LEAN_LANGUAGES, and returns its content hash."""
    prelude = language["prelude"]
    family = [f for f, o in LEAN_FAMILIES.items() if language["family"] == Link(content_hash(o))]
    if not family or set(prelude) != {"type", "table"} or prelude["type"] != "lean4/builtins":
        raise Invalid("a language that isn't one of lean4's")
    rows = prelude["table"]
    named = [(r[0], r[1]) for r in rows]
    more = named[len(LEAN_BUILTINS):] if family[0] == "lean4-facts" else []
    if any(not n or role not in ("kernel", "block") for n, role in more) or len(set(n for n, _ in named)) != len(named) \
            or rows and named[:len(named) - len(more)] != [(n, role) for n, role in LEAN_BUILTINS]:
        raise Invalid("a built-in table that doesn't list the built-ins")
    h = content_hash(language)
    LEAN_LANGUAGES[h] = [(r[0], r[1], r[2]) for r in rows]
    LEAN_FAMILY_OF[h] = family[0]
    return h


def lean_version(language):
    """The language of lean4 that the link `language` names, or Invalid."""
    if not isinstance(language, Link) or language.hash not in LEAN_LANGUAGES:
        raise Invalid("a language that isn't a known language of lean4")
    return {"table": LEAN_LANGUAGES[language.hash]}


def lean_table(language):
    return lean_version(language)["table"]


def lean_is_base(language, checker):
    """Whether `language` is the base language of the family of `checker`."""
    return language == Link(content_hash(LEAN_BASES[LEAN_FAMILY_OF[checker.hash]]))


def lean_text(text):
    if text == "":
        raise Invalid("empty Lean text")
    if any((ord(c) < 0x20 or ord(c) == 0x7F) and c not in "\t\n" for c in text):
        raise Invalid("a control character in Lean text")
    if text[0] in " \t\n" or text[-1] in " \t\n":
        raise Invalid("Lean text that begins or ends with whitespace")
    return text


def text_names(text):
    """The content hashes that a dafny, lean4, rocq or verus text names: each occurrence of
    `bafyrei` that does not continue an identifier begins one."""
    b = text.encode()
    names = set()
    for match in LEAN_NAME.finditer(b):
        start = match.start()
        if start > 0 and (chr(b[start - 1]).isascii() and (chr(b[start - 1]).isalnum() or b[start - 1] in b"_'")):
            raise Invalid("a name that continues an identifier")
        names.add(from_text(b[start : start + 59].decode(errors="replace")))
    return names


def check_named(text, refs):
    """That `refs` holds exactly one reference for each name of `text`."""
    named = [r[1].hash for r in refs]
    if set(named) != text_names(text) or len(set(named)) != len(named):
        raise Invalid("links that aren't the names of the text")


def lean_source_ref(r):
    """A `goal` or `value` reference of a source form's links."""
    if isinstance(r, list) and len(r) == 2 and r[0] == "goal" and isinstance(r[1], Link):
        return
    if isinstance(r, list) and len(r) == 3 and r[0] == "value" and all(isinstance(x, Link) for x in r[1:]):
        return
    raise Invalid("a source link that is neither a goal nor a value reference")


def lean_source(value, version):
    """A source form's (release, text, links), checked against `version`."""
    if set(value) != {"type", "release", "text", "links"}:
        raise Invalid("a source form without exactly its keys")
    if not isinstance(value["release"], str) or not isinstance(value["text"], str):
        raise Invalid("a source form whose fields are not text")
    text = lean_text(value["text"])
    refs = value["links"]
    if not isinstance(refs, list):
        raise Invalid("links that are not a list")
    for r in refs:
        lean_source_ref(r)
    ascending(refs)
    check_named(text, refs)
    return value["release"], text, refs


def lean_read(value, version):
    """A form as ("source", release, text, links), or a checked kernel form as ("kernel", map)."""
    if not isinstance(value, dict):
        raise Invalid("a lean4 item that is not a form")
    if value.get("type") == "lean4/source":
        return ("source",) + lean_source(value, version)
    lean_kernel(value)
    return ("kernel", value)


LEAN_KEYS = {
    "lean4/expr": (),
    "lean4/def": ("ty", "value", "hints"),
    "lean4/opaque": ("name", "ty", "value"),
    "lean4/axiom": ("name", "ty"),
    "lean4/inductive": ("params", "types", "recs"),
    "lean4/quot": ("consts",),
}


def lean_exact(m, keys):
    if not isinstance(m, dict) or set(m) != set(keys):
        raise Invalid("a map without exactly the keys of its kind")
    for k in keys:
        if k == "name":
            lean_name(m[k])
        elif k not in ("type", "levels", "exprs", "types", "recs", "consts", "ctors", "rules", "ctor", "hints", "facts"):
            if not isinstance(m[k], int):
                raise Invalid(f"{k} that is not an unsigned integer")


def lean_name(n):
    """A Lean name: its components, each a text string or an unsigned integer."""
    if not (isinstance(n, list) and n and all(isinstance(p, str) or (type(p) is int and p >= 0) for p in n)):
        raise Invalid("a name that is not a list of components")


def lean_ref(r):
    """A reference."""
    shapes = {
        "def": (Link,),
        "member": (Link, int),
        "self": (int,),
        "goal": (Link,),
        "value": (Link, Link),
    }
    if not (isinstance(r, list) and r and r[0] in shapes and len(r) == len(shapes[r[0]]) + 1):
        raise Invalid("a reference that is not lean4's")
    if not all(isinstance(x, t) for x, t in zip(r[1:], shapes[r[0]])):
        raise Invalid("a reference whose parts are not links and positions")


def lean_literal_ref(r):
    """Whether `r` may be a literal's built-in: a reference that is not a goal's or a value's."""
    lean_ref(r)
    return r[0] not in ("goal", "value")


def lean_fact_leaves(facts):
    """The facts of a map that hold no others, in the ascending bytewise order of their fields."""
    def go(f):
        if isinstance(f, list) and f[0] == "list":
            return [x for g in f[1] for x in go(g)]
        return lean_fact_leaves(f[1]) if isinstance(f, list) and f[0] == "map" else [f]
    return [x for k in sorted(facts) for x in go(facts[k])]


def lean_fact_roots(facts):
    return [f[1] for f in lean_fact_leaves(facts) if isinstance(f, list) and f[0] in ("level", "expr")]


def lean_fact_refs(facts):
    return [f[1] for f in lean_fact_leaves(facts) if isinstance(f, list) and f[0] == "name"]


def lean_fact_check(f):
    """The shape of a fact (lean4-facts, Facts)."""
    if isinstance(f, str) or f in (0, 1):
        return
    if not (isinstance(f, list) and len(f) == 2 and f[0] in ("nat", "name", "level", "expr", "list", "map")):
        raise Invalid("a fact of no kind")
    tag, v = f
    if tag == "name":
        lean_ref(v)
    elif tag == "list":
        if not isinstance(v, list):
            raise Invalid("a fact of no kind")
        for g in v:
            lean_fact_check(g)
    elif tag == "map":
        lean_facts_check(v)
    elif not isinstance(v, int):
        raise Invalid("a fact of no kind")


def lean_facts_check(facts):
    if not isinstance(facts, dict):
        raise Invalid("facts that aren't a map")
    for f in facts.values():
        lean_fact_check(f)


def lean_records(k):
    """The kind of record in an export that each constant a definition declares is."""
    if k["type"] == "lean4/inductive":
        return (["types"] * len(k["types"]) + ["ctors" for t in k["types"] for _ in t["ctors"]]
                + ["recs"] * len(k["recs"]))
    if k["type"] == "lean4/quot":
        return ["quot"] * len(k["consts"])
    return [k["type"].removeprefix("lean4/")]


def lean_parts(k):
    """(universe parameters, roots) of each part, in order: the item's, then each constant's facts."""
    uparams = lean_members(k) or [k["uparams"]]
    return lean_item_parts(k) + [(n, lean_fact_roots(f)) for n, f in zip(uparams, k.get("facts", []))]


def lean_item_parts(k):
    t = k["type"]
    if t == "lean4/expr":
        return [(k["uparams"], [len(k["exprs"]) - 1])]
    if t in ("lean4/def", "lean4/opaque"):
        return [(k["uparams"], [k["ty"], k["value"]])]
    if t == "lean4/axiom":
        return [(k["uparams"], [k["ty"]])]
    if t == "lean4/quot":
        return [(c["uparams"], [c["ty"]]) for c in k["consts"]]
    roots = [ty["ty"] for ty in k["types"]] + [c["ty"] for ty in k["types"] for c in ty["ctors"]]
    return [(k["uparams"], roots)] + [
        (r["uparams"], [r["ty"]] + [rule["rhs"] for rule in r["rules"]]) for r in k["recs"]
    ]


def lean_members(k):
    if k["type"] == "lean4/inductive":
        n = len(k["types"]) + sum(len(t["ctors"]) for t in k["types"])
        return [k["uparams"]] * n + [r["uparams"] for r in k["recs"]]
    if k["type"] == "lean4/quot":
        return [c["uparams"] for c in k["consts"]]
    return []


def lean_refs(k):
    out = [rule["ctor"] for r in k.get("recs", []) for rule in r["rules"]]
    out += [r for f in k.get("facts", []) for r in lean_fact_refs(f)]
    return out + [r for n in k["exprs"] for r in lean_node_refs(n)]


def lean_node_refs(n):
    """The references of an expression node: a constant's, or the built-ins a literal names."""
    if n[0] in ("const", "proj", "nat"):
        return [n[1] if n[0] != "nat" else n[2]]
    if n[0] in ("str", "bytes"):
        return n[2:]
    return []


def lean_hashes(k):
    """The content hashes that a kernel form's references link to."""
    return {x.hash for r in lean_refs(k) for x in r[1:] if isinstance(x, Link)}


def lean_reach(k, roots):
    levels, exprs = [False] * len(k["levels"]), [False] * len(k["exprs"])
    for r in roots:
        exprs[r] = True
    for i in reversed(range(len(exprs))):
        if exprs[i]:
            n = k["exprs"][i]
            if n[0] == "sort":
                levels[n[1]] = True
            elif n[0] == "const":
                for l in n[2]:
                    levels[l] = True
            elif n[0] in ("app", "lam", "forall", "let"):
                for j in n[1:]:
                    exprs[j] = True
            elif n[0] == "proj":
                exprs[n[3]] = True
    for i in reversed(range(len(levels))):
        if levels[i] and k["levels"][i][0] in ("succ", "max", "imax"):
            for j in k["levels"][i][1:]:
                levels[j] = True
    return levels, exprs


def lean_canonical(k, roots, at=None):
    """The canonical table of the nodes that `roots` reach (lean4, Tables). If `at` is a list,
    the index of each root in that table is appended to it."""
    levels, level_at, exprs, expr_at = [], {}, [], {}
    level_memo, expr_memo = {}, {}

    def add(table, at, node):
        key = encode(node)
        if key not in at:
            at[key] = len(table)
            table.append(node)
        return at[key]

    def level(i):
        stack = [(i, False)]
        while stack:
            j, done = stack.pop()
            if j in level_memo:
                continue
            n = k["levels"][j]
            kids = n[1:] if n[0] in ("succ", "max", "imax") else []
            if not done:
                stack.append((j, True))
                stack.extend((c, False) for c in reversed(kids))
                continue
            node = [n[0]] + [level_memo[c] for c in kids] if kids else list(n)
            level_memo[j] = add(levels, level_at, node)

    for root in roots:
        stack = [(root, False)]
        while stack:
            j, done = stack.pop()
            if j in expr_memo:
                continue
            n = k["exprs"][j]
            kids = {"app": n[1:], "lam": n[1:], "forall": n[1:], "let": n[1:], "proj": n[3:]}.get(n[0], [])
            if not done:
                if n[0] == "sort":
                    level(n[1])
                elif n[0] == "const":
                    for l in n[2]:
                        level(l)
                stack.append((j, True))
                stack.extend((c, False) for c in reversed(kids))
                continue
            if n[0] == "sort":
                node = ["sort", level_memo[n[1]]]
            elif n[0] == "const":
                node = ["const", n[1], [level_memo[l] for l in n[2]]]
            elif n[0] == "proj":
                node = ["proj", n[1], n[2], expr_memo[n[3]]]
            elif kids:
                node = [n[0]] + [expr_memo[c] for c in kids]
            else:
                node = list(n)
            expr_memo[j] = add(exprs, expr_at, node)
        if at is not None:
            at.append(expr_memo[root])
    return levels, exprs


LEAN_ANNOTATIONS = {"optParam": 2, "autoParam": 2, "outParam": 1, "semiOutParam": 1}


def lean_derived_recursors(k, language):
    """The block `k` with its recursors as Lean's kernel derives them under composition's names
    (lean4, Kernel Composition): the four annotations stripped from the binders it lists."""
    arity = {}
    for n, _, ref in lean_table(language):
        if n in LEAN_ANNOTATIONS:
            arity.setdefault(encode(ref), LEAN_ANNOTATIONS[n])
    exprs = [list(n) for n in k["exprs"]]
    if not any(n[0] == "const" and encode(n[1]) in arity for n in exprs):
        return k
    index = {encode(n): i for i, n in enumerate(exprs)}

    def add(node):
        key = encode(node)
        if key not in index:
            index[key] = len(exprs)
            exprs.append(node)
        return index[key]

    def unapply(e):
        args = []
        while exprs[e][0] == "app":
            args.insert(0, exprs[e][2])
            e = exprs[e][1]
        return e, args

    def strip(e):
        while True:
            head, args = unapply(e)
            n = exprs[head]
            if n[0] == "const" and arity.get(encode(n[1])) == len(args):
                e = args[0]
            else:
                return e

    def rebuild(e, kind, count, depth, domain, body):
        """`e` with its first `count` binders of `kind` (all if None) each given
        `domain(position, binders in scope, type)`, and its body `body(binders in scope, body)`."""
        types = []
        while (count is None or len(types) < count) and exprs[e][0] == kind:
            types.append(exprs[e][1])
            e = exprs[e][2]
        out = body(depth + len(types), e)
        new = [domain(i, depth + i, t) for i, t in enumerate(types)]
        for t in reversed(new):
            out = add([kind, t, out])
        return out

    def every(e, kind):
        return rebuild(e, kind, None, 0, lambda i, d, t: strip(t), lambda d, b: b)

    def minor(e, motives, depth):
        def domain(i, depth, t):
            t = strip(t)
            end, inner = t, 0
            while exprs[end][0] == "forall":
                end, inner = exprs[end][2], inner + 1
            head = exprs[unapply(end)[0]]
            scope = depth + inner
            if head[0] == "bvar" and head[1] < scope and motives[0] <= scope - 1 - head[1] < motives[1]:
                return every(t, "forall")
            return t
        return rebuild(e, "forall", None, depth, domain, lambda d, b: b)

    def outer(e, kind, r, rest, body):
        p = k["params"]
        motives = (p, p + r["motives"])
        minors = p + r["motives"] + r["minors"]

        def domain(i, depth, t):
            t = strip(t)
            if motives[0] <= i < motives[1]:
                return every(t, "forall")
            if motives[1] <= i < minors:
                return minor(t, motives, depth)
            return t
        return rebuild(e, kind, minors + rest, 0, domain, body)

    def rule_body(depth, b):
        head, args = unapply(b)
        out = head
        for a in args:
            out = add(["app", out, every(a, "lam") if exprs[a][0] == "lam" else a])
        return out

    recs = []
    for r in k["recs"]:
        ty = outer(r["ty"], "forall", r, r["indices"] + 1, lambda d, b: b)
        rules = [dict(rule, rhs=outer(rule["rhs"], "lam", r, rule["fields"], rule_body)) for rule in r["rules"]]
        recs.append(dict(r, ty=ty, rules=rules))
    out = dict(k, exprs=exprs, recs=recs)
    roots = [root for _, rs in lean_parts(out) for root in rs]
    at = []
    out["levels"], out["exprs"] = lean_canonical(out, roots, at)
    at = iter(at)
    types = [dict(t) for t in k["types"]]
    for t in types:
        t["ty"] = next(at)
    for t in types:
        t["ctors"] = [dict(c) for c in t["ctors"]]
        for c in t["ctors"]:
            c["ty"] = next(at)
    for r in recs:
        r["ty"] = next(at)
        r["rules"] = [dict(rule, rhs=next(at)) for rule in r["rules"]]
    out["types"] = types
    if "facts" in k:
        def move(f):
            if not isinstance(f, list) or f[0] in ("nat", "name"):
                return f
            if f[0] == "list":
                return ["list", [move(g) for g in f[1]]]
            return ["map", moved(f[1])] if f[0] == "map" else [f[0], next(at)]

        def moved(facts):
            return {n: move(facts[n]) for n in sorted(facts)}
        out["facts"] = [moved(f) for f in k["facts"]]
    return out


def lean_kernel(k):
    """Checks a kernel form (lean4, Well-formedness: rules 1 and 2, as far as the form shows
    them)."""
    kind = k.get("type")
    if kind not in LEAN_KEYS:
        raise Invalid("a typed form that is not lean4's")
    facts = kind != "lean4/expr" and "facts" in k
    lean_exact(k, ("type", "uparams", "levels", "exprs") + LEAN_KEYS[kind] + (("facts",) if facts else ()))
    if not isinstance(k["levels"], list) or not isinstance(k["exprs"], list):
        raise Invalid("a table that is not two lists")
    for i, n in enumerate(k["levels"]):
        ok = isinstance(n, list) and n and (
            n == ["zero"]
            or (n[0] == "succ" and len(n) == 2 and isinstance(n[1], int) and n[1] < i)
            or (n[0] in ("max", "imax") and len(n) == 3 and all(isinstance(x, int) and x < i for x in n[1:]))
            or (n[0] == "param" and len(n) == 2 and isinstance(n[1], int))
        )
        if not ok:
            raise Invalid("a level node that is not lean4's")
    nl = len(k["levels"])
    # A definition without facts is in the family whose literals have fixed references. An expression
    # doesn't say its family, and composition finds a wrong one.
    fixed = kind != "lean4/expr" and not facts
    for i, n in enumerate(k["exprs"]):
        if not (isinstance(n, list) and n and isinstance(n[0], str)):
            raise Invalid("an expression node that is not lean4's")
        earlier = lambda xs: all(isinstance(x, int) and x < i for x in xs)
        shape = {
            "bvar": lambda: len(n) == 2 and isinstance(n[1], int),
            "sort": lambda: len(n) == 2 and isinstance(n[1], int) and n[1] < nl,
            "const": lambda: len(n) == 3 and lean_ref(n[1]) is None and isinstance(n[2], list)
            and all(isinstance(l, int) and l < nl for l in n[2]),
            "app": lambda: len(n) == 3 and earlier(n[1:]),
            "lam": lambda: len(n) == 3 and earlier(n[1:]),
            "forall": lambda: len(n) == 3 and earlier(n[1:]),
            "let": lambda: len(n) == 4 and earlier(n[1:]),
            "nat": lambda: len(n) == 3 and isinstance(n[1], str) and re.fullmatch(r"0|[1-9][0-9]*", n[1]) is not None
            and lean_literal_ref(n[2]),
            "str": lambda: (len(n) == 4 if fixed else len(n) >= 4) and isinstance(n[1], str)
            and all(lean_literal_ref(r) for r in n[2:]),
            "bytes": lambda: not fixed and len(n) >= 4 and isinstance(n[1], bytes)
            and all(lean_literal_ref(r) for r in n[2:]),
            "proj": lambda: len(n) == 4 and lean_ref(n[1]) is None and isinstance(n[2], int) and earlier(n[3:]),
        }.get(n[0])
        if shape is None or not shape():
            raise Invalid("an expression node that is not lean4's")
    if kind == "lean4/expr" and not k["exprs"]:
        raise Invalid("an empty expression")
    if kind == "lean4/def":
        h = k["hints"]
        if not (isinstance(h, int) or h in ("opaque", "abbrev")):
            raise Invalid("a hint that is none of Lean's")
    if kind == "lean4/inductive":
        if not isinstance(k["types"], list) or not k["types"] or not isinstance(k["recs"], list):
            raise Invalid("an inductive block without types")
        for t in k["types"]:
            flags = () if facts else ("rec", "reflexive")
            lean_exact(t, ("name", "ty", "indices", "nested", "ctors") + flags)
            if any(t[f] not in (0, 1) for f in flags) or not isinstance(t["ctors"], list):
                raise Invalid("a flag that is neither 0 nor 1")
            for c in t["ctors"]:
                lean_exact(c, ("name", "ty", "fields"))
        names = [t["name"] for t in k["types"]] + [c["name"] for t in k["types"] for c in t["ctors"]]
        if len({tuple(n) for n in names}) != len(names):
            raise Invalid("an inductive block that gives two constants one name")
        ntypes = len(k["types"])
        nctors = sum(len(t["ctors"]) for t in k["types"])
        for r in k["recs"]:
            lean_exact(r, ("uparams", "ty", "indices", "motives", "minors", "k", "rules"))
            if r["k"] not in (0, 1):
                raise Invalid("a flag that is neither 0 nor 1")
            if r["uparams"] not in (k["uparams"], k["uparams"] + 1):
                raise Invalid("a recursor with the wrong universe parameters")
            for rule in r["rules"]:
                lean_exact(rule, ("ctor", "fields", "rhs"))
                lean_ref(rule["ctor"])
                if rule["ctor"][0] == "self" and not ntypes <= rule["ctor"][1] < ntypes + nctors:
                    raise Invalid("a rule whose ctor is not a constructor")
    if kind == "lean4/quot":
        if not isinstance(k["consts"], list):
            raise Invalid("consts that are not a list")
        for c in k["consts"]:
            lean_exact(c, ("uparams", "ty"))
        if k["uparams"] != 0 or [c["uparams"] for c in k["consts"]] != [1, 1, 2, 1]:
            raise Invalid("Quot constants that are not Lean's")
    if facts:
        records = lean_records(k)
        if not isinstance(k["facts"], list) or len(k["facts"]) != len(records):
            raise Invalid("facts that aren't one map for each constant")
        for record, f in zip(records, k["facts"]):
            lean_facts_check(f)
            if set(f) & set(LEAN_SHAPES[record].split()):
                raise Invalid("a fact that its form has another place for")
            for g in lean_fact_leaves(f):
                if isinstance(g, list) and g[0] == "level" and not (g[1] < len(k["exprs"])
                                                                   and k["exprs"][g[1]][0] == "sort"):
                    raise Invalid("a level that isn't a sort's")
        for r in lean_refs(k):
            if r[0] == "self" and r[1] >= len(lean_members(k)):
                raise Invalid("a position its definition does not have")
    members = lean_members(k)
    for n in k["exprs"]:
        for r in lean_node_refs(n):
            if r[0] == "self" and r[1] >= len(members):
                raise Invalid("a position its definition does not have")
        if n[0] in ("const", "proj") and n[1][0] == "self":
            if n[0] == "const" and members[n[1][1]] != len(n[2]):
                raise Invalid("a constant of its own with the wrong levels")
    for uparams, roots in lean_parts(k):
        if any(not isinstance(r, int) or r >= len(k["exprs"]) for r in roots):
            raise Invalid("a root that is not an expression")
        live, _ = lean_reach(k, roots)
        for n, on in zip(k["levels"], live):
            if on and n[0] == "param" and n[1] >= uparams:
                raise Invalid("a universe parameter it does not have")
    roots = [r for _, rs in lean_parts(k) for r in rs]
    if lean_canonical(k, roots) != (k["levels"], k["exprs"]):
        raise Invalid("a table that is not canonical")


def lean_goal(m):
    """The goal's spec, read, if the goal is well-formed (Sections 3.3 and 4.5)."""
    version = lean_version(m["language"])
    spec = lean_read(m["spec"], version)
    if spec[0] == "kernel" and spec[1]["type"] != "lean4/expr":
        raise Invalid("a spec that is not an expression")
    return spec


def lean_construction(c, goal):
    """The construction's term, read, if it is well-formed for `goal` (Sections 3.4 and 4.5)."""
    version = lean_version(goal["language"])
    spec = lean_goal(goal)
    term = lean_read(c["term"], version)
    if term[0] == "source":
        if spec[0] != "source":
            raise Invalid("a source term for a kernel goal")
        return term
    k = term[1]
    if k["type"] != "lean4/expr":
        raise Invalid("a term that is not an expression")
    if spec[0] == "kernel" and spec[1]["uparams"] != k["uparams"]:
        raise Invalid("a term with other universe parameters")
    return term


def lean_definition(d):
    version = lean_version(d["language"])
    body = lean_read(d["body"], version)
    if body[0] != "kernel" or body[1]["type"] == "lean4/expr":
        raise Invalid("a body that is not a kernel definition")
    if any(r[0] == "goal" for r in lean_refs(body[1])):
        raise Invalid("a definition that cites a goal")


def lean_hash(text):
    return from_text(text)


def lean_module(c, goal, objects, filling):
    """The module that source composition forms and the sorted hashes of the cited
    goals that `filling` leaves open, or None if composition fails."""
    try:
        version = lean_version(goal["language"])
        spec = lean_goal(goal)
        if spec[0] != "source":
            return None
        release = spec[1]
    except (Invalid, KeyError):
        return None

    def at(h, kind):
        o = objects.get(h)
        if o is None or o["type"] != kind:
            raise Invalid(f"a {kind} that is missing")
        return o

    def source_of(form):
        read = lean_read(form, version)
        if read[0] != "source" or read[1] != release:
            raise Invalid("an object not in source form, or of another release")
        return read

    def goal_source(g):
        if g["language"] != goal["language"]:
            raise Invalid("a goal in another language")
        return source_of(g["spec"])

    def needs(*sources):
        out = set()
        for s in sources:
            for r in s[3]:
                out.add(text_form(r[1].hash))
        return out

    declarations = {}  # name -> (needs, text)
    open_goals = set()
    todo = [("def", text_form(content_hash(c)), c, goal)]

    def refer(s):
        for r in s[3]:
            if r[0] == "value":
                todo.append(("def", text_form(r[1].hash), at(r[1].hash, "construction"), at(r[2].hash, "goal")))
            else:
                todo.append(("cited", r[1].hash))

    try:
        while todo:
            item = todo.pop()
            if item[0] == "def":
                _, name, construction, its_goal = item
                if name in declarations:
                    continue
                spec, term = goal_source(its_goal), source_of(construction["term"])
                refer(spec)
                refer(term)
                declarations[name] = (needs(spec, term), f"def {name} : {spec[2]} :=\n{term[2]}\n\n")
                continue
            h = item[1]
            cited = at(h, "goal")
            name = text_form(h)
            if h in filling:
                todo.append(("def", name, at(filling[h], "construction"), cited))
            elif name not in declarations:
                spec = goal_source(cited)
                refer(spec)
                open_goals.add(h)
                declarations[name] = (needs(spec), f"axiom {name} : {spec[2]}\n\n")
    except (Invalid, KeyError):
        return None
    module, placed = "", set()
    while len(placed) < len(declarations):
        ready = sorted(
            n for n, (needs_, _) in declarations.items() if n not in placed and needs_ <= placed
        )
        if not ready:
            return None
        module += declarations[ready[0]][1]
        placed.add(ready[0])
    return module, sorted(open_goals)


# --- lean4 translation (spec/languages/lean4.md, Translation)


def lean_family_of_format(version):
    """The family of the declarations in an export of this format version of lean4export."""
    if version == "3.1.0":
        return "lean4"
    v = re.fullmatch(r"3\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)", version if isinstance(version, str) else "")
    if v is None or int(v.group(1)) < 2:
        raise Invalid("an export whose format version isn't 3.1.0, 3.2.0 or a later 3.x")
    return "lean4-facts"


# The fields of each kind of item in an export.
LEAN_ITEMS = {
    "in": {"str": "pre str", "num": "i pre"},
    "il": {"succ": None, "max": None, "imax": None, "param": None},
    "ie": {"bvar": None, "sort": None, "natVal": None, "strVal": None,
           "byteArrayVal": None, "const": "name us", "app": "arg fn",
           "lam": "binderInfo body name type", "forallE": "binderInfo body name type",
           "letE": "body name nondep type value", "proj": "idx struct typeName", "mdata": "data expr"},
}
# The fields of each kind of record that a form has a place for: any other is a fact.
LEAN_SHAPES = {
    "axiom": "isUnsafe levelParams name type",
    "def": "all hints levelParams name safety type value",
    "opaque": "all isUnsafe levelParams name type value",
    "quot": "kind levelParams name type",
    "types": "all ctors isUnsafe levelParams name numIndices numNested numParams type",
    "ctors": "cidx induct isUnsafe levelParams name numFields numParams type",
    "recs": "all isUnsafe k levelParams name numIndices numMinors numMotives numParams rules type",
}


def lean_fields():
    """What each field of a declaration holds (lean4-facts, Appendix A)."""
    spec = (SPEC / "languages/lean4-facts.md").read_text()
    table = spec[spec.index("## Appendix A."):]
    return dict(re.findall(r"^\| `([^`]+)` \| (\S+) \|$", table, re.M))


LEAN_FIELDS = lean_fields()


class LeanExport(tuple):
    """An export's (names, levels, expressions, declarations), with the family that its declarations
    are in and what numbers hold in fields that LEAN_FIELDS doesn't have."""
    format, family, fields = "3.1.0", "lean4", {}

    def like(self, items):
        """`items` as an export of the same format."""
        out = LeanExport(items)
        out.format, out.family, out.fields = self.format, self.family, self.fields
        return out

    def holds(self, path):
        kind = LEAN_FIELDS.get(path) or self.fields.get(path)
        if kind not in ("Nat", "Name", "Level", "Expr"):
            raise Invalid("a number in a field that the table of fields doesn't have")
        return kind

    def stated(self, record, v):
        """The fields of a record that its form has no place for."""
        if self.family == "lean4":
            return {}
        return {f: v[f] for f in sorted(set(v) - set(LEAN_SHAPES[record].split()))}

    def uses(self, path, v):
        """What a fact refers to: (expressions, names of constants), by number."""
        if v is None or isinstance(v, float) or isinstance(v, int) and v < 0:
            raise Invalid("a fact of no kind")
        if isinstance(v, (bool, str)):
            return [], []
        if isinstance(v, int):
            kind = self.holds(path)
            return [v] if kind == "Expr" else [], [v] if kind == "Name" else []
        inner = [(path, x) for x in v] if isinstance(v, list) else [(f"{path}.{f}", x) for f, x in v.items()]
        found = [self.uses(*x) for x in inner]
        return [e for es, _ in found for e in es], [n for _, ns in found for n in ns]


def lean_declared_records(d):
    """(kind of record, record) of each constant that a declaration's line declares, except a theorem."""
    kind, v = next(iter(d.items()))
    if kind == "inductive":
        return [(part, m) for part in ("types", "ctors", "recs") for m in v[part]]
    return [] if kind == "thm" else [(kind, v)]


def lean_only(d, fields):
    if not isinstance(d, dict) or not set(d) <= set(fields.split()):
        raise Invalid("an export with a field its format version doesn't have")


def lean_known_line(d, family):
    """Refuses a line that isn't one of the format's: a field left unread could tell two declarations
    apart. In the family with facts, a definition's other fields are facts."""
    for number, kinds in LEAN_ITEMS.items():
        if number in d:
            kind = [k for k in d if k != number]
            if len(kind) != 1 or kind[0] not in kinds or kind[0] == "byteArrayVal" and (
                    family == "lean4" or not isinstance(d["byteArrayVal"], str)
                    or not re.fullmatch("([0-9a-f]{2})*", d["byteArrayVal"])):
                raise Invalid("an export line that isn't one item and its number")
            if kinds[kind[0]] is not None:
                lean_only(d[kind[0]], kinds[kind[0]])
            return
    if len(d) != 1 or next(iter(d)) not in ("axiom", "def", "opaque", "quot", "thm", "inductive"):
        raise Invalid("a declaration of a kind lean4export doesn't write")
    ((kind, v),) = d.items()
    if kind == "thm":
        lean_only(v, "all levelParams name type value")
    if kind == "inductive":
        lean_only(v, "ctors recs types")
        for rec in v["recs"]:
            for rule in rec["rules"]:
                lean_only(rule, "ctor nfields rhs")
    if family != "lean4" and lean_twice(d):
        raise Invalid("a declaration that gives a field twice")
    if family == "lean4":
        for record, m in lean_declared_records(d):
            lean_only(m, LEAN_SHAPES[record] + (" isRec isReflexive" if record == "types" else ""))


class LeanTwice(dict):
    """A JSON object with a key twice."""


def lean_object(pairs):
    d = dict(pairs)
    return d if len(d) == len(pairs) else LeanTwice(d)


def lean_twice(v):
    """Whether a value has an object with a key twice."""
    if isinstance(v, dict):
        return isinstance(v, LeanTwice) or any(lean_twice(x) for x in v.values())
    return isinstance(v, list) and any(lean_twice(x) for x in v)


def lean_parse_export(text, fields=None):
    names, levels, exprs, decls = {0: ()}, {0: ("zero",)}, {}, []
    lines = [json.loads(line, object_pairs_hook=lean_object) for line in text.splitlines() if line.strip()]
    format = lines[0].get("meta", {}).get("format", {}).get("version") if lines else None
    family = lean_family_of_format(format)
    for d in lines[1:]:
        lean_known_line(d, family)
        if "in" in d:
            if "str" in d:
                names[d["in"]] = names[d["str"]["pre"]] + (d["str"]["str"],)
            else:
                names[d["in"]] = names[d["num"]["pre"]] + (d["num"]["i"],)
        elif "il" in d:
            kind = next(k for k in d if k != "il")
            levels[d["il"]] = (kind, *d[kind]) if kind in ("max", "imax") else (kind, d[kind])
        elif "ie" in d:
            kind = next(k for k in d if k != "ie")
            exprs[d["ie"]] = (kind, d[kind])
        else:
            decls.append(d)
    ex = LeanExport((names, levels, exprs, decls))
    ex.format, ex.family, ex.fields = format, family, fields or {}
    return ex


class LeanMissing(Exception):
    """A constant with no translation."""


class LeanTable:
    """Builds a canonical table from an export's expressions, a part at a time."""

    def __init__(self, ex, resolve, holes=()):
        self.names, self.xlevels, self.xexprs = ex[0], ex[1], ex[2]
        self.resolve, self.family = resolve, ex.family
        self.holes = holes
        self.levels, self.level_at, self.exprs, self.expr_at = [], {}, [], {}
        self.part([])

    def part(self, uparams):
        self.uparams = [self.names[u] for u in uparams]
        self.level_memo, self.expr_memo = {}, {}

    def add(self, table, at, node):
        key = encode(node)
        if key not in at:
            at[key] = len(table)
            table.append(node)
        return at[key]

    def level(self, k):
        if k not in self.level_memo:
            l = self.xlevels[k]
            if l[0] == "zero":
                node = ["zero"]
            elif l[0] == "succ":
                node = ["succ", self.level(l[1])]
            elif l[0] in ("max", "imax"):
                a = self.level(l[1])
                node = [l[0], a, self.level(l[2])]
            else:
                if self.names[l[1]] not in self.uparams:
                    raise Invalid("a level parameter that the declaration does not have")
                node = ["param", self.uparams.index(self.names[l[1]])]
            self.level_memo[k] = self.add(self.levels, self.level_at, node)
        return self.level_memo[k]

    def built_ins(self, kind):
        return [self.resolve(tuple(b.split("."))) for b in LEAN_LITERALS[self.family][kind]]

    def expr(self, root):
        stack = [(root, False)]
        while stack:
            k, done = stack.pop()
            if k in self.expr_memo:
                continue
            kind, v = self.xexprs[k]
            kids = {
                "app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
                "letE": ("type", "value", "body"), "proj": ("struct",), "mdata": ("expr",),
            }.get(kind, ())
            if not done:
                stack.append((k, True))
                stack.extend((v[c], False) for c in reversed(kids))
                continue
            at = lambda c: self.expr_memo[v[c]]
            if kind == "mdata":
                self.expr_memo[k] = at("expr")
                continue
            if kind == "bvar":
                node = ["bvar", v]
            elif kind == "sort":
                node = ["sort", self.level(v)]
            elif kind == "const":
                r = self.resolve(self.names[v["name"]])
                node = ["const", r, [self.level(u) for u in v["us"]]]
            elif kind == "app":
                node = ["app", at("fn"), at("arg")]
            elif kind in ("lam", "forallE"):
                node = ["lam" if kind == "lam" else "forall", at("type"), at("body")]
            elif kind == "letE":
                node = ["let", at("type"), at("value"), at("body")]
            elif kind == "natVal":
                node = ["nat", v, self.resolve(("Nat",))]
            elif kind == "strVal":
                node = ["str", v] + self.built_ins("str")
            elif kind == "byteArrayVal":
                node = ["bytes", bytes.fromhex(v)] + self.built_ins("bytes")
            elif kind == "proj":
                node = ["proj", self.resolve(self.names[v["typeName"]]), v["idx"], at("struct")]
            elif kind == "hole":
                goal, ups = self.holes[v]
                ls = [self.add(self.levels, self.level_at, ["param", self.uparams.index(self.names[u])]) for u in ups]
                node = ["const", ["goal", goal], ls]
            else:
                raise Invalid(f"an expression of kind {kind}")
            self.expr_memo[k] = self.add(self.exprs, self.expr_at, node)
        return self.expr_memo[root]

    def fact(self, ex, path, v):
        """The field `path` as a fact; its expressions go in this table."""
        if isinstance(v, bool):
            return int(v)
        if isinstance(v, str):
            return v
        if isinstance(v, list):
            return ["list", [self.fact(ex, path, x) for x in v]]
        if isinstance(v, dict):
            return ["map", {f: self.fact(ex, f"{path}.{f}", v[f]) for f in sorted(v)}]
        kind = ex.holds(path)
        if kind == "Nat":
            return ["nat", v]
        if kind == "Name":
            return ["name", self.resolve(self.names[v])]
        if kind == "Level":
            return ["level", self.add(self.exprs, self.expr_at, ["sort", self.level(v)])]
        return ["expr", self.expr(v)]

    def facts(self, ex, constants):
        """The `facts` of a definition, if its family has them, given each constant's (kind, record)."""
        if ex.family == "lean4":
            return {}
        out = []
        for record, v in constants:
            self.part(v["levelParams"])
            out.append({f: self.fact(ex, f"{record}.{f}", x) for f, x in ex.stated(record, v).items()})
        return {"facts": out}

    def form(self, kind, uparams, **rest):
        return {"type": kind, "uparams": uparams, "levels": self.levels, "exprs": self.exprs, **rest}


def lean_definition_object(body, language):
    return {"type": "definition", "language": language, "body": body}


class LeanHoles:
    """The holes of a theorem's value (spec/languages/lean4.md, Translation): each `sorryAx T s`
    applied to further arguments becomes the goal `forall xs, T` applied to `xs`, every enclosing
    binder, outermost first, a `let` kept with its value and not applied (a `have`, a `let` that
    Lean marks `nondep`, is kept as a hypothesis, as a `fun` is). A labeled `sorry`,
    `sorryAx (forall tag : Lean.Name, T) s tag`, is `sorryAx T s`."""

    def __init__(self, ex):
        names, levels, exprs, decls = ex
        self.names, self.levels, self.base = names, levels, exprs
        self.extra = {}
        self.ex = ex.like((names, levels, _Overlay(self.extra, exprs), decls))
        self.next = max(exprs, default=-1) + 1
        self.made, self.sorry_memo, self.loose_memo = [], {}, {}

    def get(self, e):
        return self.extra[e] if e in self.extra else self.base[e]

    def mk(self, kind, v):
        e, self.next = self.next, self.next + 1
        self.extra[e] = (kind, v)
        return e

    def named(self, e, name):
        kind, v = self.get(e)
        if kind == "mdata":
            return self.named(v["expr"], name)
        return kind == "const" and self.names[v["name"]] == name

    @staticmethod
    def kids(kind, v):
        keys = {"app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
                "letE": ("type", "value", "body"), "proj": ("struct",), "mdata": ("expr",)}.get(kind, ())
        return [v[k] for k in keys]

    def has_sorry(self, root):
        stack = [(root, False)]
        while stack:
            e, done = stack.pop()
            if e in self.sorry_memo:
                continue
            kind, v = self.get(e)
            kids = self.kids(kind, v)
            if not done:
                stack.append((e, True))
                stack.extend((k, False) for k in kids)
                continue
            self.sorry_memo[e] = self.named(e, ("sorryAx",)) or any(self.sorry_memo[k] for k in kids)
        return self.sorry_memo[root]

    def loose(self, e):
        if e not in self.loose_memo:
            kind, v = self.get(e)
            under = lambda s: {i - 1 for i in s if i > 0}
            if kind == "bvar":
                out = {v}
            elif kind in ("lam", "forallE"):
                out = self.loose(v["type"]) | under(self.loose(v["body"]))
            elif kind == "letE":
                out = self.loose(v["type"]) | self.loose(v["value"]) | under(self.loose(v["body"]))
            else:
                out = set().union(*(self.loose(k) for k in self.kids(kind, v)))
            self.loose_memo[e] = out
        return self.loose_memo[e]

    def remap(self, e, depth, f):
        if all(i < depth for i in self.loose(e)):
            return e
        kind, v = self.get(e)
        if kind == "bvar":
            return self.mk("bvar", f(v - depth) + depth)
        if kind == "mdata":
            return self.remap(v["expr"], depth, f)
        if kind == "app":
            return self.mk("app", {"fn": self.remap(v["fn"], depth, f), "arg": self.remap(v["arg"], depth, f)})
        if kind in ("lam", "forallE"):
            return self.mk(kind, {"type": self.remap(v["type"], depth, f), "body": self.remap(v["body"], depth + 1, f)})
        if kind == "letE":
            return self.mk("letE", {"type": self.remap(v["type"], depth, f), "value": self.remap(v["value"], depth, f),
                                    "body": self.remap(v["body"], depth + 1, f)})
        if kind == "proj":
            return self.mk("proj", {**v, "struct": self.remap(v["struct"], depth, f)})
        return e

    def params(self, root):
        seen, stack, levels = set(), [root], []
        while stack:
            e = stack.pop()
            if e in seen:
                continue
            seen.add(e)
            kind, v = self.get(e)
            if kind == "sort":
                levels.append(v)
            elif kind == "const":
                levels.extend(v["us"])
            else:
                stack.extend(self.kids(kind, v))
        out = set()
        while levels:
            l = self.levels[levels.pop()]
            if l[0] == "param":
                out.add(l[1])
            elif l[0] != "zero":
                levels.extend(l[1:])
        return out

    def labeled(self, ty):
        kind, v = self.get(ty)
        if kind == "mdata":
            return self.labeled(v["expr"])
        if kind == "forallE" and self.named(v["type"], ("Lean", "Name")) and 0 not in self.loose(v["body"]):
            return self.remap(v["body"], 0, lambda i: i - 1)
        return None

    def hole(self, t, binders):
        spec = t
        for ty, value in reversed(binders):
            spec = (self.mk("letE", {"type": ty, "value": value, "body": spec}) if value is not None
                    else self.mk("forallE", {"type": ty, "body": spec}))
        self.made.append((spec, self.params(spec)))
        out = self.mk("hole", len(self.made) - 1)
        d = len(binders)
        for p, (_, value) in enumerate(binders):
            if value is None:
                out = self.mk("app", {"fn": out, "arg": self.mk("bvar", d - 1 - p)})
        return out

    def rewrite(self, e, binders):
        if not self.has_sorry(e):
            return e
        kind, v = self.get(e)
        if kind == "app":
            head, args = e, []
            while self.get(head)[0] == "app":
                args.append(self.get(head)[1]["arg"])
                head = self.get(head)[1]["fn"]
            args.reverse()
            if self.named(head, ("sorryAx",)) and len(args) >= 2:
                ty, rest = args[0], args[2:]
                t = self.labeled(ty)
                if t is not None and rest:
                    ty, rest = t, rest[1:]
                out = self.hole(ty, binders)
                for r in rest:
                    out = self.mk("app", {"fn": out, "arg": self.rewrite(r, binders)})
                return out
            return self.mk("app", {"fn": self.rewrite(v["fn"], binders), "arg": self.rewrite(v["arg"], binders)})
        if kind in ("lam", "forallE"):
            t2 = self.rewrite(v["type"], binders)
            b2 = self.rewrite(v["body"], binders + [(v["type"], None)])
            return self.mk(kind, {"type": t2, "body": b2})
        if kind == "letE":
            return self.mk("letE", {"type": self.rewrite(v["type"], binders), "value": self.rewrite(v["value"], binders),
                                    "body": self.rewrite(v["body"], binders + [(v["type"], None if v.get("nondep") else v["value"])])})
        if kind == "proj":
            return self.mk("proj", {**v, "struct": self.rewrite(v["struct"], binders)})
        if kind == "mdata":
            return self.rewrite(v["expr"], binders)
        return e


class _Overlay(dict):
    """The expressions of an export, with those that making holes adds."""

    def __init__(self, extra, base):
        super().__init__()
        self.extra, self.base = extra, base

    def __getitem__(self, k):
        return self.extra[k] if k in self.extra else self.base[k]

    def __contains__(self, k):
        return k in self.extra or k in self.base


def lean_translate(ex, language, fixed=None, roots=None):
    """Translates an export into the language that the link `language` names, or only the
    declarations that the names `roots` need: (objects by content hash, references by name,
    untranslated names)."""
    names, _, exprs, decls = ex
    builtins = {tuple(n.split(".")): ref for n, _, ref in lean_table(language)}
    refs = dict(fixed or {})
    objects, untranslated = {}, set()

    def resolver(own, in_definition):
        def resolve(n):
            if n in own:
                return ["self", own[n]]
            if n in builtins:
                return builtins[n]
            if n not in refs:
                raise LeanMissing()
            r = refs[n]
            # A theorem is cited by its goal; only a definition names its value.
            return ["goal", r[2]] if r[0] == "value" and not in_definition else r
        return resolve

    def decl_names(d):
        kind, v = next(iter(d.items()))
        if kind == "inductive":
            return [x["name"] for x in v["types"] + v["ctors"] + v["recs"]]
        return [v["name"]]

    def decl_roots(d):
        kind, v = next(iter(d.items()))
        if kind == "inductive":
            return ([x["type"] for x in v["types"] + v["ctors"] + v["recs"]]
                    + [rule["rhs"] for r in v["recs"] for rule in r["rules"]])
        return [v["type"]] + ([v["value"]] if "value" in v else [])

    def uses(roots):
        seen, out, stack = set(), set(), list(roots)
        while stack:
            e = stack.pop()
            if e in seen:
                continue
            seen.add(e)
            kind, v = exprs[e]
            if kind == "const":
                out.add(names[v["name"]])
            elif kind == "proj":
                out.add(names[v["typeName"]])
                stack.append(v["struct"])
            elif kind == "app":
                stack += [v["fn"], v["arg"]]
            elif kind in ("lam", "forallE"):
                stack += [v["type"], v["body"]]
            elif kind == "letE":
                stack += [v["type"], v["value"], v["body"]]
            elif kind == "mdata":
                stack.append(v["expr"])
            elif kind == "natVal":
                out.add(("Nat",))
            elif kind == "strVal":
                out |= {tuple(b.split(".")) for b in LEAN_LITERALS[ex.family]["str"]}
            elif kind == "byteArrayVal":
                out |= {tuple(b.split(".")) for b in LEAN_LITERALS[ex.family]["bytes"]}
        return out

    quots = [d for d in decls if "quot" in d]
    groups = [[d] for d in decls if "quot" not in d] + ([quots] if quots else [])
    owner = {names[n]: i for i, g in enumerate(groups) for d in g for n in decl_names(d)}
    needs = []
    for i, g in enumerate(groups):
        used = set()
        for d in g:
            stated = [ex.uses(f"{record}.{f}", x) for record, m in lean_declared_records(d)
                      for f, x in ex.stated(record, m).items()]
            used |= uses(decl_roots(d) + [e for es, _ in stated for e in es])
            used |= {names[n] for _, ns in stated for n in ns}
            if "inductive" in d:
                used |= {names[rule["ctor"]] for r in d["inductive"]["recs"] for rule in r["rules"]}
        needs.append({owner[n] for n in used if n in owner and owner[n] != i})
    order, state = [], {}
    for start in range(len(groups)):
        stack = [(start, iter(sorted(needs[start])))]
        if state.get(start):
            continue
        state[start] = 1
        while stack:
            g, rest = stack[-1]
            nxt = next(rest, None)
            if nxt is None:
                stack.pop()
                state[g] = 2
                order.append(g)
            elif not state.get(nxt):
                state[nxt] = 1
                stack.append((nxt, iter(sorted(needs[nxt]))))
            elif state[nxt] == 1:
                raise Invalid("declarations that use one another in a cycle")
    if roots is not None:
        wanted, stack = set(), [owner[n] for n in roots if n in owner]
        while stack:
            g = stack.pop()
            if g not in wanted:
                wanted.add(g)
                stack += needs[g]
        order = [g for g in order if g in wanted]

    def rec_rank(rn, types):
        for i, t in enumerate(types):
            if names[rn] == names[t["name"]] + ("rec",):
                return (0, i)
        last = names[rn][-1]
        if isinstance(last, str) and re.fullmatch(r"rec_[0-9]+", last):
            return (1, int(last[4:]))
        raise Invalid("a recursor named as Lean's kernel does not name them")

    for gi in order:
        g = groups[gi]
        if any(names[n] in refs for d in g for n in decl_names(d)):
            continue
        kind, v = next(iter(g[0].items()))
        if v.get("isUnsafe") is True or v.get("safety", "safe") != "safe":
            untranslated |= {names[n] for d in g for n in decl_names(d)}
            continue
        try:
            if kind == "thm":
                ups = len(v["levelParams"])
                t = LeanTable(ex, resolver({}, False))
                t.part(v["levelParams"])
                t.expr(v["type"])
                goal = {"type": "goal", "language": language, "spec": t.form("lean4/expr", ups)}
                made = {content_hash(goal): goal}
                # Each `sorry` in the value becomes a hole: a goal of its own.
                h = LeanHoles(ex)
                root = h.rewrite(v["value"], [])
                holes = []
                for spec, used in h.made:
                    hole_ups = [u for u in v["levelParams"] if u in used]
                    t = LeanTable(h.ex, resolver({}, False))
                    t.part(hole_ups)
                    t.expr(spec)
                    hole = {"type": "goal", "language": language, "spec": t.form("lean4/expr", len(hole_ups))}
                    made[content_hash(hole)] = hole
                    holes.append((Link(content_hash(hole)), hole_ups))
                t = LeanTable(h.ex, resolver({}, False), holes)
                t.part(v["levelParams"])
                t.expr(root)
                term = t.form("lean4/expr", ups)
                c = {"type": "construction", "term": term}
                made[content_hash(c)] = c
                new_refs = {names[v["name"]]: ["value", Link(content_hash(c)), Link(content_hash(goal))]}
            elif kind in ("def", "opaque", "axiom"):
                t = LeanTable(ex, resolver({}, True))
                t.part(v["levelParams"])
                rest = {"ty": t.expr(v["type"])}
                if kind != "def":
                    rest["name"] = list(names[v["name"]])
                if kind != "axiom":
                    rest["value"] = t.expr(v["value"])
                if kind == "def":
                    h = v["hints"]
                    rest["hints"] = h["regular"] if isinstance(h, dict) else h
                rest |= t.facts(ex, [(kind, v)])
                d = lean_definition_object(t.form("lean4/" + kind, len(v["levelParams"]), **rest), language)
                made = {content_hash(d): d}
                new_refs = {names[v["name"]]: ["def", Link(content_hash(d))]}
            elif kind == "quot":
                order_of = {"type": 0, "ctor": 1, "lift": 2, "ind": 3}
                qs = sorted((d["quot"] for d in g), key=lambda q: order_of[q["kind"]])
                own = {names[q["name"]]: i for i, q in enumerate(qs)}
                t = LeanTable(ex, resolver(own, True))
                consts = []
                for q in qs:
                    t.part(q["levelParams"])
                    consts.append({"uparams": len(q["levelParams"]), "ty": t.expr(q["type"])})
                facts = t.facts(ex, [("quot", q) for q in qs])
                d = lean_definition_object(t.form("lean4/quot", 0, consts=consts, **facts), language)
                made = {content_hash(d): d}
                new_refs = {n: ["member", Link(content_hash(d)), i] for n, i in own.items()}
            elif kind == "inductive":
                types = v["types"]
                recs = sorted(v["recs"], key=lambda r: rec_rank(r["name"], types))
                ctor_of = {c["name"]: c for c in v["ctors"]}
                members = [t["name"] for t in types] + [c for t in types for c in t["ctors"]]
                members += [r["name"] for r in recs]
                own = {names[m]: i for i, m in enumerate(members)}
                t = LeanTable(ex, resolver(own, True))
                t.part(types[0]["levelParams"])
                out_types = [{"name": list(names[ty["name"]]), "ty": t.expr(ty["type"]), "indices": ty["numIndices"],
                              "nested": ty["numNested"], "ctors": []} for ty in types]
                if ex.family == "lean4":
                    for ty, out in zip(types, out_types):
                        out |= {"rec": int(ty["isRec"]), "reflexive": int(ty["isReflexive"])}
                for ty, out in zip(types, out_types):
                    for c in ty["ctors"]:
                        out["ctors"].append({"name": list(names[c]), "ty": t.expr(ctor_of[c]["type"]),
                                             "fields": ctor_of[c]["numFields"]})
                out_recs = []
                for r in recs:
                    t.part(r["levelParams"])
                    ty = t.expr(r["type"])
                    rules = []
                    for rule in r["rules"]:
                        ctor = t.resolve(names[rule["ctor"]])
                        rules.append({"ctor": ctor, "fields": rule["nfields"], "rhs": t.expr(rule["rhs"])})
                    out_recs.append({"uparams": len(r["levelParams"]), "ty": ty, "indices": r["numIndices"],
                                     "motives": r["numMotives"], "minors": r["numMinors"], "k": int(r["k"]),
                                     "rules": rules})
                facts = t.facts(ex, [("types", ty) for ty in types]
                                + [("ctors", ctor_of[c]) for ty in types for c in ty["ctors"]]
                                + [("recs", r) for r in recs])
                d = lean_definition_object(t.form("lean4/inductive", len(types[0]["levelParams"]),
                                                  params=types[0]["numParams"], types=out_types, recs=out_recs, **facts),
                                           language)
                made = {content_hash(d): d}
                new_refs = {n: ["member", Link(content_hash(d)), i] for n, i in own.items()}
            else:
                raise Invalid(f"a declaration of kind {kind}")
        except LeanMissing:
            untranslated |= {names[n] for d in g for n in decl_names(d)}
            continue
        objects.update(made)
        refs.update(new_refs)
    return objects, refs, untranslated


def lean_declared(ex):
    """The names that the export declares."""
    names, _, _, decls = ex
    out = set()
    for d in decls:
        kind, v = next(iter(d.items()))
        if kind == "inductive":
            out |= {names[x["name"]] for x in v["types"] + v["ctors"] + v["recs"]}
        else:
            out.add(names[v["name"]])
    return out


def lean_translate_language(ex, fixed=None):
    """The language of an export and its translation (lean4, Translation): (the language's
    content hash, objects, references, untranslated names). The built-ins' references come from
    `fixed` if it has each, or else from translating them, and what they use, in the base
    language."""
    fixed = dict(fixed or {})
    built_ins = lean_names_of(ex.format)
    keys = [tuple(n.split(".")) for n, _ in built_ins]

    def table_from(refs):
        if not all(k in refs for k in keys):
            return None
        return [(n, role, refs[k]) for (n, role), k in zip(built_ins, keys)]

    table = table_from(fixed)
    if table is not None:
        language = lean_language_object(table, ex.family)
        h = lean_register(language)
        objects, refs, untranslated = lean_translate(ex, Link(h), fixed)
        return h, objects, refs, untranslated
    if not all(k in lean_declared(ex) for k in keys):
        raise Invalid("an export that declares not every built-in, without a summary that has them")
    base = content_hash(LEAN_BASES[ex.family])
    first, first_refs, first_untranslated = lean_translate(ex, Link(base), fixed, roots=keys)
    table = table_from(first_refs)
    if table is None:
        raise Invalid("a built-in that has no translation in the base language")
    language = lean_language_object(table, ex.family)
    h = lean_register(language)
    objects, refs, untranslated = lean_translate(ex, Link(h), first_refs)
    objects.update(first)
    objects[base], objects[h] = LEAN_BASES[ex.family], language
    objects[content_hash(LEAN_FAMILIES[ex.family])] = LEAN_FAMILIES[ex.family]
    return h, objects, refs, untranslated | first_untranslated


def lean_declared_type(ex, refs, name, language):
    """The type of the declaration `name`, as a `lean4/expr` with theorems cited by goal."""
    names, _, _, decls = ex
    builtins = {tuple(n.split(".")): ref for n, _, ref in lean_table(language)}
    for d in decls:
        kind, v = next(iter(d.items()))
        if kind != "inductive" and names[v["name"]] == name:
            def resolve(n):
                if n in builtins:
                    return builtins[n]
                r = refs[n]
                return ["goal", r[2]] if r[0] == "value" else r
            t = LeanTable(ex, resolve)
            t.part(v["levelParams"])
            t.expr(v["type"])
            return t.form("lean4/expr", len(v["levelParams"]))
    raise Invalid("an export without the declaration")


# --- lean4 kernel composition (Sections 6.2 and 6.3)


def lean_json(v):
    """JSON as Lean's writer writes it."""
    if v is True:
        return "true"
    if v is False:
        return "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        out = '"'
        for c in v:
            if c == '"':
                out += '\\"'
            elif c == "\\":
                out += "\\\\"
            elif c == "\n":
                out += "\\n"
            elif c == "\r":
                out += "\\r"
            elif ord(c) < 0x20:
                out += "\\u%04x" % ord(c)
            else:
                out += c
        return out + '"'
    if isinstance(v, list):
        return "[" + ",".join(lean_json(x) for x in v) + "]"
    return "{" + ",".join(lean_json(k) + ":" + lean_json(v[k]) for k in sorted(v)) + "}"


def lean_involve(c, goal, objects, filling, definition=None, checker=None):
    """How each constant is involved in kernel composition: key -> (mode, forms), where the key
    of a construction is (its hash, its goal's hash), and of any other object (its hash, None); mode is ("root", g), ("value", g), ("filled", c), ("open",) or ("def",), and forms are a
    definition's body, or a declaration's type and its value or None. The export is rooted at the
    construction `c` checked against `goal`, or at the definition with hash `definition` if `c` is
    None."""
    objects = dict(objects)
    if c is None:
        if objects.get(definition, {}).get("type") != "definition":
            raise Invalid("a definition that is missing")
        language = objects[definition]["language"]
        stack = [(definition, ("def",))]
    else:
        g = content_hash(goal)
        objects[content_hash(c)], objects[g] = c, goal
        language = goal["language"]
        stack = [(content_hash(c), ("root", g))]
    # Composed for a checker of the language `checker`; the base language's objects are
    # composed with its table (lean4, Kernel Composition).
    checker = checker or language
    if language != checker and not lean_is_base(language, checker):
        raise Invalid("an object of another language than the checker's")
    version = lean_version(checker)

    def at(h, kind):
        o = objects.get(h)
        if o is None:
            raise Invalid("an object that is missing")
        if o["type"] != kind:
            raise Invalid("a reference to an object of the wrong kind")
        return o

    def form(o, key):
        if o["language"] != checker and not lean_is_base(o["language"], checker):
            raise Invalid("an object in another language")
        f = lean_read(o[key], version)
        if f[0] != "kernel":
            raise Invalid("a source object in kernel composition")
        return f[1]

    def goal_form(h):
        k = form(at(h, "goal"), "spec")
        if k["type"] != "lean4/expr":
            raise Invalid("a goal that isn't well-formed")
        return k

    def term_form(h, ty):
        f = lean_read(at(h, "construction")["term"], version)
        if f[0] != "kernel" or f[1]["type"] != "lean4/expr" or f[1]["uparams"] != ty["uparams"]:
            raise Invalid("a term that isn't an expression of its goal's")
        return f[1]

    involved = {}
    while stack:
        h, mode = stack.pop()
        key = lean_key(h, mode)
        if key in involved:
            # `C` cited by value as a construction of its own goal is the root constant itself.
            if involved[key][0] != mode and (involved[key][0][0], mode[0]) != ("root", "value"):
                raise Invalid("a reference to an object of the wrong kind")
            continue
        if mode[0] == "def":
            d = at(h, "definition")
            k = form(d, "body")
            if k["type"] == "lean4/expr" or any(r[0] == "goal" for r in lean_refs(k)) \
                    or ("facts" in k) != (LEAN_FAMILY_OF[checker.hash] == "lean4-facts"):
                raise Invalid("a definition that isn't well-formed")
            forms = (k, None)
        elif mode[0] == "open":
            forms = (goal_form(h), None)
        elif mode[0] == "filled":
            ty = goal_form(h)
            forms = (ty, term_form(mode[1], ty))
        else:
            ty = goal_form(mode[1])
            forms = (ty, term_form(h, ty))
        involved[key] = (mode, forms)
        for k in forms:
            if k is None:
                continue
            for r in lean_refs(k):
                if r[0] in ("def", "member"):
                    stack.append((r[1].hash, ("def",)))
                elif r[0] == "value":
                    stack.append((r[1].hash, ("value", r[2].hash)))
                elif r[0] == "goal":
                    g = r[1].hash
                    stack.append((g, ("filled", filling[g]) if g in filling else ("open",)))
    for mode, forms in involved.values():
        for k in forms:
            for r in lean_refs(k) if k else []:
                if r[0] in ("def", "member"):
                    target = involved[(r[1].hash, None)]
                    t = target[1][0]["type"]
                    if r[0] == "def" and t not in ("lean4/def", "lean4/opaque", "lean4/axiom"):
                        raise Invalid("a reference to an object of the wrong kind")
                    if r[0] == "member" and (t not in ("lean4/inductive", "lean4/quot")
                                             or r[2] >= len(lean_members(target[1][0]))):
                        raise Invalid("a reference to an object of the wrong kind")
                if r[0] == "value" and involved[(r[1].hash, r[2].hash)][0][0] not in ("root", "value"):
                    raise Invalid("a reference to an object of the wrong kind")
                if r[0] == "goal" and involved[(r[1].hash, None)][0][0] not in ("filled", "open"):
                    raise Invalid("a reference to an object of the wrong kind")
    return involved


def lean_key(h, mode):
    """The key of a constant: a construction of a goal is one constant per goal."""
    return (h, mode[1]) if mode[0] in ("root", "value") else (h, None)


def lean_key_name(key):
    """`<c>.<g>` for the construction `c` of the goal `g`; `<h>` for any other object."""
    h, g = key
    return (text_form(h),) if g is None else (text_form(h), text_form(g))


def composed(result):
    """What composition forms and the text forms of the cited goals it leaves open, as a vector
    gives them, or (None, None) if composition fails."""
    if result is None:
        return None, None
    formed, open_goals = result
    return formed, [text_form(h) for h in open_goals]


def digested(result):
    """`composed`'s result with the export replaced by the hex SHA-256 of its bytes, as the
    lean4 vectors give it."""
    formed, open_goals = result
    return (None if formed is None else hashlib.sha256(formed.encode()).hexdigest()), open_goals


def lean_open(involved):
    """The sorted hashes of the cited goals that composition leaves open."""
    return sorted(h for (h, _), (mode, _) in involved.items() if mode == ("open",))


def lean_composition_language(goal, objects, definition=None):
    """The language of `goal`, or of the definition `definition`."""
    return goal["language"] if definition is None else objects[definition]["language"]


def lean_axioms(c, goal, objects, filling, definition=None, checker=None):
    involved = lean_involve(c, goal, objects, filling, definition, checker)
    table = lean_table(checker or lean_composition_language(goal, objects, definition))
    allowed = {ref[1].hash for _, role, ref in table if role == "axiom"}
    return sorted(h for (h, _), (mode, forms) in involved.items()
                  if mode == ("def",) and forms[0]["type"] == "lean4/axiom" and h not in allowed)


def lean_member_suffix(k, i):
    if k["type"] == "lean4/quot":
        return (i,)
    types = k["types"]
    if i < len(types):
        return tuple(types[i]["name"])
    i -= len(types)
    for ty in types:
        if i < len(ty["ctors"]):
            return tuple(ty["ctors"][i]["name"])
        i -= len(ty["ctors"])
    if i < len(types):
        return tuple(types[i]["name"]) + ("rec",)
    return tuple(types[0]["name"]) + ("rec_%d" % (i - len(types) + 1),)


def lean_text_of(name):
    return ".".join(str(p) for p in name)


def lean_export(c, goal, objects, filling, release, commit, checker, definition=None, format="3.1.0"):
    """The export that kernel composition forms and the cited goals it leaves open
    (as `lean_open`), or None if composition fails. It is rooted at the construction `c` checked
    against `goal`, or at the definition with hash `definition` (with no declaration placed last)
    if `c` is None."""
    try:
        involved = lean_involve(c, goal, objects, filling, definition, checker)
        if lean_family_of_format(format) != LEAN_FAMILY_OF[checker.hash]:
            return None
    except (Invalid, KeyError):
        return None
    root = None if c is None else (content_hash(c), content_hash(goal))
    language = checker
    builtin_names = {}
    for n, _, ref in lean_table(language):
        builtin_names.setdefault(encode(ref), tuple(n.split(".")))
    for h, (mode, forms) in list(involved.items()):
        if forms[0]["type"] == "lean4/inductive":
            involved[h] = (mode, (lean_derived_recursors(forms[0], language),) + tuple(forms[1:]))

    def constant(h, i=None):
        ref = ["def", Link(h)] if i is None else ["member", Link(h), i]
        if encode(ref) in builtin_names:
            return builtin_names[encode(ref)]
        mode, forms = involved[(h, None)]
        if mode[0] in ("filled", "open"):
            return (text_form(h),)
        base = (text_form(h),)
        if i is not None:
            return base + lean_member_suffix(forms[0], i)
        return base + tuple(forms[0].get("name", ()))

    def ref_name(r, own):
        if r[0] == "self":
            return constant(own, r[1])
        if r[0] == "member":
            return constant(r[1].hash, r[2])
        if r[0] == "goal":
            return (text_form(r[1].hash),)
        if r[0] == "value":
            return lean_key_name((r[1].hash, r[2].hash))
        return constant(r[1].hash)

    def needs_of(k, roots, own):
        _, live = lean_reach(k, roots)
        out = set()
        for n, on in zip(k["exprs"], live):
            if on and n[0] in ("const", "proj"):
                out.add(ref_name(n[1], own))
            elif on and n[0] in ("nat", "str", "bytes"):
                # A literal names the built-ins it unfolds to; the references must be theirs.
                want = [tuple(b.split(".")) for b in LEAN_LITERALS[LEAN_FAMILY_OF[checker.hash]].get(n[0], [])]
                got = [ref_name(r, own) for r in lean_node_refs(n)]
                if got != want:
                    raise Invalid("a literal whose reference isn't its built-in")
                out |= set(got)
        return out

    decls = []  # (key, names, needs, quot position or None)
    for key, (mode, forms) in involved.items():
        h = key[0]
        k = forms[0]
        if mode == ("def",) and k["type"] == "lean4/quot":
            for i, q in enumerate(k["consts"]):
                n = constant(h, i)
                facts = k["facts"][i] if "facts" in k else {}
                needs = needs_of(k, [q["ty"], *lean_fact_roots(facts)], h) | {ref_name(r, h) for r in lean_fact_refs(facts)}
                decls.append((key, [n], needs - {n}, i))
            continue
        if mode == ("def",) and k["type"] == "lean4/inductive":
            names = [constant(h, i) for i in range(len(lean_members(k)))]
        elif mode[0] in ("root", "value"):
            names = [lean_key_name(key)]
        else:
            names = [constant(h)]
        needs = set()
        for f in forms:
            if f is not None:
                needs |= needs_of(f, [r for _, rs in lean_parts(f) for r in rs], h)
                needs |= {ref_name(r, h) for r in lean_refs(f)}
        # An inductive block doesn't need its own names; any other declaration that needs its own
        # name is a cycle.
        if k["type"] == "lean4/inductive" and mode == ("def",):
            needs -= set(names)
        decls.append((key, names, needs, None))
    provided = {n for d in decls for n in d[1]}
    if any(not d[2] <= provided for d in decls):
        return None
    root_name = None if root is None else lean_key_name(root)
    placed, order = set(), []
    while len(order) < len(decls):
        ready = [d for d in decls if d not in order and d[2] <= placed and (d[1][0] != root_name or len(order) == len(decls) - 1)]
        if not ready:
            return None
        d = min(ready, key=lambda d: lean_text_of(d[1][0]).encode())
        order.append(d)
        placed |= set(d[1])

    lines, name_ids, level_ids, expr_ids = [], {(): 0}, {}, {}

    def name(n):
        if n not in name_ids:
            pre = name(n[:-1])
            k = len(name_ids)
            if isinstance(n[-1], int):
                lines.append({"in": k, "num": {"i": n[-1], "pre": pre}})
            else:
                lines.append({"in": k, "str": {"pre": pre, "str": n[-1]}})
            name_ids[n] = k
        return name_ids[n]

    def item(ids, body, numbered_from, key):
        if json.dumps(body, sort_keys=True) not in ids:
            k = len(ids) + numbered_from
            ids[json.dumps(body, sort_keys=True)] = k
            lines.append({**body, key: k})
        return ids[json.dumps(body, sort_keys=True)]

    def stated(k, i, ups, own):
        """The facts of a definition's constant `i`, as fields of its record."""
        if "facts" not in k:
            return {}
        facts = k["facts"][i]
        ex = part(k, lean_fact_roots(facts), ups, own)

        def field(f):
            if not isinstance(f, list):
                return f if isinstance(f, str) else bool(f)
            tag, v = f
            if tag == "list":
                return [field(g) for g in v]
            if tag == "map":
                return {n: field(v[n]) for n in sorted(v)}
            if tag == "level":
                return ex["levels"][k["exprs"][v][1]]
            return {"nat": lambda: v, "name": lambda: name(ref_name(v, own)), "expr": lambda: ex[v]}[tag]()
        return {n: field(facts[n]) for n in sorted(facts)}

    def part(k, roots, uparams, own):
        ups = [name(u) for u in uparams]
        live_levels, live_exprs = lean_reach(k, roots)
        lv, ex = {}, {}
        for i, n in enumerate(k["levels"]):
            if not live_levels[i]:
                continue
            if n[0] == "zero":
                lv[i] = 0
            elif n[0] == "succ":
                lv[i] = item(level_ids, {"succ": lv[n[1]]}, 1, "il")
            elif n[0] in ("max", "imax"):
                lv[i] = item(level_ids, {n[0]: [lv[n[1]], lv[n[2]]]}, 1, "il")
            else:
                lv[i] = item(level_ids, {"param": ups[n[1]]}, 1, "il")
        for i, n in enumerate(k["exprs"]):
            if not live_exprs[i]:
                continue
            binder = lambda: {"binderInfo": "default", "name": name(("x",))}
            if n[0] == "bvar":
                body = {"bvar": n[1]}
            elif n[0] == "sort":
                body = {"sort": lv[n[1]]}
            elif n[0] == "const":
                body = {"const": {"name": name(ref_name(n[1], own)), "us": [lv[l] for l in n[2]]}}
            elif n[0] == "app":
                body = {"app": {"arg": ex[n[2]], "fn": ex[n[1]]}}
            elif n[0] in ("lam", "forall"):
                body = {"lam" if n[0] == "lam" else "forallE": {**binder(), "body": ex[n[2]], "type": ex[n[1]]}}
            elif n[0] == "let":
                body = {"letE": {"body": ex[n[3]], "name": name(("x",)), "nondep": False,
                                 "type": ex[n[1]], "value": ex[n[2]]}}
            elif n[0] == "nat":
                body = {"natVal": n[1]}
            elif n[0] == "str":
                body = {"strVal": n[1]}
            elif n[0] == "bytes":
                body = {"byteArrayVal": n[1].hex()}
            else:
                body = {"proj": {"idx": n[2], "struct": ex[n[3]], "typeName": name(ref_name(n[1], own))}}
            ex[i] = item(expr_ids, body, 0, "ie")
        ex["levels"] = lv
        return ex

    def u(n):
        return [("u_%d" % i,) for i in range(n)]

    decl_lines = []
    for key, names, _, quot in order:
        h = key[0]
        mode, forms = involved[key]
        k = forms[0]
        ids = [name(n) for n in names]
        c = ids[0]
        if mode != ("def",):
            ups = u(k["uparams"])
            ty = part(k, [len(k["exprs"]) - 1], ups, h)[len(k["exprs"]) - 1]
            lp = [name(x) for x in ups]
            if forms[1] is None:
                decl_lines.append({"axiom": {"isUnsafe": False, "levelParams": lp, "name": c, "type": ty}})
            else:
                t = forms[1]
                v = part(t, [len(t["exprs"]) - 1], ups, h)[len(t["exprs"]) - 1]
                decl_lines.append({"def": {"all": [c], "hints": {"regular": 0}, "levelParams": lp, "name": c,
                                           "safety": "safe", "type": ty, "value": v}})
            continue
        ups = u(k["uparams"])
        if k["type"] in ("lean4/def", "lean4/opaque", "lean4/axiom"):
            roots = [k["ty"]] + ([k["value"]] if "value" in k else [])
            ex = part(k, roots, ups, h)
            lp = [name(x) for x in ups]
            if k["type"] == "lean4/axiom":
                line = {"axiom": {"isUnsafe": False, "levelParams": lp, "name": c, "type": ex[k["ty"]]}}
            elif k["type"] == "lean4/opaque":
                line = {"opaque": {"all": [c], "isUnsafe": False, "levelParams": lp, "name": c,
                                   "type": ex[k["ty"]], "value": ex[k["value"]]}}
            else:
                hints = {"regular": k["hints"]} if isinstance(k["hints"], int) else k["hints"]
                line = {"def": {"all": [c], "hints": hints, "levelParams": lp, "name": c, "safety": "safe",
                                "type": ex[k["ty"]], "value": ex[k["value"]]}}
            next(iter(line.values())).update(stated(k, 0, ups, h))
        elif k["type"] == "lean4/quot":
            q = k["consts"][quot]
            ups = [("u",), ("v",)][: q["uparams"]]
            ex = part(k, [q["ty"]], ups, h)
            line = {"quot": {"kind": ["type", "ctor", "lift", "ind"][quot],
                             "levelParams": [name(x) for x in ups], "name": c, "type": ex[q["ty"]]}}
            line["quot"].update(stated(k, quot, ups, h))
        else:
            types, params = k["types"], k["params"]
            roots = [t["ty"] for t in types] + [x["ty"] for t in types for x in t["ctors"]]
            ex = part(k, roots, ups, h)
            lp = [name(x) for x in ups]
            all_types = ids[: len(types)]
            out_types, out_ctors, at = [], [], len(types)
            for ti, t in enumerate(types):
                cids = ids[at: at + len(t["ctors"])]
                for j, x in enumerate(t["ctors"]):
                    out_ctors.append({"cidx": j, "induct": ids[ti], "isUnsafe": False, "levelParams": lp,
                                      "name": cids[j], "numFields": x["fields"], "numParams": params,
                                      "type": ex[x["ty"]]})
                flags = {} if "facts" in k else {"isRec": bool(t["rec"]), "isReflexive": bool(t["reflexive"])}
                out_types.append({**flags, "all": all_types, "ctors": cids, "isUnsafe": False, "levelParams": lp,
                                  "name": ids[ti], "numIndices": t["indices"], "numNested": t["nested"],
                                  "numParams": params, "type": ex[t["ty"]]})
                at += len(t["ctors"])
            out_recs = []
            for ri, r in enumerate(k["recs"]):
                rups = ([("u",)] if r["uparams"] > k["uparams"] else []) + ups
                rex = part(k, [r["ty"]] + [x["rhs"] for x in r["rules"]], rups, h)
                rules = [{"ctor": name(ref_name(x["ctor"], h)), "nfields": x["fields"], "rhs": rex[x["rhs"]]}
                         for x in r["rules"]]
                out_recs.append({"all": all_types, "isUnsafe": False, "k": bool(r["k"]),
                                 "levelParams": [name(x) for x in rups], "name": ids[at + ri],
                                 "numIndices": r["indices"], "numMinors": r["minors"], "numMotives": r["motives"],
                                 "numParams": params, "rules": rules, "type": rex[r["ty"]]})
            all_ups = [ups] * (len(out_types) + len(out_ctors))
            all_ups += [([("u",)] if r["uparams"] > k["uparams"] else []) + ups for r in k["recs"]]
            for i, m in enumerate(out_types + out_ctors + out_recs):
                m |= stated(k, i, all_ups[i], h)
            line = {"inductive": {"ctors": out_ctors, "recs": out_recs, "types": out_types}}
        decl_lines.append(line)
    meta = {"meta": {"exporter": {"name": "lean4export", "version": format}, "format": {"version": format},
                     "lean": {"githash": commit, "version": release}}}
    return "".join(lean_json(l) + "\n" for l in [meta] + lines + decl_lines), lean_open(involved)


def lean_ref_text(r):
    return [r[0]] + [text_form(x.hash) if isinstance(x, Link) else x for x in r[1:]]


def lean_translations(directory, translations):
    """Translates each export of the lean4 vectors' `translations`: yields each with its translation
    (language, objects, refs, untranslated), or with the Invalid it raises."""
    refs_of = {}
    # The built-ins first: the others are translated with their references.
    for t in sorted(translations, key=lambda t: t["with"] is not None):
        ex = lean_parse_export((directory / t["export"]).read_text())
        try:
            translated = lean_translate_language(ex, refs_of.get(t["with"]))
        except Invalid as e:
            yield t, e
            continue
        refs_of[t["export"]] = translated[2]
        yield t, translated


def lean_vector_objects(v, pool):
    """The objects a lean4 composition or definition vector is given."""
    objects = {}
    for t in v["translations"]:
        objects.update(pool[t])
    for hex_object in v["objects"]:
        o = decode(bytes.fromhex(hex_object))
        objects[content_hash(o)] = o
    return objects


def lean_vector_export(v, pool):
    """Kernel composition of a lean4 composition or definition vector that has a release: the
    export and the cited goals it leaves open, or None."""
    try:
        return lean_vector_formed(v, pool)
    except Invalid:
        return None


def lean_vector_formed(v, pool):
    objects, checker = lean_vector_objects(v, pool), Link(from_text(v["language"]))
    if checker.hash not in LEAN_LANGUAGES and checker.hash in objects:
        lean_register(objects[checker.hash])
    if "definition" in v:
        return lean_export(None, None, objects, {}, v["release"], v["commit"], checker, lean_hash(v["definition"]),
                           v.get("format", "3.1.0"))
    goal, c = decode(bytes.fromhex(v["goal"])), decode(bytes.fromhex(v["construction"]))
    filling = {lean_hash(g): lean_hash(x) for g, x in v["filling"].items()}
    return lean_export(c, goal, objects, filling, v["release"], v["commit"], checker, None, v.get("format", "3.1.0"))


def lean_vector_exports(directory):
    """The exports that the lean4 vectors give the SHA-256 of, by vector: [(vector, export)], for
    tools that run a kernel on them. Raises Invalid if one's SHA-256 isn't the vector's."""
    file = json.loads((directory / "lean4.json").read_text())
    pool = {}
    for t, translated in lean_translations(directory, file["translations"]):
        if isinstance(translated, Invalid):
            raise translated
        pool[t["export"]] = translated[1]
    out = []
    for v in file["compositions"] + file["definitions"]:
        if v.get("export_sha256") is None or v["accepted"] is None:
            continue
        formed, _ = composed(lean_vector_export(v, pool))
        if digested((formed, None))[0] != v["export_sha256"]:
            raise Invalid(f"lean4.json: {v['name']}: export")
        out.append((v, formed))
    return out


def run_lean4(directory):
    failures = []
    file = json.loads((directory / "lean4.json").read_text())
    vectors, compositions, translations = file["vectors"], file["compositions"], file["translations"]
    definitions = file["definitions"]
    pool, refs_of = {}, {}
    for t, translated in lean_translations(directory, translations):
        name = f"lean4.json: the translation of {t['export']}"
        if isinstance(translated, Invalid):
            failures.append(f"{name}: {translated}")
            continue
        language, objects, refs, untranslated = translated
        pool[t["export"]], refs_of[t["export"]] = objects, refs
        if text_form(language) != t["language"]:
            failures.append(f"{name}: language")
        if [text_form(h) for h in sorted(objects)] != t["objects"]:
            failures.append(f"{name}: objects")
        if {lean_text_of(n): lean_ref_text(r) for n, r in refs.items()} != t["refs"]:
            failures.append(f"{name}: refs")
        if sorted(lean_text_of(n) for n in untranslated) != sorted(t["untranslated"]):
            failures.append(f"{name}: untranslated")
    for e in file["exports"]:
        try:
            _, _, refs, untranslated = lean_translate_language(lean_parse_export(e["export"], e.get("fields")),
                                                               refs_of[e["with"]])
            refused = False
            if "refs" in e and ({lean_text_of(n): lean_ref_text(r) for n, r in refs.items()} != e["refs"]
                                or sorted(lean_text_of(n) for n in untranslated) != sorted(e["untranslated"])):
                failures.append(f"lean4.json: the export {e['name']}: refs")
        except Invalid:
            refused = True
        if refused != e["refused"]:
            failures.append(f"lean4.json: the export {e['name']}: refused is {refused}")
    for key, o in (("family", LEAN_FAMILIES["lean4"]), ("base", LEAN_BASES["lean4"]),
                   ("facts_family", LEAN_FAMILIES["lean4-facts"]), ("facts_base", LEAN_BASES["lean4-facts"])):
        if file[key] != encode(o).hex() or file[f"{key}_hash"] != text_form(content_hash(o)):
            failures.append(f"lean4.json: the {key}")
    for release, h in file["languages"].items():
        if from_text(h) not in LEAN_LANGUAGES:
            failures.append(f"lean4.json: the language of {release} is no translation's")
    for v in vectors:
        name = f"lean4.json: {v['name']}"
        try:
            objects = {k: decode(bytes.fromhex(v[k])) for k in ("goal", "construction", "definition") if k in v}
            for o in objects.values():
                check_object(o)
            try:
                if "definition" in objects:
                    lean_definition(objects["definition"])
                elif "construction" in objects:
                    lean_construction(objects["construction"], objects["goal"])
                else:
                    lean_goal(objects["goal"])
                valid = True
            except (Invalid, KeyError):
                valid = False
            if valid != v["valid"]:
                failures.append(f"{name}: valid is {valid}")
        except Invalid as e:
            failures.append(f"{name}: {e}")
    for v in compositions:
        name = f"lean4.json: {v['name']}"
        goal = decode(bytes.fromhex(v["goal"]))
        c = decode(bytes.fromhex(v["construction"]))
        objects = lean_vector_objects(v, pool)
        filling = {lean_hash(g): lean_hash(x) for g, x in v["filling"].items()}
        if "release" not in v:
            if composed(lean_module(c, goal, objects, filling)) != (v["module"], v.get("open")):
                failures.append(f"{name}: module")
            continue
        checker = Link(from_text(v["language"]))
        export = lean_vector_export(v, pool)
        if digested(composed(export)) != (v["export_sha256"], v.get("open")):
            failures.append(f"{name}: export")
        elif export is not None:
            axioms = lean_axioms(c, goal, objects, filling, checker=checker)
            if [text_form(h) for h in axioms] != v["axioms"]:
                failures.append(f"{name}: axioms")
    for v in definitions:
        name = f"lean4.json: {v['name']}"
        objects = lean_vector_objects(v, pool)
        d = lean_hash(v["definition"])
        checker = Link(from_text(v["language"]))
        export = lean_vector_export(v, pool)
        if digested(composed(export)) != (v["export_sha256"], v.get("open")):
            failures.append(f"{name}: export")
        elif export is not None:
            if [text_form(h) for h in lean_axioms(None, None, objects, {}, d, checker)] != v["axioms"]:
                failures.append(f"{name}: axioms")
    count, more = run_lean4_programs(file, refs_of)
    counted = (vectors, compositions, translations, file["exports"], definitions)
    return sum(map(len, counted)) + count, failures + more


# --- Programs (spec/languages/lean4.md, Programs)


class LeanTerm:
    """An expression, written as a tree, to be put in a canonical table: `node` is an expression
    node whose children are LeanTerms, and whose levels are level nodes over plain indices."""

    def __init__(self, node, copy=None):
        self.node, self.copy = node, copy


def lean_effects_table(term):
    """The `lean4/expr` of `term`: its nodes, and those it copies from other tables, in a canonical
    table."""
    k = {"levels": [], "exprs": []}

    def level(spec):
        if spec == 0:
            k["levels"].append(["zero"])
        else:
            level(spec - 1)
            k["levels"].append(["succ", len(k["levels"]) - 1])
        return len(k["levels"]) - 1

    def add(t):
        if t.copy is not None:
            table, root = t.copy
            lo, eo = len(k["levels"]), len(k["exprs"])
            k["levels"].extend([n[0]] + [c + lo for c in n[1:]] if n[0] in ("succ", "max", "imax") else list(n)
                               for n in table["levels"])
            for n in table["exprs"]:
                if n[0] == "sort":
                    n = ["sort", n[1] + lo]
                elif n[0] == "const":
                    n = ["const", n[1], [l + lo for l in n[2]]]
                elif n[0] == "proj":
                    n = ["proj", n[1], n[2], n[3] + eo]
                elif n[0] in ("app", "lam", "forall", "let"):
                    n = [n[0]] + [c + eo for c in n[1:]]
                k["exprs"].append(n)
            return root + eo
        n = t.node
        if n[0] == "const":
            node = ["const", n[1], [level(l) for l in n[2]]]
        elif n[0] in ("app", "lam", "forall"):
            node = [n[0], add(n[1]), add(n[2])]
        else:
            node = list(n)
        k["exprs"].append(node)
        return len(k["exprs"]) - 1

    root = add(term)
    levels, exprs = lean_canonical(k, [root])
    return {"type": "lean4/expr", "uparams": 0, "levels": levels, "exprs": exprs}


class LeanLibrary:
    """The library's constants in one language of the family, by Lean name: `refs` maps each name
    to its reference."""

    def __init__(self, language, refs):
        self.language, self.refs = language, refs

    def c(self, name, levels=()):
        return LeanTerm(["const", self.refs[name], list(levels)])

    def app(self, f, *args):
        for a in args:
            f = LeanTerm(["app", f, a])
        return f

    def nat(self, n):
        return LeanTerm(["nat", str(n), self.refs["Nat"]])

    def str(self, s):
        return LeanTerm(["str", s, self.refs["String.ofList"], self.refs["Char.ofNat"]])

    def list(self, ty, xs):
        out = self.app(self.c("List.nil", [0]), ty)
        for x in reversed(xs):
            out = self.app(self.c("List.cons", [0]), ty, x, out)
        return out

    def data(self, d):
        """⌜d⌝, the expression of the datum `d`."""
        if isinstance(d, bool) or isinstance(d, Link):
            raise Invalid("not data")
        if isinstance(d, int):
            return self.app(self.c("Data.uint"), self.nat(d))
        if isinstance(d, bytes):
            return self.app(self.c("Data.bytes"),
                            self.list(self.c("UInt8"), [self.app(self.c("UInt8.ofNat"), self.nat(b)) for b in d]))
        if isinstance(d, str):
            return self.app(self.c("Data.text"), self.str(d))
        if isinstance(d, list):
            return self.app(self.c("Data.array"), self.list(self.c("Data"), [self.data(x) for x in d]))
        pair = self.app(self.c("Prod", [0, 0]), self.c("String"), self.c("Data"))
        keys = sorted(d, key=lambda k: encode(k))
        return self.app(self.c("Data.map"), self.list(pair, [
            self.app(self.c("Prod.mk", [0, 0]), self.c("String"), self.c("Data"), self.str(k), self.data(d[k]))
            for k in keys]))

    def action(self, a):
        """⌜a⌝: a request is [signature, operation, args], a halt is ["halt", result]."""
        if a[0] == "halt":
            return self.app(self.c("Action.halt"), self.data(a[1]))
        return self.app(self.c("Action.request"), self.str(a[0]), self.str(a[1]), self.data(a[2]))

    def goal(self, uses, prop):
        """The program goal of `uses` ([[signature, [operation, ...]], ...]) and the property `prop`,
        a `lean4/expr`: `Goal U P`."""
        if prop.get("type") != "lean4/expr" or prop["uparams"] != 0:
            raise Invalid("a property that isn't a lean4/expr without universe parameters")
        string = self.c("String")
        list_string = self.app(self.c("List", [0]), string)
        pair = self.app(self.c("Prod", [0, 0]), string, list_string)
        u = self.list(pair, [self.app(self.c("Prod.mk", [0, 0]), string, list_string, self.str(sig),
                                      self.list(string, [self.str(o) for o in ops])) for sig, ops in uses])
        t = self.app(self.c("Goal"), u, LeanTerm(None, (prop, len(prop["exprs"]) - 1)))
        return {"type": "goal", "language": Link(self.language), "spec": lean_effects_table(t)}

    def uses(self, goal):
        """The uses of `goal`, if it is a program goal: the goal formed from some uses and some
        property. Raises Invalid for any other goal."""
        not_program = Invalid("a goal that isn't a program goal")
        spec = goal["spec"]
        if goal["language"] != Link(self.language) or not isinstance(spec, dict) or spec.get("type") != "lean4/expr":
            raise not_program
        exprs = spec["exprs"]

        def spine(e):
            args = []
            while exprs[e][0] == "app":
                args.append(exprs[e][2])
                e = exprs[e][1]
            return e, args[::-1]

        def is_const(e, name):
            return exprs[e][0] == "const" and exprs[e][1] == self.refs[name]

        def text(e):
            if exprs[e][0] != "str":
                raise not_program
            return exprs[e][1]

        def elements(e):
            out = []
            while True:
                head, args = spine(e)
                if len(args) == 3 and is_const(head, "List.cons"):
                    out.append(args[1])
                    e = args[2]
                elif len(args) == 1 and is_const(head, "List.nil"):
                    return out
                else:
                    raise not_program

        head, args = spine(len(exprs) - 1)
        if len(args) != 2 or not is_const(head, "Goal"):
            raise not_program
        uses = []
        for pair in elements(args[0]):
            h, a = spine(pair)
            if len(a) != 4 or not is_const(h, "Prod.mk"):
                raise not_program
            uses.append([text(a[2]), [text(o) for o in elements(a[3])]])
        prop = lean_effects_table(LeanTerm(None, (spec, args[1])))
        prop["uparams"] = spec["uparams"]
        try:
            formed = self.goal(uses, prop)
        except Invalid:
            raise not_program
        if encode(formed) != encode(goal):
            raise not_program
        return uses

    def step_construction(self, a):
        """`@Eq.refl.{1} Action ⌜a⌝`, the construction of a step goal."""
        refl = self.app(self.c("Eq.refl", [1]), self.c("Action"), self.action(a))
        return {"type": "construction", "term": lean_effects_table(refl)}

    def machine(self, construction):
        """The machine of the program `construction`: `m`, if its term is
        `@Subtype.mk.{u} T P m h`. Raises Invalid for any other construction."""
        not_program = Invalid("a construction that isn't Subtype.mk of a machine and a proof")
        term = construction["term"]
        if not isinstance(term, dict) or term.get("type") != "lean4/expr" or not term["exprs"]:
            raise not_program
        exprs = term["exprs"]
        e, args = len(exprs) - 1, []
        while exprs[e][0] == "app":
            args.append(exprs[e][2])
            e = exprs[e][1]
        if len(args) != 4 or exprs[e][0] != "const" or exprs[e][1] != self.refs["Subtype.mk"]:
            raise not_program
        m = lean_effects_table(LeanTerm(None, (term, args[::-1][2])))
        m["uparams"] = term["uparams"]
        return m

    def safe(self, m, uses, prop):
        """`∀ input : Data, ∀ t : List Event, Machine.Trace m input t → And (Allowed uses t)
        (prop input t)`, with `m` the machine as it reads under the three binders."""
        def bvar(i):
            return LeanTerm(["bvar", i])

        def forall(ty, body):
            return LeanTerm(["forall", ty, body])

        trace = self.app(self.c("Machine.Trace"), m, bvar(1), bvar(0))
        holds = self.app(self.c("And"), self.app(self.c("Allowed"), uses, bvar(1)),
                         self.app(prop, bvar(2), bvar(1)))
        return forall(self.c("Data"),
                      forall(self.app(self.c("List", [0]), self.c("Event")), forall(trace, holds)))

    def split(self, goal, machine):
        """The obligation of `machine` against the program goal `goal` `@Goal U P`, and the sketch
        `@Subtype.mk.{2} Machine (fun m => ...) machine h` whose `h` cites it (Section 10.5).
        Raises Invalid if `goal` is no program goal."""
        self.uses(goal)
        if machine.get("type") != "lean4/expr" or machine["uparams"] != 0 or not machine["exprs"]:
            raise Invalid("a machine that isn't a lean4/expr without universe parameters")
        spec = goal["spec"]
        root = spec["exprs"][-1]
        uses = LeanTerm(None, (spec, spec["exprs"][root[1]][2]))
        prop = LeanTerm(None, (spec, root[2]))
        m = LeanTerm(None, (machine, len(machine["exprs"]) - 1))
        obligation = {"type": "goal", "language": Link(self.language),
                      "spec": lean_effects_table(self.safe(m, uses, prop))}
        hole = LeanTerm(["const", ["goal", Link(content_hash(obligation))], []])
        pred = LeanTerm(["lam", self.c("Machine"), self.safe(LeanTerm(["bvar", 2]), uses, prop)])
        term = self.app(self.c("Subtype.mk", [2]), self.c("Machine"), pred, m, hole)
        return obligation, {"type": "construction", "term": lean_effects_table(term)}

    def step_goal(self, machine, d, responses, a):
        """The goal that `machine`, started with `d` and resumed with each of `responses`, takes
        the action `a` next."""
        m = LeanTerm(None, (machine, len(machine["exprs"]) - 1))
        state = self.app(self.c("Machine.State"), m)
        p = self.app(self.c("Machine.start"), m, self.data(d))
        for r in responses:
            fst = self.app(self.c("Prod.fst", [0, 0]), state, self.c("Action"), p)
            p = self.app(self.c("Machine.resume"), m, fst, self.data(r))
        snd = self.app(self.c("Prod.snd", [0, 0]), state, self.c("Action"), p)
        eq = self.app(self.c("Eq", [1]), self.c("Action"), snd, self.action(a))
        return {"type": "goal", "language": Link(self.language), "spec": lean_effects_table(eq)}


def run_lean4_programs(file, refs_of):
    """The vectors of `programs` in lean4.json: the library's references, the uses read from each
    goal, and each step goal."""
    failures = []
    programs = file["programs"]
    language = from_text(file["languages"]["4.35.0"])
    table = {n: ref for n, _, ref in lean_table(Link(language))}
    refs = {lean_text_of(n): r for n, r in refs_of["lean4/programs.ndjson"].items()}
    library = LeanLibrary(language, {n: refs.get(n, table.get(n)) for n in programs["library"]})
    compositions = {c["name"]: c for c in file["compositions"]}
    if {n: lean_ref_text(r) for n, r in library.refs.items()} != programs["library"]:
        failures.append("lean4.json: the library's references")
    for v in programs["goals"]:
        name = f"lean4.json: the uses of {v['name']}"
        goal = decode(bytes.fromhex(v["goal"]))
        if text_form(content_hash(goal)) != v["goal_hash"]:
            failures.append(f"{name}: goal_hash")
        try:
            uses = library.uses(goal)
        except Invalid:
            uses = None
        if uses != v["uses"]:
            failures.append(name)
    for v in programs["steps"]:
        name = f"lean4.json: the step goal of {v['name']}"
        machine = decode(bytes.fromhex(v["machine"]))["term"]
        a = v["action"]
        a = (["halt", decode(bytes.fromhex(a["halt"]))] if "halt" in a
             else [a["request"][0], a["request"][1], decode(bytes.fromhex(a["request"][2]))])
        goal = library.step_goal(machine, decode(bytes.fromhex(v["input"])),
                                 [decode(bytes.fromhex(r)) for r in v["responses"]], a)
        if encode(goal).hex() != v["goal"]:
            failures.append(name)
        if encode(library.step_construction(a)).hex() != compositions[v["name"]]["construction"]:
            failures.append(f"{name}: its construction")
    for v in programs["machines"]:
        name = f"lean4.json: the machine of {v['name']}"
        try:
            m = {"type": "construction", "term": library.machine(decode(bytes.fromhex(v["program"])))}
            m = encode(m).hex()
        except Invalid:
            m = None
        if m != v["machine"]:
            failures.append(name)
    for v in programs["splits"]:
        name = f"lean4.json: the split of {v['name']}"
        goal = decode(bytes.fromhex(v["goal"]))
        machine = decode(bytes.fromhex(v["machine"]))["term"]
        try:
            obligation, sketch = library.split(goal, machine)
        except Invalid:
            obligation = sketch = None
        got = [None if x is None else encode(x).hex() for x in (obligation, sketch)]
        hashes = [None if x is None else text_form(content_hash(x)) for x in (obligation, sketch)]
        if got != [v["obligation"], v["sketch"]] or hashes != [v["obligation_hash"], v["sketch_hash"]]:
            failures.append(name)
    count = sum(len(programs[k]) for k in ("goals", "steps", "machines", "splits"))
    return count, failures


# --- The identity function of lean4 (spec/languages/lean4.md, Identity)


def lean_identity_key(language, k):
    """The identity key of a goal in the language that the link `language` names, that states the
    `lean4/expr` `k`."""
    builtin = {n: ref for n, _, ref in lean_table(language)}

    def digest(array):
        return hashlib.sha256(encode(array)).digest()

    def ref_key(r):
        if r[0] in ("def", "goal", "value"):
            return r[1].hash
        if r[0] == "member":
            return [r[1].hash, r[2]]
        raise Invalid("a reference with no key")

    levels = []
    for n in k["levels"]:
        if n[0] in ("succ", "max", "imax"):
            levels.append(digest([n[0]] + [levels[i] for i in n[1:]]))
        else:
            levels.append(digest(list(n)))

    def const(r, us):
        return digest(["const", ref_key(r), list(us)])

    false = const(builtin["False"], [])
    exprs = []
    for i, n in enumerate(k["exprs"]):
        if n[0] == "app":
            args, head = [], i
            while k["exprs"][head][0] == "app":
                args.insert(0, exprs[k["exprs"][head][2]])
                head = k["exprs"][head][1]
            h = k["exprs"][head]
            us = [levels[l] for l in h[2]] if h[0] == "const" else None
            is_ = lambda b, nl, arity: h[0] == "const" and h[1] == builtin[b] and len(us) == nl and len(args) == arity
            applied = lambda f, xs: f if not xs else digest(["app", applied(f, xs[:-1]), xs[-1]])
            if is_("Not", 0, 1):
                key = digest(["forall", args[0], false])
            elif is_("Ne", 1, 3):
                key = digest(["forall", applied(const(builtin["Eq"], us), args), false])
            elif is_("GT.gt", 1, 4):
                key = applied(const(builtin["LT.lt"], us), args[:2] + [args[3], args[2]])
            elif is_("GE.ge", 1, 4):
                key = applied(const(builtin["LE.le"], us), args[:2] + [args[3], args[2]])
            else:
                key = digest(["app", exprs[n[1]], exprs[n[2]]])
        elif n[0] == "sort":
            key = digest(["sort", levels[n[1]]])
        elif n[0] == "const":
            key = const(n[1], [levels[l] for l in n[2]])
        elif n[0] in ("lam", "forall", "let"):
            key = digest([n[0]] + [exprs[j] for j in n[1:]])
        elif n[0] == "proj":
            key = digest(["proj", ref_key(n[1]), n[2], exprs[n[3]]])
        elif n[0] in ("nat", "str", "bytes"):
            key = digest(n[:2])
        else:
            key = digest(list(n))
        exprs.append(key)
    return encode(["lean4/identity", language, k["uparams"], exprs[-1]])


def run_lean4_identity(directory):
    failures, file = [], "lean4-identity.json"
    data = json.loads((directory / file).read_text())
    for v in data["vectors"]:
        name = f"{file}: {v['name']}"
        try:
            goal = decode(bytes.fromhex(v["goal"]))
            spec = lean_goal(goal)
            k = lean_identity_key(goal["language"], spec[1])
        except (Invalid, KeyError) as e:
            failures.append(f"{name}: {e!r}")
            continue
        if k.hex() != v["identity_key"]:
            failures.append(f"{name}: identity key differs")
        if text_form(multihash(k)) != v["identity"]:
            failures.append(f"{name}: identity hash differs")
    for v in data["sources"]:
        name = f"{file}: {v['name']}"
        ex = lean_parse_export((directory / v["export"]).read_text())
        fixed = {tuple(n.split(".")): [r[0]] + [Link(from_text(x)) for x in r[1:]] for n, r in v["fixed"].items()}
        builtins = lean_parse_export((directory / "lean4/builtins.ndjson").read_text())
        _, _, with_refs, _ = lean_translate_language(builtins)
        h, _, refs, _ = lean_translate_language(ex, {**with_refs, **fixed})
        language = Link(h)
        k = lean_identity_key(language, lean_declared_type(ex, refs, ("sha256_identity",), language))
        if k.hex() != v["identity_key"]:
            failures.append(f"{name}: identity key differs")
        if text_form(multihash(k)) != v["identity"]:
            failures.append(f"{name}: identity hash differs")
    return len(data["vectors"]) + len(data["sources"]), failures


# --- The Verus language definition (spec/languages/verus.md)


VERUS_EXCLUDED = {
    "admit", "asm", "assume", "assume_specification", "env", "extern", "global_asm", "include",
    "include_bytes", "include_str", "macro_rules", "mod", "naked_asm", "option_env", "unsafe",
    "verus",
}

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


# --- The Rocq language definition (spec/languages/rocq.md)


ROCQ_RESERVED = {"Corelib", "Ltac2"}
ROCQ_IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_]*\Z")


def rocq_text(text):
    if text == "":
        raise Invalid("empty Rocq text")
    if any((ord(c) < 0x20 or 0x7F <= ord(c) <= 0x9F) and c not in "\t\n" for c in text):
        raise Invalid("a control character in Rocq text")
    if text[0] in " \t\n" or text[-1] in " \t\n":
        raise Invalid("Rocq text that begins or ends with whitespace")
    if re.search(r"\.[ \t\n]", text) or text.endswith("."):
        raise Invalid("Rocq text that ends a sentence")
    return text


def rocq_link_list(items, what):
    if not isinstance(items, list) or not all(isinstance(x, Link) for x in items):
        raise Invalid(f"{what} that are not links")
    return [x.hash for x in items]


def rocq_source(value):
    """A `spec` or `term` as (imports, text, links)."""
    if not isinstance(value, dict) or value.get("type") != "rocq/source":
        raise Invalid("a form that isn't rocq/source")
    if set(value) != {"type", "imports", "text", "links"}:
        raise Invalid("a source form without exactly its keys")
    imports = rocq_link_list(value["imports"], "imports")
    if len(set(imports)) != len(imports):
        raise Invalid("imports that repeat")
    if not isinstance(value["text"], str):
        raise Invalid("text that is not text")
    text = rocq_text(value["text"])
    refs = value["links"]
    if not isinstance(refs, list):
        raise Invalid("links that are not a list")
    for r in refs:
        lean_source_ref(r)
    ascending(refs)
    check_named(text, refs)
    return imports, text, refs


def rocq_file(value):
    """A definition's `body` as (path, text, requires)."""
    if not isinstance(value, dict) or value.get("type") != "rocq/file":
        raise Invalid("a body that is not rocq/file")
    if set(value) != {"type", "path", "text", "requires"}:
        raise Invalid("a file form without exactly its keys")
    if not isinstance(value["path"], str) or not isinstance(value["text"], str):
        raise Invalid("a path or text that is not text")
    path, text = value["path"], value["text"]
    requires = rocq_link_list(value["requires"], "requires")
    parts = path.split(".")
    if len(parts) < 2 or not all(ROCQ_IDENTIFIER.match(p) for p in parts) or parts[0] in ROCQ_RESERVED:
        raise Invalid("a path a library file cannot have")
    if text == "" or any((ord(c) < 0x20 or 0x7F <= ord(c) <= 0x9F) and c not in "\t\n" for c in text):
        raise Invalid("a file text that is empty or has a control character")
    if "bafyrei" in text:
        raise Invalid("a file text with bafyrei")
    if any(not a < b for a, b in zip(requires, requires[1:])):
        raise Invalid("requires not in strictly ascending order")
    return path, text, requires


# The language of Rocq 9.3.0: the git trees of the libraries and plugins it ships (rocq, Section 2).
ROCQ_LANGUAGE = language_object("rocq", {
    "type": "rocq/prelude",
    "theories": "ee16b4a05d720d9f8a8a358507d545d94c777284",
    "plugins": "012a36b0080080ff17f24c2b2690a0e307b2f56d",
})
ROCQ_HASH = content_hash(ROCQ_LANGUAGE)


def rocq_language(m):
    if m["language"] != Link(ROCQ_HASH):
        raise Invalid("an object that is not in rocq")


def rocq_goal(m):
    rocq_language(m)
    imports, text, refs = rocq_source(m["spec"])
    if any(r[0] == "goal" for r in refs):
        raise Invalid("a spec that cites a goal")
    return imports, text, refs


def rocq_definition(m):
    rocq_language(m)
    return rocq_file(m["body"])


def rocq_construction(c):
    return rocq_source(c["term"])


def rocq_compose(language, objects, filling, root):
    """The files that composition forms, in order, as {"path", "contents"}, and the
    sorted hashes of the cited goals left open. `root` forms the first file."""
    files = {}  # file path -> (needs, contents)
    paths = {}  # logical path -> definition hash
    open_goals = set()

    def requires(names):
        return "".join(f"Require Import {n}.\n" for n in names)

    def at(h, kind):
        o = objects.get(h)
        if o is None or o["type"] != kind:
            raise Invalid(f"a link that names no {kind} where one belongs")
        return o

    def library(h):
        d = at(h, "definition")
        if d["language"] != Link(language):
            raise Invalid("a definition in another language")
        path, text, required = rocq_definition(d)
        if path in paths:
            if paths[path] != h:
                raise Invalid("two definitions with the same path")
            return path
        paths[path] = h
        needs = {library(x) for x in required}
        files[path.replace(".", "/") + ".v"] = (needs, text)
        return path

    def referred(refs):
        out = []
        for r in refs:
            if r[0] == "value":
                c, g = r[1].hash, r[2].hash
                out.append(construction_file(text_form(c), at(c, "construction"), at(g, "goal")))
        for r in refs:
            if r[0] == "goal":
                out.append(hole_file(r[1].hash))
        return sorted(out)

    def goal_file(g):
        name = "goal_" + text_form(content_hash(g))
        if name + ".v" in files:
            return name
        if g["language"] != Link(language):
            raise Invalid("a goal in another language")
        imports, text, refs = rocq_goal(g)
        files[name + ".v"] = (set(), "")
        lines = [library(i) for i in imports]
        cited = referred(refs)
        files[name + ".v"] = (set(lines) | set(cited),
                              requires(lines) + requires(cited) + f"Definition {name} :=\n{text}.\n")
        return name

    def construction_file(name, c, goal):
        if name + ".v" in files:
            return name
        imports, text, refs = rocq_construction(c)
        files[name + ".v"] = (set(), "")
        type_name = goal_file(goal)
        spec_imports, _, _ = rocq_goal(goal)
        lines = [library(i) for i in spec_imports] + [library(i) for i in imports]
        cited = referred(refs)
        files[name + ".v"] = (set(lines) | {type_name} | set(cited),
                              requires(lines) + requires([type_name]) + requires(cited)
                              + f"Definition {name} : {type_name} :=\n{text}.\n")
        return name

    def hole_file(h):
        name = text_form(h)
        if name + ".v" in files:
            return name
        goal = at(h, "goal")
        if h in filling:
            return construction_file(name, at(filling[h], "construction"), goal)
        open_goals.add(h)
        type_name = goal_file(goal)
        files[name + ".v"] = ({type_name}, requires([type_name]) + f"Axiom {name} : {type_name}.\n")
        return name

    root(library, construction_file)
    placed, out = set(), []
    while len(out) < len(files):
        ready = sorted(p for p, (needs, _) in files.items()
                       if p[:-2].replace("/", ".") not in placed and needs <= placed)
        if not ready:
            return None
        out.append({"path": ready[0], "contents": files[ready[0]][1]})
        placed.add(ready[0][:-2].replace("/", "."))
    return out, sorted(open_goals)


def rocq_files(c, goal, objects, filling):
    def root(library, construction_file):
        construction_file(text_form(content_hash(c)), c, goal)
    try:
        rocq_goal(goal)
        return rocq_compose(ROCQ_HASH, objects, filling, root)
    except (Invalid, KeyError, TypeError):
        return None


def rocq_definition_files(d, objects):
    def root(library, construction_file):
        library(content_hash(d))
    try:
        result = rocq_compose(ROCQ_HASH, {**objects, content_hash(d): d}, {}, root)
    except (Invalid, KeyError, TypeError):
        return None
    return None if result is None else result[0]


def run_rocq(directory):
    data = json.loads((directory / "rocq.json").read_text())
    failures, vectors = [], data["vectors"]
    if bytes.fromhex(data["language"]) != encode(ROCQ_LANGUAGE) or data["language_hash"] != text_form(ROCQ_HASH):
        failures.append("rocq.json: the language")
    rocq_family = family_object("rocq")
    if bytes.fromhex(data["family"]) != encode(rocq_family) or data["family_hash"] != text_form(content_hash(rocq_family)):
        failures.append("rocq.json: the family")

    def objects_of(v):
        objects = {}
        for hex_object in v["objects"]:
            o = decode(bytes.fromhex(hex_object))
            check_object(o)
            objects[content_hash(o)] = o
        return objects

    def valid(check, *args):
        try:
            check(*args)
            return True
        except Invalid:
            return False

    for v in vectors:
        name = f"rocq.json: {v['name']}"
        try:
            if "definition" in v:
                d = decode(bytes.fromhex(v["definition"]))
                check_object(d)
                ok = valid(rocq_definition, d)
                if ok != v["valid"]:
                    failures.append(f"{name}: valid is {ok}")
                elif "files" in v and rocq_definition_files(d, objects_of(v)) != v["files"]:
                    failures.append(f"{name}: files")
                continue
            goal = decode(bytes.fromhex(v["goal"]))
            check_object(goal)
            if "construction" not in v:
                ok = valid(rocq_goal, goal)
                if ok != v["valid"]:
                    failures.append(f"{name}: valid is {ok}")
                continue
            construction = decode(bytes.fromhex(v["construction"]))
            check_object(construction)
            ok = valid(rocq_construction, construction)
            if ok != v["valid"]:
                failures.append(f"{name}: valid is {ok}")
                continue
            if not ok:
                continue
            filling = {lean_hash(g): lean_hash(c) for g, c in v["filling"].items()}
            if composed(rocq_files(construction, goal, objects_of(v), filling)) != (v["files"], v.get("open")):
                failures.append(f"{name}: files")
        except Invalid as e:
            failures.append(f"{name}: {e}")
    return len(vectors), failures


# --- The Dafny language definition (spec/languages/dafny.md)


DAFNY_EXCLUDED = {"assume", "expect", "import", "include", "module", "print"}


def dafny_text(b):
    try:
        text = b.decode("utf-8")
    except UnicodeDecodeError:
        raise Invalid("Dafny text that is not UTF-8")
    if text == "":
        raise Invalid("empty Dafny text")
    if any((ord(c) < 0x20 or ord(c) == 0x7F) and c not in "\t\n" for c in text):
        raise Invalid("a control character in Dafny text")
    if text[0] in " \t\n" or text[-1] in " \t\n":
        raise Invalid("Dafny text that begins or ends with whitespace")
    if "@" in text:
        raise Invalid("Dafny text with @")
    if "//" in text or "/*" in text:
        raise Invalid("Dafny text with a comment")
    if re.search(r"\{[ \t\n]*:", text):
        raise Invalid("Dafny text with an attribute")
    if DAFNY_EXCLUDED & set(re.findall(r"[A-Za-z0-9_]+", text)):
        raise Invalid("Dafny text with an excluded word")
    if re.search(r"(?<![A-Za-z0-9_])decreases[ \t\n]*\*", text):
        raise Invalid("Dafny text with decreases *")
    return text


# --- Languages of text with a table of links: verus and dafny (spec/languages/verus.md and dafny.md)


class TextLanguage:
    """A language whose forms are text and a table of `goal` and `def` links:
    `check` checks its text, `goal_keywords` and `definition_keywords` are the keywords a spec and
    a body begin with, `open_declaration` declares an open cited goal from its spec, and `start`
    and `end` enclose the module."""

    def __init__(self, name, prelude, check, goal_keywords, definition_keywords, open_declaration, start="",
                 end=""):
        self.name = name
        self.check = check
        self.goal_keywords = goal_keywords
        self.definition_keywords = definition_keywords
        self.keywords = goal_keywords + definition_keywords
        self.open_declaration = open_declaration
        self.start, self.end = start, end
        self.family = family_object(name)
        self.language = language_object(name, dict(prelude, type=f"{name}/prelude"))
        self.hash = content_hash(self.language)

    def keyword(self, text):
        """The keyword that `text` begins with, directly followed by `(`, or None."""
        return next((k for k in sorted(self.keywords, key=len, reverse=True) if text.startswith(k + "(")), None)

    def named(self, text, name):
        keyword = self.keyword(text)
        return f"{keyword} {name}{text[len(keyword):]}"

    def source(self, form):
        """A form's (text, links), if it is well-formed (Sections 3.1, 3.5 and 3.6)."""
        if not isinstance(form, dict) or form.get("type") != f"{self.name}/source":
            raise Invalid(f"a form that isn't {self.name}/source")
        if set(form) != {"type", "text", "links"}:
            raise Invalid("a source form without exactly its keys")
        if not isinstance(form["text"], str):
            raise Invalid("text that is not text")
        text = self.check(form["text"].encode())
        refs = form["links"]
        if not isinstance(refs, list):
            raise Invalid("links that are not a list")
        for r in refs:
            if not (isinstance(r, list) and len(r) == 2 and r[0] in ("goal", "def") and isinstance(r[1], Link)):
                raise Invalid("a link that is neither a goal nor a def reference")
        ascending(refs)
        check_named(text, refs)
        return text, refs

    def check_language(self, m):
        if m["language"] != Link(self.hash):
            raise Invalid(f"an object that is not in {self.name}")

    def goal(self, m):
        self.check_language(m)
        text, refs = self.source(m["spec"])
        if self.keyword(text) not in self.goal_keywords:
            raise Invalid("a spec that does not begin with a goal's keyword")
        if self.name == "dafny" and "modifies" in re.findall(r"[A-Za-z0-9_]+", text):
            raise Invalid("a spec with modifies")
        if any(r[0] == "goal" for r in refs):
            raise Invalid("a spec that cites a goal")
        return text, refs

    def definition(self, m):
        self.check_language(m)
        text, refs = self.source(m["body"])
        if self.keyword(text) not in self.definition_keywords:
            raise Invalid("a body that does not begin with a definition's keyword")
        if any(r[0] == "goal" for r in refs):
            raise Invalid("a body that cites a goal")
        return text, refs

    def construction(self, c):
        text, refs = self.source(c["term"])
        if not (text.startswith("{") and text.endswith("}")):
            raise Invalid("a term that is not a block")
        return text, refs

    @staticmethod
    def needs(*sources):
        return {text_form(r[1].hash) for s in sources for r in s[1]}

    def compose(self, objects, filling, roots):
        """The declarations of the objects that `roots` involve, as composition gives them: name ->
        (needs, text), and the cited goals left open."""
        declarations, open_goals = {}, set()

        def at(h, kind):
            o = objects.get(h)
            if o is None or o["type"] != kind:
                raise Invalid(f"a {kind} that is missing")
            return o

        todo = list(roots)
        while todo:
            item = todo.pop()
            if item[0] == "def":
                h = item[1]
                name = text_form(h)
                if name in declarations:
                    continue
                body = self.definition(at(h, "definition"))
                declarations[name] = (self.needs(body), f"{self.named(body[0], name)}\n\n")
                todo += [(r[0], r[1].hash) for r in body[1]]
            elif item[0] == "construction":
                _, name, c, g = item
                if name in declarations:
                    continue
                spec, term = self.goal(g), self.construction(c)
                declarations[name] = (self.needs(spec, term), f"{self.named(spec[0], name)}\n{term[0]}\n\n")
                todo += [(r[0], r[1].hash) for r in spec[1] + term[1]]
            else:
                h = item[1]
                g = at(h, "goal")
                name = text_form(h)
                if h in filling:
                    todo.append(("construction", name, at(filling[h], "construction"), g))
                elif name not in declarations:
                    spec = self.goal(g)
                    open_goals.add(h)
                    declarations[name] = (self.needs(spec), self.open_declaration(self, spec[0], name))
                    todo += [(r[0], r[1].hash) for r in spec[1]]
        return declarations, open_goals

    def place(self, declarations):
        """The module of `declarations`, each placed once its needs are, or None for a cycle."""
        module, placed = self.start, set()
        while len(placed) < len(declarations):
            ready = sorted(
                n for n, (needs, _) in declarations.items() if n not in placed and needs <= placed
            )
            if not ready:
                return None
            module += declarations[ready[0]][1]
            placed.add(ready[0])
        return module + self.end

    def module(self, c, goal, objects, filling):
        """The module that composition forms and the sorted hashes of the cited goals it leaves
        open, or None if composition fails."""
        try:
            self.goal(goal)
            root = ("construction", text_form(content_hash(c)), c, goal)
            declarations, open_goals = self.compose(objects, filling, [root])
        except (Invalid, KeyError):
            return None
        module = self.place(declarations)
        return None if module is None else (module, sorted(open_goals))

    def definition_module(self, d, objects):
        """A definition's own module, or None if composition fails."""
        try:
            declarations, _ = self.compose({**objects, content_hash(d): d}, {}, [("def", content_hash(d))])
        except (Invalid, KeyError):
            return None
        return self.place(declarations)

    def run(self, directory):
        file = f"{self.name}.json"
        data = json.loads((directory / file).read_text())
        failures, vectors = [], data["vectors"]
        if bytes.fromhex(data["language"]) != encode(self.language) or data["language_hash"] != text_form(self.hash):
            failures.append(f"{file}: the language")
        if bytes.fromhex(data["family"]) != encode(self.family) \
                or data["family_hash"] != text_form(content_hash(self.family)):
            failures.append(f"{self.name}.json: the family")

        def objects_of(v):
            out = {}
            for hex_object in v.get("objects", []):
                o = decode(bytes.fromhex(hex_object))
                check_object(o)
                out[content_hash(o)] = o
            return out

        def valid(check, *args):
            try:
                check(*args)
                return True
            except Invalid:
                return False

        for v in vectors:
            name = f"{file}: {v['name']}"
            try:
                if "definition" in v:
                    d = decode(bytes.fromhex(v["definition"]))
                    check_object(d)
                    ok = valid(self.definition, d)
                    if ok != v["valid"]:
                        failures.append(f"{name}: valid is {ok}")
                    elif "module" in v and self.definition_module(d, objects_of(v)) != v["module"]:
                        failures.append(f"{name}: module")
                    continue
                goal = decode(bytes.fromhex(v["goal"]))
                check_object(goal)
                if "construction" not in v:
                    ok = valid(self.goal, goal)
                    if ok != v["valid"]:
                        failures.append(f"{name}: valid is {ok}")
                    continue
                c = decode(bytes.fromhex(v["construction"]))
                check_object(c)
                ok = valid(self.construction, c)
                if ok != v["valid"]:
                    failures.append(f"{name}: valid is {ok}")
                    continue
                if not ok:
                    continue
                filling = {lean_hash(g): lean_hash(x) for g, x in v["filling"].items()}
                if composed(self.module(c, goal, objects_of(v), filling)) != (v["module"], v.get("open")):
                    failures.append(f"{name}: module")
            except Invalid as e:
                failures.append(f"{name}: {e}")
        return len(vectors), failures


VERUS = TextLanguage(
    "verus",
    # The language of Verus 0.2026.11.02.8bf68ee: the git tree of the vstd it ships (verus, Section 2).
    {"vstd": "63d4b2526a2957d848aa677fb6052cbd967bdea3"},
    lambda b: verus_text(b),
    ("fn", "proof fn"),
    ("spec fn",),
    lambda lang, spec, name: f"#[verifier::external_body]\n{lang.named(spec, name)}\n{{ unimplemented!() }}\n\n",
    "#![no_std]\nextern crate alloc;\nuse alloc::vec::Vec;\nuse vstd::prelude::*;\n\nverus! {\n\n",
    "}\n",
)


DAFNY = TextLanguage(
    "dafny",
    {},
    lambda b: dafny_text(b),
    ("method", "lemma"),
    ("function", "predicate", "ghost function", "ghost predicate"),
    lambda lang, spec, name: f"{lang.named(spec, '{:axiom} ' + name)}\n\n",
)


def run_verus(directory):
    return VERUS.run(directory)


def run_dafny(directory):
    return DAFNY.run(directory)


# --- The Bend 2 language definition (spec/languages/bend2.md)


BEND2_EXCLUDED = {"import", "unsafe"}


def bend2_text(b):
    try:
        text = b.decode("utf-8")
    except UnicodeDecodeError:
        raise Invalid("Bend text that is not UTF-8")
    if text == "":
        raise Invalid("empty Bend text")
    if any((ord(c) < 0x20 or ord(c) == 0x7F) and c != "\n" for c in text):
        raise Invalid("a control character in Bend text")
    if text[0] in " \n" or text[-1] in " \n":
        raise Invalid("Bend text that begins or ends with a blank")
    if "#" in text:
        raise Invalid("Bend text with a comment")
    if "?" in text:
        raise Invalid("Bend text with ?")
    if BEND2_EXCLUDED & set(re.findall(r"[A-Za-z0-9_]+", text)):
        raise Invalid("Bend text with an excluded word")
    return text


class Bend2Language(TextLanguage):
    """`bend2`: a spec is a law's text and a term or a body is a parameter list, a line feed and
    a body; composition writes a law and a def for each, indented, with `self` replaced by the
    declaration's name."""

    def __init__(self):
        super().__init__(
            "bend2",
            # The language of Bend 2.0.41: the SHA-256 of its base.bend (bend2, Section 2).
            {"base": "bf00428ba6320fc92de5db11d2c2efd59ebbea8716b0ff8406b19e6f0a97676a"},
            bend2_text, (), (), None, "import Base\n\n",
        )

    @staticmethod
    def split(text):
        head, line_feed, body = text.partition("\n")
        if not head.startswith("(") or body == "":
            raise Invalid("a text whose first line is not a parameter list followed by a body")
        return head, body

    @staticmethod
    def indent(text):
        return "\n".join("  " + line if line else "" for line in text.split("\n"))

    def law(self, name, spec):
        return f"law {name}:\n{self.indent(spec)}\n\n"

    def defined(self, name, text):
        text = re.sub(r"[A-Za-z0-9_]+", lambda w: name if w.group(0) == "self" else w.group(0), text)
        head, body = self.split(text)
        return f"def {name}{head}:\n{self.indent(body)}\n\n"

    def goal(self, m):
        self.check_language(m)
        text, refs = self.source(m["spec"])
        if any(r[0] == "goal" for r in refs):
            raise Invalid("a spec that cites a goal")
        if "self" in re.findall(r"[A-Za-z0-9_]+", text):
            raise Invalid("a spec with self")
        return text, refs

    def definition(self, m):
        self.check_language(m)
        text, refs = self.source(m["body"])
        self.split(text)
        if any(r[0] == "goal" for r in refs):
            raise Invalid("a body that cites a goal")
        return text, refs

    def construction(self, c):
        text, refs = self.source(c["term"])
        if not self.split(text)[0].endswith(")"):
            raise Invalid("a term whose first line is not a parameter list")
        return text, refs

    def compose(self, objects, filling, roots):
        declarations, open_goals = {}, set()

        def at(h, kind):
            o = objects.get(h)
            if o is None or o["type"] != kind:
                raise Invalid(f"a {kind} that is missing")
            return o

        todo = list(roots)
        while todo:
            item = todo.pop()
            if item[0] == "def":
                name = text_form(item[1])
                if name in declarations:
                    continue
                body = self.definition(at(item[1], "definition"))
                declarations[name] = (self.needs(body), self.defined(name, body[0]))
                todo += [(r[0], r[1].hash) for r in body[1]]
            elif item[0] == "construction":
                _, name, c, g = item
                if name in declarations:
                    continue
                spec, term = self.goal(g), self.construction(c)
                declarations[name] = (self.needs(spec, term), self.law(name, spec[0]) + self.defined(name, term[0]))
                todo += [(r[0], r[1].hash) for r in spec[1] + term[1]]
            else:
                h = item[1]
                g = at(h, "goal")
                name = text_form(h)
                if g["language"] != Link(self.hash):
                    raise Invalid("a cited goal in another language")
                if h in filling:
                    todo.append(("construction", name, at(filling[h], "construction"), g))
                elif name not in declarations:
                    spec = self.goal(g)
                    open_goals.add(h)
                    declarations[name] = (self.needs(spec), self.law(name, spec[0]) + f"@unsafe def {name}():\n  {name}()\n\n")
                    todo += [(r[0], r[1].hash) for r in spec[1]]
        return declarations, open_goals


BEND2 = Bend2Language()


def run_bend2(directory):
    return BEND2.run(directory)


# --- common effect signatures (spec/signatures.md)


def signature_sections(spec):
    """Each signature section of spec/signatures.md, by name: its CDDL text, with a line feed after
    each line, and its operations from the table, as name -> (args, response, safety)."""
    sections = {}
    for match in re.finditer(r"^## \d+\. ([a-z]+)\n(.*?)(?=^## )", spec, re.MULTILINE | re.DOTALL):
        name, text = match.groups()
        block = re.search(r"^```cddl\n(.*?)^```", text, re.MULTILINE | re.DOTALL)
        if block is None:
            continue
        operations = {}
        for row in re.findall(r"^\| `([a-z_]+)` +\| `([a-z-]+)` +\| `([a-z-]+)` +\| `([a-z]+)` +\|$", text, re.MULTILINE):
            operations[row[0]] = row[1:]
        sections[name] = (block.group(1), operations)
    return sections


class Unsupported(Exception):
    """A JSON Schema keyword outside the subset that the vectors use."""


def json_text(text):
    """The JSON value of `text` (https://www.rfc-editor.org/rfc/rfc8259), or Invalid."""
    def constant(name):
        raise Invalid(f"{name} is not JSON")
    try:
        return json.loads(text, parse_constant=constant)
    except ValueError as e:
        raise Invalid(str(e))


def json_type(value):
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "boolean"
    if isinstance(value, (int, float)):
        return "number"
    if isinstance(value, str):
        return "string"
    return "array" if isinstance(value, list) else "object"


def json_equal(a, b):
    if json_type(a) != json_type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(json_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(json_equal(a[k], b[k]) for k in a)
    return a == b


def schema_valid(schema, value):
    """Whether `value` is valid against `schema` under JSON Schema 2020-12, for the keywords
    `type`, `enum`, `const`, `properties`, `required`, `additionalProperties`, `minimum` and
    `maximum`. Any other keyword raises Unsupported, so this never answers for a schema it doesn't
    understand."""
    if isinstance(schema, bool):
        return schema
    for keyword in schema:
        if keyword not in ("type", "enum", "const", "properties", "required",
                           "additionalProperties", "minimum", "maximum"):
            raise Unsupported(keyword)
    kind = json_type(value)
    if "type" in schema:
        wanted = schema["type"]
        if kind != wanted and not (wanted == "integer" and kind == "number" and value == int(value)):
            return False
    if "enum" in schema and not any(json_equal(value, e) for e in schema["enum"]):
        return False
    if "const" in schema and not json_equal(value, schema["const"]):
        return False
    if kind == "number":
        if "minimum" in schema and value < schema["minimum"]:
            return False
        if "maximum" in schema and value > schema["maximum"]:
            return False
    if kind == "object":
        properties = schema.get("properties", {})
        if not all(k in value for k in schema.get("required", [])):
            return False
        for k, v in value.items():
            sub = properties.get(k, schema.get("additionalProperties", True))
            if not schema_valid(sub, v):
                return False
    return True


# The one language of `effects`.
EFFECTS_LANGUAGE = language_object("effects", {"type": "effects/prelude"})


def run_signatures(directory):
    failures = []
    vectors = json.loads((directory / "signatures.json").read_text())["signatures"]
    sections = signature_sections((directory.parent / "spec" / "signatures.md").read_text())
    for v in vectors:
        name = f"signatures.json: {v['name']}"
        try:
            b = bytes.fromhex(v["definition"])
            d = decode(b)
            check_object(d)
            if d["type"] != "definition" or d["language"] != Link(content_hash(EFFECTS_LANGUAGE)):
                raise Invalid("not a definition in effects")
            if text_form(content_hash(d)) != v["content_hash"]:
                failures.append(f"{name}: content hash")
            body = d["body"]
            if sorted(body) != ["cddl", "operations", "type"] or body["type"] != "effects/signature":
                raise Invalid("not the typed form effects/signature")
            cddl, operations = sections[v["name"]]
            if body["cddl"] != cddl:
                failures.append(f"{name}: cddl differs from the spec")
            got = {op: (o["args"], o["response"], o["safety"]) for op, o in body["operations"].items()}
            if got != operations or any(sorted(o) != ["args", "response", "safety"]
                                        for o in body["operations"].values()):
                failures.append(f"{name}: operations differ from the spec")
            defined = set(re.findall(r"^([A-Za-z][A-Za-z0-9-]*) =", cddl, re.MULTILINE))
            for args, response, _ in operations.values():
                if not {args, response} <= defined:
                    failures.append(f"{name}: an operation names a rule its cddl doesn't define")
        except (Invalid, KeyError) as e:
            failures.append(f"{name}: {e}")
    if sorted(v["name"] for v in vectors) != sorted(sections):
        failures.append("signatures.json: the signatures differ from the spec's sections")
    generate = json.loads((directory / "signatures.json").read_text())["generate"]
    for v in generate:
        name = f"signatures.json: generate: {v['name']}"
        try:
            schema = json_text(v["schema"])
            try:
                valid = schema_valid(schema, json_text(v["value"]))
            except Invalid:
                valid = False
            if valid != v["valid"]:
                failures.append(f"{name}: valid is {valid}")
        except (Invalid, Unsupported) as e:
            failures.append(f"{name}: {type(e).__name__} {e}")
    return len(vectors) + len(generate), failures


def main():
    directory = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).parent)
    total, failures = run(directory)
    for run_extension in (
        run_budget,
        run_bend2,
        run_check_receipts,
        run_tools,
        run_dafny,
        run_effects,
        run_exchange,
        run_exchange_log,
        run_execution,
        run_http,
        run_inclusion,
        run_jobs,
        run_lean4,
        run_lean4_identity,
        run_reuse,
        run_rocq,
        run_signatures,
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
