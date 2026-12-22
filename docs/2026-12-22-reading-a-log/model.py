"""The proposed exchange/v1:read, on the first log of vectors/exchange-v1-log.json.

A host answers read(from) with the entries at positions from, from+1, ..., as many as fit in a
byte budget but at least one while from < size. A reader asks from 0 and keeps asking from where
the last answer ended until it gets none, checking each entry's prev as it goes (Section 9.2).

    pip install cbor2 && python3 docs/2026-12-22-reading-a-log/model.py
"""

import base64, hashlib, json, sys
from pathlib import Path

import cbor2

ROOT = Path(__file__).resolve().parents[2]


def name(encoding: bytes) -> str:
    """An entry's hash as text: the CID of its dag-cbor encoding (core.md, Section 3.2)."""
    cid = bytes([0x01, 0x71, 0x12, 0x20]) + hashlib.sha256(encoding).digest()
    return "b" + base64.b32encode(cid).decode().lower().rstrip("=")


def host_read(log: list[bytes], start: int, budget: int) -> list[bytes]:
    page, used = [], 0
    for entry in log[start:]:
        if page and used + len(entry) > budget:
            break
        page.append(entry)
        used += len(entry)
    return page


def reader(log: list[bytes], budget: int) -> tuple[list[bytes], int]:
    got, calls = [], 0
    while True:
        page = host_read(log, len(got), budget)
        calls += 1
        if not page:
            return got, calls
        for entry in page:
            prev = cbor2.loads(entry).get("prev")
            want = None if not got else hashlib.sha256(got[-1]).digest()
            assert (prev is None) == (want is None) and (prev is None or prev[-32:] == want), "chain"
            got.append(entry)


vector = json.loads((ROOT / "vectors/exchange-v1-log.json").read_text())["vectors"][0]
log = cbor2.loads(bytes.fromhex(vector["hex"]))
print(f"{vector['name']}: {len(log)} entries, {len(bytes.fromhex(vector['hex']))} bytes")
for i, e in enumerate(log):
    d = cbor2.loads(e)
    body = cbor2.loads(d["body"])
    kind = "terms" if i == 0 else body["payload"]["type"] if "payload" in body else "?"
    print(f"  {i}  time {d['time']:>2}  {len(e):>5} bytes  {kind}")
assert name(log[0]) == vector["log"], "the log's name is its first entry's hash"
print(f"name = hash of entry 0 = {name(log[0])}")
for budget in (sys.maxsize, 1000, 1):
    got, calls = reader(log, budget)
    assert got == log
    print(f"budget {budget if budget < sys.maxsize else 'none':>5}: {calls} reads, all {len(got)} entries, chain ok")
