"""Usage: view.py <signer> <out dir>. Builds one hybrid-signed Cronch object, its COSE view, and check the view maps back to it."""
import base64, hashlib, subprocess, sys

import cbor2
SIGNER, OUT = sys.argv[1], sys.argv[2]
def run(*a): return subprocess.check_output([SIGNER, *a], text=True).strip()
def enc(v): return cbor2.dumps(v, canonical=True)          # DAG-CBOR: length-first key order
def cid(b):  return bytes([1, 0x71, 0x12, 0x20]) + hashlib.sha256(b).digest()
def link(b): return cbor2.CBORTag(42, b"\x00" + cid(b))
def b32(c):  return "b" + base64.b32encode(c).decode().lower().rstrip("=")

ED, ML = -19, -49                                           # RFC 9864, RFC 9964
key = {"Ed25519": bytes.fromhex(run("ed", "pub")), "ML-DSA-65": bytes.fromhex(run("ml", "pub"))}

# The object without its signature: a check run, as in docs/2026-12-14-protocol-for-the-spec.md.
unsigned = {"type": "check-run", "construction": link(enc("X")), "goal": link(enc("G")),
            "checker": link(enc("K")), "verdict": "passed", "by": key}
payload = enc(unsigned)
body_protected = enc({"cronch": "check-run"})               # what kind of signed thing this is
def tbs(alg):                                               # COSE's ToBeSigned for one signer
    return enc(["Signature", body_protected, enc({1: alg}), b"", payload])
sig = {"Ed25519": bytes.fromhex(run("ed", "sign", tbs(ED).hex())),
       "ML-DSA-65": bytes.fromhex(run("ml", "sign", tbs(ML).hex()))}

obj = dict(unsigned, signature=sig)                          # the canonical object
obj_bytes = enc(obj)
view = cbor2.CBORTag(98, [body_protected, {}, payload,
        [[enc({1: ED}), {}, sig["Ed25519"]], [enc({1: ML}), {}, sig["ML-DSA-65"]]]])
view_bytes = cbor2.dumps(view)

# Back from the view: payload + signatures by algorithm = the same object, the same CID.
v = cbor2.loads(view_bytes).value
names = {ED: "Ed25519", ML: "ML-DSA-65"}
back = dict(cbor2.loads(v[2]), signature={names[cbor2.loads(p)[1]]: s for p, _, s in v[3]})
assert enc(back) == obj_bytes
print("object CID      ", b32(cid(obj_bytes)), len(obj_bytes), "bytes")
print("view -> object  ", b32(cid(enc(back))), "(same)")
print("view            ", len(view_bytes), "bytes")
open(OUT + "/view.cbor", "wb").write(view_bytes)

# The signature signed/v1 makes today: over "cronch/signed/v1\0" + the unsigned bytes.
today = (b"cronch/signed/v1\0" + payload).hex()
old_view = cbor2.CBORTag(98, [body_protected, {}, payload,
        [[enc({1: ED}), {}, bytes.fromhex(run("ed", "sign", today))],
         [enc({1: ML}), {}, bytes.fromhex(run("ml", "sign", today))]]])
open(OUT + "/today.cbor", "wb").write(cbor2.dumps(old_view))


# Two ways an outsider could alter the view: change the payload, or drop a signature.
o = cbor2.loads(payload); o["verdict"] = "failed"
t = cbor2.CBORTag(98, [body_protected, {}, cbor2.dumps(o, canonical=True), view.value[3]])
open(OUT + "/tampered.cbor","wb").write(cbor2.dumps(t))
s = cbor2.CBORTag(98, list(view.value[:3]) + [view.value[3][:1]])
open(OUT + "/stripped.cbor","wb").write(cbor2.dumps(s))
