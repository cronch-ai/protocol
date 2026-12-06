//! The `revocation/v1` extension: signed revocations of content hashes, kept in append-only logs
//! whose Merkle trees are those of <https://www.rfc-editor.org/rfc/rfc9162#section-2.1>, with
//! checkpoints in the C2SP format of <https://c2sp.org/tlog-checkpoint>. Signing and verification
//! need the `ed25519` feature.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::header::Header;
use crate::message::{
    self, Call, Envelope, Extension, Failure, Mismatch, Outcome, Payload, Reason, Response,
};
use crate::object::decode_value;
use crate::signed::{PublicKey, SIGNATURE_LEN};
use crate::wire::{self, Fields};
use alloc::collections::BTreeSet;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "revocation/v1";
pub const REJECTED: &str = "revocation/v1:rejected";
pub const CONTRADICTION: &str = "revocation/v1:contradiction";
pub const LATEST: &str = "revocation/v1:latest";
pub const CHECKPOINT: &str = "revocation/v1:checkpoint";
pub const ENTRIES: &str = "revocation/v1:entries";
pub const INCLUSION: &str = "revocation/v1:inclusion";
pub const CONSISTENCY: &str = "revocation/v1:consistency";
pub const UNKNOWN_LOG: &str = "revocation/v1:unknown_log";
pub const OUT_OF_RANGE: &str = "revocation/v1:out_of_range";

/// The domain-separation prefix of a revocation's signed bytes.
pub const PREFIX: &[u8; 21] = b"cronch/revocation/v1\0";

pub const REASON_MAX: usize = 1024;

/// A claim that a revocation can be checked: its kind, and the objects that demonstrate it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Grounds {
    pub name: String,
    pub evidence: Vec<Hash>,
}

/// A revocation, valid or not: `Revocation::decode` checks its shape, and `verify` its signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Revocation {
    pub revoked: Hash,
    pub reason: String,
    pub grounds: Option<Grounds>,
    pub issuer: PublicKey,
    pub signature: [u8; SIGNATURE_LEN],
}

impl Revocation {
    fn unsigned_entries(&self) -> Vec<(&'static str, Value)> {
        let mut entries = vec![
            ("type", wire::text("revocation")),
            ("revoked", wire::hash(&self.revoked)),
            ("reason", wire::text(&self.reason)),
            ("issuer", wire::bytes(&self.issuer.0)),
        ];
        if let Some(g) = &self.grounds {
            entries.push((
                "grounds",
                wire::map(vec![
                    ("name", wire::text(&g.name)),
                    (
                        "evidence",
                        Value::Array(g.evidence.iter().map(wire::hash).collect()),
                    ),
                ]),
            ));
        }
        entries
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut entries = self.unsigned_entries();
        entries.push(("signature", wire::bytes(&self.signature)));
        cbor::encode(&wire::map(entries))
    }

    /// The bytes its signature covers: the prefix, then the encoding of the revocation without
    /// `signature`.
    pub fn signed_bytes(&self) -> Vec<u8> {
        let mut out = PREFIX.to_vec();
        out.extend_from_slice(&cbor::encode(&wire::map(self.unsigned_entries())));
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Revocation, Error> {
        let mut f = Fields::of(decode_value(bytes)?, "revocation")?;
        let revoked = wire::to_hash(&f.required("revoked")?)?;
        let reason = wire::to_text(f.required("reason")?)?;
        if reason.is_empty() || reason.len() > REASON_MAX {
            return Err(Error::Invalid("a reason not 1 to 1024 bytes long"));
        }
        let grounds = f.optional("grounds").map(grounds_of).transpose()?;
        let issuer = wire::to_bytes(f.required("issuer")?)?
            .try_into()
            .map(PublicKey)
            .map_err(|_| Error::Invalid("an issuer not 32 bytes long"))?;
        let signature = wire::to_bytes(f.required("signature")?)?
            .try_into()
            .map_err(|_| Error::Invalid("a signature not 64 bytes long"))?;
        f.finish()?;
        Ok(Revocation {
            revoked,
            reason,
            grounds,
            issuer,
            signature,
        })
    }
}

fn grounds_of(value: Value) -> Result<Grounds, Error> {
    let mut f = match value {
        Value::Map(entries) => Fields::untyped(entries),
        _ => return Err(Error::Invalid("grounds that aren't a map")),
    };
    let name = wire::to_text(f.required("name")?)?;
    if !wire::is_extension_name(name.as_bytes()) {
        return Err(Error::Invalid("grounds whose name isn't an extension name"));
    }
    let evidence = wire::to_array(f.required("evidence")?)?
        .iter()
        .map(wire::to_hash)
        .collect::<Result<Vec<_>, _>>()?;
    if evidence.is_empty() {
        return Err(Error::Invalid("grounds with no evidence"));
    }
    f.finish()?;
    Ok(Grounds { name, evidence })
}

#[cfg(feature = "ed25519")]
pub use crypto::{revoke, sign_checkpoint, valid};

#[cfg(feature = "ed25519")]
mod crypto {
    use super::{key_id, Grounds, Revocation};
    use crate::hash::Hash;
    use crate::signed::{public_key, sign_bytes, verify_bytes};
    use alloc::string::String;

    /// A revocation of `revoked`, signed with `secret_key`.
    pub fn revoke(
        secret_key: &[u8; 32],
        revoked: Hash,
        reason: String,
        grounds: Option<Grounds>,
    ) -> Revocation {
        let mut r = Revocation {
            revoked,
            reason,
            grounds,
            issuer: public_key(secret_key),
            signature: [0; 64],
        };
        r.signature = sign_bytes(secret_key, &r.signed_bytes());
        r
    }

    /// Whether the bytes of a log entry are a valid revocation: one that decodes, in its one
    /// encoding, and whose signature verifies under its issuer.
    pub fn valid(entry: &[u8]) -> Option<Revocation> {
        let r = Revocation::decode(entry).ok()?;
        verify_bytes(&r.issuer, &r.signed_bytes(), &r.signature).then_some(r)
    }

    /// The checkpoint `text`, as a signed note with one Ed25519 signature by `secret_key` under
    /// the key name `origin`.
    pub fn sign_checkpoint(text: &str, origin: &str, secret_key: &[u8; 32]) -> String {
        let key = public_key(secret_key);
        let mut signed = key_id(origin, &key).to_vec();
        signed.extend_from_slice(&sign_bytes(secret_key, text.as_bytes()));
        let mut note = String::from(text);
        note.push('\n');
        note.push_str("\u{2014} ");
        note.push_str(origin);
        note.push(' ');
        note.push_str(&super::base64(&signed));
        note.push('\n');
        note
    }

    pub(super) fn verify_signature(key: &crate::PublicKey, text: &str, signature: &[u8]) -> bool {
        signature
            .try_into()
            .is_ok_and(|s: &[u8; 64]| verify_bytes(key, text.as_bytes(), s))
    }
}

// Merkle trees, as https://www.rfc-editor.org/rfc/rfc9162#section-2.1 defines them.

pub type Digest = [u8; 32];

pub fn leaf_hash(entry: &[u8]) -> Digest {
    let mut input = vec![0x00];
    input.extend_from_slice(entry);
    *Hash::of(&input).digest()
}

fn node_hash(left: &Digest, right: &Digest) -> Digest {
    let mut input = vec![0x01];
    input.extend_from_slice(left);
    input.extend_from_slice(right);
    *Hash::of(&input).digest()
}

fn split(n: usize) -> usize {
    let mut k = 1;
    while k * 2 < n {
        k *= 2;
    }
    k
}

/// The root hash of a log whose entries are `entries`.
pub fn root(entries: &[Vec<u8>]) -> Digest {
    match entries {
        [] => *Hash::of(&[]).digest(),
        [entry] => leaf_hash(entry),
        _ => {
            let k = split(entries.len());
            node_hash(&root(&entries[..k]), &root(&entries[k..]))
        }
    }
}

/// The inclusion proof of the entry at `index` in `entries`, or `None` if there is none.
pub fn inclusion_proof(entries: &[Vec<u8>], index: usize) -> Option<Vec<Digest>> {
    (index < entries.len()).then(|| path(index, entries))
}

fn path(m: usize, entries: &[Vec<u8>]) -> Vec<Digest> {
    if entries.len() <= 1 {
        return vec![];
    }
    let k = split(entries.len());
    let (mut proof, sibling) = if m < k {
        (path(m, &entries[..k]), root(&entries[k..]))
    } else {
        (path(m - k, &entries[k..]), root(&entries[..k]))
    };
    proof.push(sibling);
    proof
}

/// Whether `proof` shows that `entry` is at `index` in the log of `size` whose root hash is `root`.
pub fn verify_inclusion(
    entry: &[u8],
    index: u64,
    size: u64,
    proof: &[Digest],
    root: &Digest,
) -> bool {
    if index >= size {
        return false;
    }
    let (mut fnode, mut snode) = (index, size - 1);
    let mut r = leaf_hash(entry);
    for p in proof {
        if snode == 0 {
            return false;
        }
        if fnode & 1 == 1 || fnode == snode {
            r = node_hash(p, &r);
            while fnode & 1 == 0 && fnode != 0 {
                fnode >>= 1;
                snode >>= 1;
            }
        } else {
            r = node_hash(&r, p);
        }
        fnode >>= 1;
        snode >>= 1;
    }
    snode == 0 && &r == root
}

/// The consistency proof between the log of the first `first` of `entries` and all of them, or
/// `None` if `first` is more than there are.
pub fn consistency_proof(entries: &[Vec<u8>], first: usize) -> Option<Vec<Digest>> {
    match first {
        0 => Some(vec![]),
        _ if first <= entries.len() => Some(subproof(first, entries, true)),
        _ => None,
    }
}

fn subproof(m: usize, entries: &[Vec<u8>], whole: bool) -> Vec<Digest> {
    let n = entries.len();
    if m == n {
        return if whole { vec![] } else { vec![root(entries)] };
    }
    let k = split(n);
    let (mut proof, sibling) = if m <= k {
        (subproof(m, &entries[..k], whole), root(&entries[k..]))
    } else {
        (subproof(m - k, &entries[k..], false), root(&entries[..k]))
    };
    proof.push(sibling);
    proof
}

/// Whether `proof` shows that the log of `first` entries, whose root hash is `first_root`, is a
/// prefix of the log of `second`, whose root hash is `second_root`.
pub fn verify_consistency(
    first: u64,
    second: u64,
    proof: &[Digest],
    first_root: &Digest,
    second_root: &Digest,
) -> bool {
    if first > second {
        return false;
    }
    if first == second {
        return proof.is_empty() && first_root == second_root;
    }
    if first == 0 {
        return proof.is_empty() && first_root == Hash::of(&[]).digest();
    }
    let mut path: Vec<Digest> = proof.to_vec();
    if first.is_power_of_two() {
        path.insert(0, *first_root);
    }
    let Some((head, rest)) = path.split_first() else {
        return false;
    };
    let (mut fnode, mut snode) = (first - 1, second - 1);
    while fnode & 1 == 1 {
        fnode >>= 1;
        snode >>= 1;
    }
    let (mut fr, mut sr) = (*head, *head);
    for c in rest {
        if snode == 0 {
            return false;
        }
        if fnode & 1 == 1 || fnode == snode {
            fr = node_hash(c, &fr);
            sr = node_hash(c, &sr);
            while fnode & 1 == 0 && fnode != 0 {
                fnode >>= 1;
                snode >>= 1;
            }
        } else {
            sr = node_hash(&sr, c);
        }
        fnode >>= 1;
        snode >>= 1;
    }
    &fr == first_root && &sr == second_root && snode == 0
}

// Checkpoints: https://c2sp.org/tlog-checkpoint, signed as https://c2sp.org/signed-note defines.

/// A log's checkpoint: its origin, size and root hash.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Checkpoint {
    pub origin: String,
    pub size: u64,
    pub root: Digest,
}

impl Checkpoint {
    /// The checkpoint's text, with no extension lines.
    pub fn text(&self) -> String {
        let mut text = self.origin.clone();
        text.push('\n');
        text.push_str(&self.size.to_string());
        text.push('\n');
        text.push_str(&base64(&self.root));
        text.push('\n');
        text
    }

    /// The checkpoint whose text is `text`, if it has exactly the three lines, a non-empty
    /// origin, a size in canonical decimal and a 32-byte root.
    pub fn parse(text: &str) -> Option<Checkpoint> {
        let mut lines = text.strip_suffix('\n')?.split('\n');
        let origin = lines.next().filter(|o| !o.is_empty())?;
        let size = lines.next()?;
        let root = unbase64(lines.next()?)?.try_into().ok()?;
        let canonical =
            size == "0" || (!size.starts_with('0') && size.bytes().all(|b| b.is_ascii_digit()));
        if lines.next().is_some() || !canonical {
            return None;
        }
        Some(Checkpoint {
            origin: origin.to_string(),
            size: size.parse().ok()?,
            root,
        })
    }
}

/// The key ID of an Ed25519 key named `name` in a signed note: the first four bytes of
/// SHA-256(name, a newline, 0x01, the key).
pub fn key_id(name: &str, key: &PublicKey) -> [u8; 4] {
    let mut input = name.as_bytes().to_vec();
    input.extend_from_slice(&[0x0a, 0x01]);
    input.extend_from_slice(&key.0);
    let digest = Hash::of(&input);
    [
        digest.digest()[0],
        digest.digest()[1],
        digest.digest()[2],
        digest.digest()[3],
    ]
}

/// A signature line of a signed note: its key name, key ID and signature.
#[cfg_attr(not(feature = "ed25519"), allow(dead_code))]
struct NoteSignature<'a> {
    name: &'a str,
    id: [u8; 4],
    signature: Vec<u8>,
}

/// The text of `note` and its signature lines, if it is a well-formed signed note
/// (<https://c2sp.org/signed-note>) with at least one signature.
fn note_parts(note: &str) -> Option<(&str, Vec<NoteSignature<'_>>)> {
    let (text, _) = note.split_once("\n\n")?;
    let text = &note[..text.len() + 1];
    let lines = note[text.len() + 1..].strip_suffix('\n')?;
    let signatures = lines
        .split('\n')
        .map(|line| {
            let (name, signed) = line.strip_prefix("\u{2014} ")?.split_once(' ')?;
            if name.is_empty() || name.contains(' ') || name.contains('+') {
                return None;
            }
            let signed = unbase64(signed)?;
            if signed.len() < 5 {
                return None;
            }
            Some(NoteSignature {
                name,
                id: signed[..4].try_into().ok()?,
                signature: signed[4..].to_vec(),
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some((text, signatures))
}

impl Checkpoint {
    /// The checkpoint that `note` carries, if it is a well-formed signed note whose text is a
    /// well-formed checkpoint. No signature is checked: `verify_checkpoint` does that.
    pub fn of_note(note: &str) -> Option<Checkpoint> {
        Checkpoint::parse(note_parts(note)?.0)
    }
}

/// The checkpoint of the log with `origin` and key `key` that `note` carries, if it is a
/// well-formed signed note with a well-formed checkpoint as its text and a valid signature by
/// that key. Other signatures are ignored.
#[cfg(feature = "ed25519")]
pub fn verify_checkpoint(note: &str, origin: &str, key: &PublicKey) -> Option<Checkpoint> {
    let (text, signatures) = note_parts(note)?;
    let checkpoint = Checkpoint::parse(text).filter(|c| c.origin == origin)?;
    let id = key_id(origin, key);
    signatures
        .iter()
        .any(|s| {
            s.name == origin && s.id == id && crypto::verify_signature(key, text, &s.signature)
        })
        .then_some(checkpoint)
}

const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// Standard base64 with padding: <https://www.rfc-editor.org/rfc/rfc4648#section-4>.
pub fn base64(bytes: &[u8]) -> String {
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let b = [
            chunk[0],
            *chunk.get(1).unwrap_or(&0),
            *chunk.get(2).unwrap_or(&0),
        ];
        let n = (u32::from(b[0]) << 16) | (u32::from(b[1]) << 8) | u32::from(b[2]);
        for i in 0..4 {
            if i <= chunk.len() {
                out.push(ALPHABET[(n >> (18 - 6 * i) & 63) as usize] as char);
            } else {
                out.push('=');
            }
        }
    }
    out
}

/// The bytes of standard base64 with padding, in its one encoding, or `None`.
pub fn unbase64(text: &str) -> Option<Vec<u8>> {
    let text = text.as_bytes();
    if !text.len().is_multiple_of(4) {
        return None;
    }
    let mut out = Vec::new();
    for chunk in text.chunks(4) {
        let pad = chunk.iter().rev().take_while(|&&c| c == b'=').count();
        if pad > 2 {
            return None;
        }
        let mut n = 0u32;
        for &c in &chunk[..4 - pad] {
            n = (n << 6) | ALPHABET.iter().position(|&a| a == c)? as u32;
        }
        n <<= 6 * pad as u32;
        let decoded = [(n >> 16) as u8, (n >> 8) as u8, n as u8];
        out.extend_from_slice(&decoded[..3 - pad]);
    }
    // Re-encoding rejects padding before the last chunk and nonzero bits after the data.
    (base64(&out).as_bytes() == text).then_some(out)
}

// Taint.

fn references(header: &Header) -> Vec<Hash> {
    match header {
        Header::Goal { context, .. } | Header::Definition { context, .. } => {
            context.iter().copied().collect()
        }
        Header::Construction {
            goal, holes, deps, ..
        } => core::iter::once(*goal)
            .chain(holes.iter().copied())
            .chain(deps.iter().copied())
            .collect(),
    }
}

/// Whether the object with content hash `object` is tainted by `revoked`: whether any object in
/// its reference closure is revoked. `header` gives the header of each object the caller holds;
/// one it doesn't hold is checked by its content hash alone.
pub fn tainted(
    object: &Hash,
    header: impl Fn(&Hash) -> Option<Header>,
    revoked: &BTreeSet<Hash>,
) -> bool {
    let mut seen = BTreeSet::new();
    let mut pending = vec![*object];
    while let Some(h) = pending.pop() {
        if revoked.contains(&h) {
            return true;
        }
        if seen.insert(h) {
            pending.extend(header(&h).iter().flat_map(references));
        }
    }
    false
}

// Calls and results.

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogCall {
    Latest {
        log: String,
    },
    Entries {
        log: String,
        start: u64,
        end: u64,
    },
    Inclusion {
        log: String,
        index: u64,
        size: u64,
    },
    Consistency {
        log: String,
        first: u64,
        second: u64,
    },
}

fn uint(value: Value) -> Result<u64, Error> {
    match value {
        Value::Uint(n) => Ok(n),
        _ => Err(Error::Invalid("not a uint")),
    }
}

impl LogCall {
    pub fn log(&self) -> &str {
        match self {
            LogCall::Latest { log }
            | LogCall::Entries { log, .. }
            | LogCall::Inclusion { log, .. }
            | LogCall::Consistency { log, .. } => log,
        }
    }

    pub fn to_call(&self) -> Call {
        let log = ("log", wire::text(self.log()));
        Call::Extension(match self {
            LogCall::Latest { .. } => Extension::known(LATEST, vec![log]),
            LogCall::Entries { start, end, .. } => Extension::known(
                ENTRIES,
                vec![
                    log,
                    ("start", Value::Uint(*start)),
                    ("end", Value::Uint(*end)),
                ],
            ),
            LogCall::Inclusion { index, size, .. } => Extension::known(
                INCLUSION,
                vec![
                    log,
                    ("index", Value::Uint(*index)),
                    ("size", Value::Uint(*size)),
                ],
            ),
            LogCall::Consistency { first, second, .. } => Extension::known(
                CONSISTENCY,
                vec![
                    log,
                    ("first", Value::Uint(*first)),
                    ("second", Value::Uint(*second)),
                ],
            ),
        })
    }

    pub fn of(call: &Call) -> Result<Option<LogCall>, Error> {
        let Call::Extension(e) = call else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        let mut f = e.reader();
        let log = wire::to_text(f.required("log")?)?;
        let call = match e.kind() {
            LATEST => LogCall::Latest { log },
            ENTRIES => {
                let start = uint(f.required("start")?)?;
                let end = uint(f.required("end")?)?;
                if end <= start {
                    return Err(Error::Invalid("entries whose end isn't after their start"));
                }
                LogCall::Entries { log, start, end }
            }
            INCLUSION => {
                let index = uint(f.required("index")?)?;
                let size = uint(f.required("size")?)?;
                if index >= size {
                    return Err(Error::Invalid(
                        "an inclusion whose index isn't less than its size",
                    ));
                }
                LogCall::Inclusion { log, index, size }
            }
            CONSISTENCY => {
                let first = uint(f.required("first")?)?;
                let second = uint(f.required("second")?)?;
                if first > second {
                    return Err(Error::Invalid(
                        "a consistency whose first is more than its second",
                    ));
                }
                LogCall::Consistency { log, first, second }
            }
            _ => return Err(Error::Invalid("not a revocation/v1 call")),
        };
        f.finish()?;
        Ok(Some(call))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogResult {
    Checkpoint(String),
    Entries(Vec<Vec<u8>>),
    Inclusion { entry: Vec<u8>, proof: Vec<Digest> },
    Consistency(Vec<Digest>),
}

fn proof_value(proof: &[Digest]) -> Value {
    Value::Array(proof.iter().map(|d| wire::bytes(d)).collect())
}

fn proof_of(value: Value) -> Result<Vec<Digest>, Error> {
    wire::to_array(value)?
        .into_iter()
        .map(|d| {
            wire::to_bytes(d)?
                .try_into()
                .map_err(|_| Error::Invalid("a digest not 32 bytes long"))
        })
        .collect()
}

impl LogResult {
    pub fn to_outcome(&self) -> Outcome {
        Outcome::Extension(match self {
            LogResult::Checkpoint(note) => {
                Extension::known(CHECKPOINT, vec![("checkpoint", wire::text(note))])
            }
            LogResult::Entries(entries) => Extension::known(
                ENTRIES,
                vec![(
                    "entries",
                    Value::Array(entries.iter().map(|e| wire::bytes(e)).collect()),
                )],
            ),
            LogResult::Inclusion { entry, proof } => Extension::known(
                INCLUSION,
                vec![("entry", wire::bytes(entry)), ("proof", proof_value(proof))],
            ),
            LogResult::Consistency(proof) => {
                Extension::known(CONSISTENCY, vec![("proof", proof_value(proof))])
            }
        })
    }

    pub fn of(outcome: &Outcome) -> Result<Option<LogResult>, Error> {
        let Outcome::Extension(e) = outcome else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        let mut f = e.reader();
        let result = match e.kind() {
            CHECKPOINT => LogResult::Checkpoint(wire::to_text(f.required("checkpoint")?)?),
            ENTRIES => LogResult::Entries(
                wire::to_array(f.required("entries")?)?
                    .into_iter()
                    .map(wire::to_bytes)
                    .collect::<Result<_, _>>()?,
            ),
            INCLUSION => LogResult::Inclusion {
                entry: wire::to_bytes(f.required("entry")?)?,
                proof: proof_of(f.required("proof")?)?,
            },
            CONSISTENCY => LogResult::Consistency(proof_of(f.required("proof")?)?),
            _ => return Err(Error::Invalid("not a revocation/v1 result")),
        };
        f.finish()?;
        Ok(Some(result))
    }

    /// Whether this is the kind of result that answers `call`.
    pub fn answers(&self, call: &LogCall) -> bool {
        matches!(
            (self, call),
            (LogResult::Checkpoint(_), LogCall::Latest { .. })
                | (LogResult::Entries(_), LogCall::Entries { .. })
                | (LogResult::Inclusion { .. }, LogCall::Inclusion { .. })
                | (LogResult::Consistency(_), LogCall::Consistency { .. })
        )
    }
}

pub fn unknown_log() -> Failure {
    Failure {
        reason: Reason::Extension(UNKNOWN_LOG.to_string()),
        detail: None,
    }
}

pub fn out_of_range() -> Failure {
    Failure {
        reason: Reason::Extension(OUT_OF_RANGE.to_string()),
        detail: None,
    }
}

// Extension data.

/// A revocation that taints a result, with its inclusion proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evidence {
    pub log: String,
    pub index: u64,
    pub size: u64,
    pub entry: Vec<u8>,
    pub proof: Vec<Digest>,
}

/// The extension data of a response: the checkpoints of the logs its responder honored, and the
/// revocations that taint its result.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RevocationData {
    pub checkpoints: Vec<String>,
    pub evidence: Vec<Evidence>,
}

impl RevocationData {
    /// The data's encoding, with its checkpoints and evidence in the order the spec requires.
    pub fn encode(&self) -> Vec<u8> {
        let mut evidence = self.evidence.clone();
        evidence.sort_by(|a, b| (&a.log, a.index).cmp(&(&b.log, b.index)));
        let mut entries = vec![];
        if !self.checkpoints.is_empty() {
            let mut sorted = self.checkpoints.clone();
            sorted.sort_by_key(|c| cbor::encode(&wire::text(c)));
            entries.push((
                "checkpoints",
                Value::Array(sorted.iter().map(|c| wire::text(c)).collect()),
            ));
        }
        if !evidence.is_empty() {
            entries.push((
                "evidence",
                Value::Array(
                    evidence
                        .iter()
                        .map(|e| {
                            wire::map(vec![
                                ("log", wire::text(&e.log)),
                                ("index", Value::Uint(e.index)),
                                ("size", Value::Uint(e.size)),
                                ("entry", wire::bytes(&e.entry)),
                                ("proof", proof_value(&e.proof)),
                            ])
                        })
                        .collect(),
                ),
            ));
        }
        cbor::encode(&wire::map(entries))
    }

    pub fn decode(bytes: &[u8]) -> Result<RevocationData, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("revocation/v1 data isn't a map")),
        };
        let checkpoints = match f.optional("checkpoints") {
            None => vec![],
            Some(v) => {
                let items = wire::to_array(v)?;
                if items.is_empty() {
                    return Err(Error::Invalid("an empty list of checkpoints"));
                }
                let encodings: Vec<Vec<u8>> = items.iter().map(cbor::encode).collect();
                if encodings.windows(2).any(|w| w[0] >= w[1]) {
                    return Err(Error::Invalid(
                        "checkpoints not in strictly ascending order",
                    ));
                }
                items
                    .into_iter()
                    .map(wire::to_text)
                    .collect::<Result<_, _>>()?
            }
        };
        let evidence = match f.optional("evidence") {
            None => vec![],
            Some(v) => {
                let items = wire::to_array(v)?;
                if items.is_empty() {
                    return Err(Error::Invalid("an empty list of evidence"));
                }
                let evidence: Vec<Evidence> = items
                    .into_iter()
                    .map(evidence_of)
                    .collect::<Result<_, _>>()?;
                if evidence
                    .windows(2)
                    .any(|w| (&w[0].log, w[0].index) >= (&w[1].log, w[1].index))
                {
                    return Err(Error::Invalid(
                        "evidence not strictly ordered by log, then index",
                    ));
                }
                evidence
            }
        };
        f.finish()?;
        Ok(RevocationData {
            checkpoints,
            evidence,
        })
    }
}

fn evidence_of(value: Value) -> Result<Evidence, Error> {
    let mut f = match value {
        Value::Map(entries) => Fields::untyped(entries),
        _ => return Err(Error::Invalid("evidence that isn't a map")),
    };
    let e = Evidence {
        log: wire::to_text(f.required("log")?)?,
        index: uint(f.required("index")?)?,
        size: uint(f.required("size")?)?,
        entry: wire::to_bytes(f.required("entry")?)?,
        proof: proof_of(f.required("proof")?)?,
    };
    f.finish()?;
    Ok(e)
}

impl RevocationData {
    /// The data's checkpoints, by origin, if each is a well-formed checkpoint, no two are of the
    /// same log, and the inclusion proof of each piece of evidence verifies against the
    /// checkpoint of its log, whose size it names.
    pub fn verify(&self) -> Result<alloc::collections::BTreeMap<String, Checkpoint>, Error> {
        let mut by_origin = alloc::collections::BTreeMap::new();
        for note in &self.checkpoints {
            let c = Checkpoint::of_note(note).ok_or(Error::Invalid(
                "a checkpoint that isn't a well-formed signed note",
            ))?;
            if by_origin.insert(c.origin.clone(), c).is_some() {
                return Err(Error::Invalid("two checkpoints of the same log"));
            }
        }
        for e in &self.evidence {
            let c = by_origin
                .get(&e.log)
                .filter(|c| c.size == e.size)
                .ok_or(Error::Invalid("evidence without the checkpoint it names"))?;
            if !verify_inclusion(&e.entry, e.index, e.size, &e.proof, &c.root) {
                return Err(Error::Invalid(
                    "evidence whose inclusion proof doesn't verify",
                ));
            }
        }
        Ok(by_origin)
    }
}

/// Checks a message against the extension: its data, if any, is well formed, is not required,
/// and its evidence verifies; a call or result of the extension is well formed; and its failure
/// reasons carry no detail.
pub fn check(envelope: &Envelope) -> Result<(), Error> {
    if let Some(data) = envelope.data(NAMESPACE) {
        if envelope
            .required
            .iter()
            .any(|r| r == NAMESPACE || r.starts_with("revocation/v1:"))
        {
            return Err(Error::Invalid("revocation/v1 listed in required"));
        }
        RevocationData::decode(data)?.verify()?;
    }
    match &envelope.payload {
        Payload::Call(call) => LogCall::of(call).map(|_| ()),
        Payload::Response(r) => {
            if let Outcome::Failure(f) = &r.result {
                let reason = f.reason.as_str();
                if (reason == UNKNOWN_LOG || reason == OUT_OF_RANGE) && f.detail.is_some() {
                    return Err(Error::Invalid("a revocation/v1 failure with a detail"));
                }
            }
            LogResult::of(&r.result).map(|_| ())
        }
        Payload::Object(_) => Ok(()),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    Mismatch(Mismatch),
    Invalid(Error),
}

/// Accepts `response` to `request` under the core and this extension: a result of the extension
/// must be of the kind that answers the call, and a call of the extension must be answered by
/// its result or a failure.
pub fn accept<'a>(request: &Envelope, response: &'a Response) -> Result<&'a Outcome, Discard> {
    let outcome = message::accept(request, response).map_err(Discard::Mismatch)?;
    let Payload::Call(call) = &request.payload else {
        return Err(Discard::Mismatch(Mismatch::NotACall));
    };
    let call = LogCall::of(call).map_err(Discard::Invalid)?;
    let result = LogResult::of(outcome).map_err(Discard::Invalid)?;
    let allowed = match (&result, &call) {
        (None, None) => true,
        (None, Some(_)) => matches!(outcome, Outcome::Failure(_)),
        (Some(r), Some(c)) => r.answers(c),
        (Some(_), None) => false,
    };
    if !allowed {
        return Err(Discard::Mismatch(Mismatch::WrongKind));
    }
    Ok(outcome)
}
