//! `exchange/v1`'s bounty logs: what a log's host appends and answers, what a reader reads, and
//! the payout that a holder computes from them (`spec/exchange-v1.md`, Sections 9 to 11).

use super::{rejection, set, to_js, type_error, Result};
use crate::extensions::valid_envelope;
use cronch_protocol::exchange::{self, Commit, Discard, Entries, Entry, Head, Item, LogError};
use cronch_protocol::exchange::{Payout, Read, Reveal, Rule};
use cronch_protocol::{Call, Error, Hash, Key, Object, Outcome, Payload};
use js_sys::{Array, Uint8Array};
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
/** The `exchange/v1` call that an envelope carries, and the log that it is sent to. */
export interface ExchangeCallData {
  kind: "bounty" | "commit" | "reveal" | "head";
  log: Hash;
}

export type LogItemData =
  | { kind: "terms" }
  | {
      kind: "bounty";
      goal: Hash;
      unit: string;
      amount: bigint;
      holder: string;
      checkers: Record<Hash, { any: Hash[] } | { all: Hash[] }>;
      expiry?: bigint;
    }
  | { kind: "commit"; digest: Hash }
  | { kind: "reveal"; digest: Hash; party: string; goal: Hash; construction: CronchObject }
  | { kind: "head"; size: bigint; entry: Hash; witness: string };

/** A read of the log named `log`, from the position `from` (Section 9.4). */
export interface LogReadData {
  log: Hash;
  from: bigint;
}

/** A host's answer to a read: the encodings of the log's entries at positions `from` on. */
export interface LogEntriesData {
  log: Hash;
  from: bigint;
  entries: Uint8Array[];
}

/** A log that a reader accepts: one item, with its entry's time, per entry. */
export interface LogData {
  name: Hash;
  host: string;
  reveal: bigint;
  clock: string;
  items: ({ time: bigint } & LogItemData)[];
}

export type PayoutData =
  | { state: "open" }
  | { state: "expired" }
  | {
      state: "settled";
      closed: bigint;
      payments: { commit: number; party: string; effort: bigint; amount: bigint }[];
    };
"#;

fn bytes_of(values: Vec<JsValue>) -> Result<Vec<Vec<u8>>> {
    values
        .into_iter()
        .map(|v| {
            v.dyn_into::<Uint8Array>()
                .map(|b| b.to_vec())
                .map_err(|_| type_error("an entry is a Uint8Array"))
        })
        .collect()
}

/// A `CronchError` for a log that a reader rejects, whose `log` names why, as the vectors do.
fn log_rejection(e: LogError) -> JsValue {
    let why = match e {
        LogError::Entry => "entry",
        LogError::Terms => "terms",
        LogError::Chain => "chain",
        LogError::Time => "time",
        LogError::Body => "body",
    };
    let error = js_sys::Error::new(&format!("a log that a reader rejects: {why}"));
    error.set_name("CronchError");
    set(&error, "kind", &"invalid".into());
    set(&error, "log", &why.into());
    error.into()
}

fn read(entries: Vec<JsValue>) -> Result<exchange::Log> {
    exchange::read(&bytes_of(entries)?).map_err(log_rejection)
}

fn hash_js(h: &Hash) -> JsValue {
    h.to_string().into()
}

fn clock(text: Option<String>) -> Result<u8> {
    match text.as_deref().map(str::as_bytes) {
        None => Ok(3),
        Some([b'e', d @ b'0'..=b'9']) => Ok(d - b'0'),
        Some(_) => Err(type_error("a clock is e0 to e9")),
    }
}

/// The first entry of a new log, at `time`: its terms, those of the host whose key is `host`,
/// with the reveal deadline `reveal` and the clock `clock` (`e3` if undefined). The log's name is
/// the entry's hash, `hashOf(entry)`.
#[wasm_bindgen(js_name = openLog)]
pub fn open_log(host: &str, reveal: u64, clock_: Option<String>, time: u64) -> Result<Vec<u8>> {
    let host: Key = host
        .parse()
        .map_err(|_| type_error("a key is its encoding as lowercase hexadecimal digits"))?;
    let terms = exchange::Terms::new(host, reveal, clock(clock_)?)
        .ok_or_else(|| type_error("a reveal deadline is at least 1"))?;
    let entry = Entry {
        time,
        body: terms.encode(),
        prev: None,
    };
    exchange::read(&[entry.encode()]).map_err(log_rejection)?;
    Ok(entry.encode())
}

/// The entry that a host appends to the log `entries` for `body`, the encoding of a call's
/// envelope as it received it, at `time`. Throws a `CronchError` if a reader would reject the log
/// with it: the host appends only what a reader accepts (Section 9.1).
#[wasm_bindgen(js_name = appendEntry)]
pub fn append_entry(
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] entries: Vec<JsValue>,
    time: u64,
    body: &[u8],
) -> Result<Vec<u8>> {
    let mut encodings = bytes_of(entries)?;
    let last = encodings
        .last()
        .ok_or_else(|| type_error("a log has its first entry"))?;
    let last = Entry::decode(last).map_err(rejection)?;
    let entry = last.next(time, body.to_vec()).encode();
    encodings.push(entry.clone());
    exchange::read(&encodings).map_err(log_rejection)?;
    Ok(entry)
}

/// The result with which a host answers the call whose entry is `entry`.
#[wasm_bindgen(js_name = entryResult, unchecked_return_type = "Outcome")]
pub fn entry_result(entry: &[u8]) -> Result<JsValue> {
    Ok(to_js(
        &Entry::decode(entry).map_err(rejection)?.to_outcome(),
    ))
}

/// The call of a bounty log that `envelope` carries, if any: an offer of a bounty, a commit, a
/// reveal or a head, and the log it names. Throws a `CronchError` for one that the receiver
/// discards.
#[wasm_bindgen(js_name = exchangeCallOf, unchecked_return_type = "ExchangeCallData | undefined")]
pub fn exchange_call_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let e = valid_envelope(&envelope)?;
    exchange::check(&e).map_err(rejection)?;
    let Payload::Call(call) = &e.payload else {
        return Ok(JsValue::UNDEFINED);
    };
    let found = match call {
        Call::Solve(_) => exchange::Offer::of(&e)
            .map_err(rejection)?
            .and_then(|o| o.posting().map(|p| ("bounty", p.log))),
        _ => {
            if let Some(c) = Commit::of(call).map_err(rejection)? {
                Some(("commit", c.log))
            } else if let Some(r) = Reveal::of(call).map_err(rejection)? {
                Some(("reveal", r.log))
            } else {
                Head::of(call).map_err(rejection)?.map(|h| ("head", h.log))
            }
        }
    };
    let Some((kind, log)) = found else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = js_sys::Object::new();
    set(&data, "kind", &kind.into());
    set(&data, "log", &hash_js(&log));
    Ok(data.into())
}

fn hash_arg(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

/// The call that commits to an answer whose digest is `digest`, on the log named `log`
/// (Section 10).
#[wasm_bindgen(js_name = logCommit, unchecked_return_type = "Call")]
pub fn log_commit(
    #[wasm_bindgen(unchecked_param_type = "Hash")] log: &str,
    #[wasm_bindgen(unchecked_param_type = "Hash")] digest: &str,
) -> Result<JsValue> {
    let commit = Commit {
        log: hash_arg(log)?,
        digest: hash_arg(digest)?,
    };
    Ok(to_js(&commit.to_call()))
}

/// The call that reads the log named `log` from the position `from` (Section 9.4).
#[wasm_bindgen(js_name = logRead, unchecked_return_type = "Call")]
pub fn log_read(
    #[wasm_bindgen(unchecked_param_type = "Hash")] log: &str,
    from: u64,
) -> Result<JsValue> {
    let read = Read {
        log: hash_arg(log)?,
        from,
    };
    Ok(to_js(&read.to_call()))
}

/// The read that `envelope` carries, if any. Throws a `CronchError` for an envelope that the
/// receiver discards.
#[wasm_bindgen(js_name = logReadOf, unchecked_return_type = "LogReadData | undefined")]
pub fn log_read_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let e = valid_envelope(&envelope)?;
    exchange::check(&e).map_err(rejection)?;
    let Payload::Call(call) = &e.payload else {
        return Ok(JsValue::UNDEFINED);
    };
    let Some(read) = Read::of(call).map_err(rejection)? else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = js_sys::Object::new();
    set(&data, "log", &hash_js(&read.log));
    set(&data, "from", &read.from.into());
    Ok(data.into())
}

/// The result that answers a read of the log named `log` from `from` with `entries`, the
/// encodings of the entries at positions `from` on. Its envelope must be signed by the host,
/// with `signed/v1` required (Section 9.4).
#[wasm_bindgen(js_name = logEntries, unchecked_return_type = "Outcome")]
pub fn log_entries(
    #[wasm_bindgen(unchecked_param_type = "Hash")] log: &str,
    from: u64,
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] entries: Vec<JsValue>,
) -> Result<JsValue> {
    let entries = Entries {
        log: hash_arg(log)?,
        from,
        entries: bytes_of(entries)?,
    };
    Ok(to_js(&entries.to_outcome()))
}

/// The entries that `response` answers the read `read` with, or undefined for a failure. `host`
/// is the key of the log's host. Throws a `CronchError` for a response that a reader discards
/// (Section 9.4): one that doesn't answer this read, whose result is neither entries nor a
/// failure, whose `log` or `from` isn't the read's, whose
/// first entry from 0 isn't the one named `log`, or that isn't signed by `host`.
#[wasm_bindgen(js_name = acceptLogEntries, unchecked_return_type = "LogEntriesData | undefined")]
pub fn accept_log_entries(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] read: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Envelope")] response: JsValue,
    host: &str,
) -> Result<JsValue> {
    let read = valid_envelope(&read)?;
    exchange::check(&read).map_err(rejection)?;
    let response = valid_envelope(&response)?;
    exchange::check(&response).map_err(rejection)?;
    let host: Key = host
        .parse()
        .map_err(|_| type_error("a key is its encoding as lowercase hexadecimal digits"))?;
    let entries = match exchange::accept_entries(&read, &response, &host) {
        Ok(Some(entries)) => entries,
        Ok(None) => {
            let Payload::Response(r) = &response.payload else {
                unreachable!("accept_entries discards anything but a response")
            };
            if matches!(r.result, Outcome::Failure(_)) {
                return Ok(JsValue::UNDEFINED);
            }
            return Err(rejection(Error::Invalid(
                "a result that a read doesn't permit",
            )));
        }
        Err(Discard::Invalid(e)) => return Err(rejection(e)),
        Err(Discard::BadSignature) => {
            return Err(rejection(Error::Invalid(
                "entries not signed by the log's host",
            )))
        }
        Err(_) => {
            return Err(rejection(Error::Invalid(
                "entries that don't answer this read",
            )))
        }
    };
    let data = js_sys::Object::new();
    set(&data, "log", &hash_js(&entries.log));
    set(&data, "from", &entries.from.into());
    let list: Array = entries
        .entries
        .iter()
        .map(|e| JsValue::from(Uint8Array::from(&e[..])))
        .collect();
    set(&data, "entries", &list);
    Ok(data.into())
}

fn rule_js(rule: &Rule) -> JsValue {
    let (kind, checkers) = match rule {
        Rule::Any(c) => ("any", c),
        Rule::All(c) => ("all", c),
    };
    let data = js_sys::Object::new();
    set(
        &data,
        kind,
        &checkers.iter().map(hash_js).collect::<Array>(),
    );
    data.into()
}

fn item_js(item: &Item, time: u64) -> JsValue {
    let data = js_sys::Object::new();
    set(&data, "time", &time.into());
    let kind = match item {
        Item::Terms => "terms",
        Item::Bounty {
            goal,
            unit,
            amount,
            posting,
        } => {
            set(&data, "goal", &hash_js(goal));
            set(&data, "unit", &unit.into());
            set(&data, "amount", &(*amount).into());
            set(&data, "holder", &posting.holder.clone().into());
            let checkers = js_sys::Object::new();
            for (language, rule) in &posting.checkers {
                set(&checkers, &language.to_string(), &rule_js(rule));
            }
            set(&data, "checkers", &checkers);
            if let Some(expiry) = posting.expiry {
                set(&data, "expiry", &expiry.into());
            }
            "bounty"
        }
        Item::Commit(digest) => {
            set(&data, "digest", &hash_js(digest));
            "commit"
        }
        Item::Reveal(reveal, digest) => {
            set(&data, "digest", &hash_js(digest));
            set(&data, "party", &reveal.party.clone().into());
            set(&data, "goal", &hash_js(&reveal.goal));
            let construction = Object::Construction(reveal.construction.clone());
            set(&data, "construction", &to_js(&construction));
            "reveal"
        }
        Item::Head(head) => {
            set(&data, "size", &head.size.into());
            set(&data, "entry", &hash_js(&head.entry));
            set(&data, "witness", &head.witness.to_string().into());
            "head"
        }
    };
    set(&data, "kind", &kind.into());
    data.into()
}

/// The log whose entries' encodings are `entries`, in order, as a reader reads it (Section 9.2).
/// Throws a `CronchError` whose `log` says why for a log that a reader rejects.
#[wasm_bindgen(js_name = readLog, unchecked_return_type = "LogData")]
pub fn read_log(
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] entries: Vec<JsValue>,
) -> Result<JsValue> {
    let log = read(entries)?;
    let data = js_sys::Object::new();
    set(&data, "name", &hash_js(&log.name));
    set(&data, "host", &log.terms.host.to_string().into());
    set(&data, "reveal", &log.terms.reveal.into());
    set(&data, "clock", &format!("e{}", log.terms.clock).into());
    let items: Array = log
        .items
        .iter()
        .zip(&log.entries)
        .map(|(item, entry)| item_js(item, entry.time))
        .collect();
    set(&data, "items", &items);
    Ok(data.into())
}

/// The payout of the bounty whose offer is at `position` in the log `entries`, as of its last
/// entry (Section 11). `accepted` holds, by the position of its reveal in decimal, the holes of
/// each answer that the offer's checkers accept. Undefined if no offer of a bounty is at
/// `position`.
#[wasm_bindgen(js_name = bountyPayout, unchecked_return_type = "PayoutData | undefined")]
pub fn bounty_payout(
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] entries: Vec<JsValue>,
    position: usize,
    #[wasm_bindgen(unchecked_param_type = "Record<string, Hash[]>")] accepted: JsValue,
) -> Result<JsValue> {
    let log = read(entries)?;
    let holes: BTreeMap<String, Vec<String>> = super::from_js(&accepted)?;
    let mut by_reveal = BTreeMap::new();
    for (at, holes) in holes {
        let at: usize = at
            .parse()
            .map_err(|_| type_error("a reveal's position is a decimal number"))?;
        let holes = holes
            .iter()
            .map(|h| h.parse().map_err(|e| type_error(&format!("{e}"))))
            .collect::<Result<Vec<Hash>>>()?;
        by_reveal.insert(at, holes);
    }
    let Some(payout) = exchange::payout(&log, position, &by_reveal) else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = js_sys::Object::new();
    match payout {
        Payout::Open => set(&data, "state", &"open".into()),
        Payout::Expired => set(&data, "state", &"expired".into()),
        Payout::Settled { closed, payments } => {
            set(&data, "state", &"settled".into());
            set(&data, "closed", &closed.into());
            let payments: Array = payments
                .iter()
                .map(|p| {
                    let payment = js_sys::Object::new();
                    set(&payment, "commit", &(p.order as u32).into());
                    set(&payment, "party", &p.party.clone().into());
                    set(&payment, "effort", &p.effort.into());
                    set(&payment, "amount", &p.amount.into());
                    JsValue::from(payment)
                })
                .collect();
            set(&data, "payments", &payments);
        }
    }
    Ok(data.into())
}
