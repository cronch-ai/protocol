use super::exchange_v1::{extension, key_of, offer_with, secret, solve, REQUESTER};
use super::{
    arr, b, checker, complete, example_goal, example_language, form, hex, m, mh, program_goal,
    signatures, signed_v1, stated, t, u, Json,
};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::exchange::{
    self, Commit, Entries, Entry, Head, Offer, Payout, Posting, Read, Reveal, Rule, Terms,
};
use cronch_protocol::Response;
use cronch_protocol::{signed, Call, Construction, Envelope, Goal, Hash, Key, Object, Payload};
use cronch_protocol::{CheckReceipt, CheckResult, SecretKey};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

/// RFC 8032's test keys 1024 and SHA(abc): <https://www.rfc-editor.org/rfc/rfc8032#section-7.1>.
pub const HOST: &str = "f5e5767cf153319517630f226876b86c8160cc583bc013744c6bf255f5cc0ee5";
pub const WITNESS: &str = "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42";

const CENTS: &str = "budget/v1:iso4217_usd_e2";
const HOLDER: &str = "did:web:node.example";
const CY: &str = "did:web:cy.example";
const BO: &str = "did:web:bo.example";
const DI: &str = "did:web:di.example";
const EVE: &str = "did:web:eve.example";
const FAY: &str = "did:web:fay.example";
const GUS: &str = "did:web:gus.example";

/// A log being written, and what the requester's checkers accept of it: the holes of each
/// accepted answer, by the position of its reveal.
struct Book {
    entries: Vec<Entry>,
    accepted: BTreeMap<usize, Vec<Hash>>,
}

impl Book {
    fn new(reveal: u64, clock: u8) -> Book {
        let terms = Terms::new(key_of(HOST), reveal, clock).unwrap();
        let first = Entry {
            time: 0,
            body: terms.encode(),
            prev: None,
        };
        Book {
            entries: vec![first],
            accepted: BTreeMap::new(),
        }
    }

    fn name(&self) -> Hash {
        self.entries[0].hash()
    }

    fn nonce(&self) -> Vec<u8> {
        vec![self.entries.len() as u8; 16]
    }

    fn post(&mut self, time: u64, envelope: &Envelope) -> usize {
        let next = self.entries.last().unwrap().next(time, envelope.encode());
        self.entries.push(next);
        self.entries.len() - 1
    }

    fn call(&mut self, time: u64, call: Call) -> usize {
        let envelope = Envelope::new(self.nonce(), Payload::Call(call));
        self.post(time, &envelope)
    }

    fn offer(&mut self, time: u64, goal: &Goal, amount: u64, expiry: Option<u64>) -> usize {
        let envelope = bounty(self.name(), amount, expiry, goal.clone(), self.nonce());
        self.post(time, &envelope)
    }

    fn offer_by(&mut self, time: u64, goal: &Goal, amount: u64, rule: Rule) -> usize {
        let checkers = BTreeMap::from([(example_language().content_hash(), rule)]);
        let envelope = bounty_by(
            self.name(),
            amount,
            None,
            goal.clone(),
            self.nonce(),
            checkers,
        );
        self.post(time, &envelope)
    }

    fn made(&self, party: &str, goal: &Goal, holes: &[&Goal]) -> Reveal {
        Reveal {
            log: self.name(),
            party: party.into(),
            goal: goal.content_hash(),
            construction: construction(party, holes),
        }
    }

    fn commit(&mut self, time: u64, reveal: &Reveal) -> usize {
        let commit = Commit {
            log: reveal.log,
            digest: reveal.digest().unwrap(),
        };
        self.call(time, commit.to_call())
    }

    fn reveal(&mut self, time: u64, reveal: &Reveal) -> usize {
        self.call(time, reveal.to_call().unwrap())
    }

    /// A commit at `at` and its reveal at `revealed`, which the checkers accept.
    fn answer(&mut self, at: u64, revealed: u64, party: &str, goal: &Goal, holes: &[&Goal]) {
        let reveal = self.made(party, goal, holes);
        self.commit(at, &reveal);
        let position = self.reveal(revealed, &reveal);
        self.accept(position, holes);
    }

    fn accept(&mut self, position: usize, holes: &[&Goal]) {
        let holes = holes.iter().map(|h| h.content_hash()).collect();
        self.accepted.insert(position, holes);
    }

    /// The witness's head of the log as it is, appended at `time`.
    fn witness(&mut self, time: u64) -> usize {
        let head = exchange::sign_head(
            &secret(WITNESS),
            self.name(),
            self.entries.len() as u64,
            self.entries.last().unwrap().hash(),
        )
        .unwrap();
        self.call(time, head.to_call())
    }

    fn encodings(&self) -> Vec<Vec<u8>> {
        self.entries.iter().map(Entry::encode).collect()
    }
}

/// The checker K of the core's vectors, which checks a term against its goal.
fn kernel() -> Hash {
    Object::Construction(checker()).content_hash()
}

/// The checker A, which fails a term that rests on an axiom of its author's.
fn axioms() -> Hash {
    let term = form("text", vec![("text", t("accept t when t uses no axiom"))]);
    Object::Construction(Construction { term }).content_hash()
}

fn both() -> BTreeSet<Hash> {
    BTreeSet::from([kernel(), axioms()])
}

/// The checkers of most offers: all of K and A for the example language, and K for `dafny`.
fn checkers() -> BTreeMap<Hash, Rule> {
    BTreeMap::from([
        (example_language().content_hash(), Rule::All(both())),
        (
            cronch_protocol::dafny::language_hash(),
            Rule::Any(BTreeSet::from([kernel()])),
        ),
    ])
}

fn bounty(log: Hash, amount: u64, expiry: Option<u64>, goal: Goal, nonce: Vec<u8>) -> Envelope {
    bounty_by(log, amount, expiry, goal, nonce, checkers())
}

fn bounty_by(
    log: Hash,
    amount: u64,
    expiry: Option<u64>,
    goal: Goal,
    nonce: Vec<u8>,
    checkers: BTreeMap<Hash, Rule>,
) -> Envelope {
    let posting = Posting {
        holder: HOLDER.into(),
        log,
        checkers,
        expiry,
    };
    Offer::bounty(CENTS, amount, posting)
        .unwrap()
        .envelope(goal, nonce, &secret(REQUESTER), Some(key_of(HOST)))
        .unwrap()
}

/// A construction by `party` whose term links to each of `holes`.
fn construction(party: &str, holes: &[&Goal]) -> Construction {
    let refs = holes.iter().map(|h| h.content_hash().to_link()).collect();
    let text = format!("a term found by {party}");
    Construction {
        term: form("expr", vec![("text", t(&text)), ("refs", arr(refs))]),
    }
}

fn h1() -> Goal {
    stated("forall b, 0 + b = b + 0")
}

fn h2() -> Goal {
    stated("forall a b, a + b = b + a -> succ a + b = b + succ a")
}

fn h4() -> Goal {
    stated("forall a b, a + b = b + a, by induction on b")
}

/// The example of exchange-v1.md, "Example", for the goal `g`: the offer at 0, Cy's answer with
/// the holes H1 and H2 at 1, revealed at `cy_revealed`, Bo's for H1 at 4 and Di's for H2 at 10.
fn example(g: &Goal, cy_revealed: u64) -> Book {
    let mut book = Book::new(10, 3);
    book.offer(0, g, 100, None);
    book.answer(1, cy_revealed, CY, g, &[&h1(), &h2()]);
    book.answer(4, 4, BO, &h1(), &[]);
    book.answer(10, 10, DI, &h2(), &[]);
    book
}

/// The example's log with a witness's head: the first vector of exchange-v1-log.json.
fn witnessed() -> Book {
    let mut book = example(&example_goal(), 1);
    book.witness(21);
    book
}

/// The name of the first log of exchange-v1-log.json.
pub fn example_log() -> Hash {
    witnessed().name()
}

/// The name of the log of exchange-v1-log.json of one entry, whose clock counts microseconds.
pub fn microsecond_log() -> Hash {
    Book::new(10_000_000, 6).name()
}

/// A response to `call` whose result is `entries`, signed by `signer`.
fn entries_for(call: &Envelope, entries: &Entries, signer: &str, required: bool) -> Envelope {
    let response = Response::new(call.request_hash(), entries.to_outcome());
    let mut envelope = Envelope::new(vec![0x57; 16], Payload::Response(response));
    signed::sign(&mut envelope, &secret(signer), None, required).unwrap();
    envelope
}

/// A response to `call` whose result is the entry for it at time 4, signed by the host.
pub fn entry_response(call: &Envelope) -> Envelope {
    entry_for(call, call, true)
}

fn entry_for(call: &Envelope, body: &Envelope, required: bool) -> Envelope {
    let entry = Book::new(10, 3).entries[0].next(4, body.encode());
    let response = Response::new(call.request_hash(), entry.to_outcome());
    let mut envelope = Envelope::new(vec![0x44; 16], Payload::Response(response));
    signed::sign(&mut envelope, &secret(HOST), None, required).unwrap();
    envelope
}

pub struct Messages {
    pub valid: Vec<(&'static str, Envelope, Option<Key>)>,
    pub invalid: Vec<(&'static str, Envelope)>,
    pub exchanges: Vec<(&'static str, Envelope, Envelope, Option<&'static str>)>,
    pub acceptances: Vec<Acceptance>,
}

/// An offer, an answer's goal and construction, the check receipts a party has of it, the keys of
/// the offer's holder, and whether the answer is accepted.
pub struct Acceptance {
    pub name: &'static str,
    pub offer: Envelope,
    pub goal: Goal,
    pub construction: Hash,
    pub receipts: Vec<Object>,
    pub holder: Vec<Key>,
    pub accepted: bool,
}

fn call(kind: &str, fields: Vec<(&str, Value)>) -> Envelope {
    let payload = Payload::Call(Call::Extension(extension(kind, fields)));
    Envelope::new(vec![0x55; 16], payload)
}

/// The offers, calls and results of a bounty, as messages.
pub fn messages() -> Messages {
    let book = Book::new(10, 3);
    let log = book.name();
    let host = key_of(HOST);
    let offer = bounty(log, 100, None, example_goal(), vec![0x51; 16]);
    let reveal = book.made(BO, &h1(), &[]);
    let digest = reveal.digest().unwrap();
    let commit = Envelope::new(
        vec![0x52; 16],
        Payload::Call(Commit { log, digest }.to_call()),
    );
    let revealed = Envelope::new(vec![0x53; 16], Payload::Call(reveal.to_call().unwrap()));
    let head = exchange::sign_head(&secret(WITNESS), log, 1, log).unwrap();
    let headed = Envelope::new(vec![0x54; 16], Payload::Call(head.to_call()));
    let partial = book.made(CY, &example_goal(), &[&h1(), &h2()]);

    let example = example_language().content_hash().to_string();
    let links = |checkers: &[Hash]| arr(checkers.iter().map(Hash::to_link).collect());
    let (first, second) = {
        let mut ordered = both().into_iter();
        (ordered.next().unwrap(), ordered.next().unwrap())
    };
    let all_of = |checkers: Value| m(vec![(example.as_str(), m(vec![("all", checkers)]))]);
    let posted = |entries: Vec<(&str, Value)>| {
        offer_with(cbor::encode(&m(entries)), solve(), true, Some(true))
    };
    let data = |price: Value, rest: Vec<(&str, Value)>| {
        let mut entries = vec![
            ("price", price),
            ("log", mh(&log)),
            ("checkers", all_of(links(&[first, second]))),
        ];
        entries.extend(rest);
        posted(entries)
    };
    let cents = |n: u64| m(vec![(CENTS, u(n))]);
    let holder = || ("holder", t(HOLDER));
    let checked = |checkers: Value| {
        posted(vec![
            ("price", cents(100)),
            ("log", mh(&log)),
            holder(),
            ("checkers", checkers),
        ])
    };
    let any_offer = bounty_by(
        log,
        100,
        None,
        example_goal(),
        vec![0x51; 16],
        BTreeMap::from([(example_language().content_hash(), Rule::Any(both()))]),
    );
    let padded = {
        let mut text = example.clone();
        text.pop();
        text.push('b');
        text
    };
    let answer = complete().content_hash();
    let other_answer = super::partial().content_hash();
    let program = super::dafny::goal("method(n: nat) returns (m: nat) ensures m == 2 * n");
    let holder_key = signed_v1::ed25519_1();
    let eve = secret(WITNESS);
    let receipt = |by: &SecretKey, goal: &Goal, checker: Hash, result: CheckResult| {
        signed::sign_check_receipt(answer, goal.content_hash(), checker, result, by).unwrap()
    };
    let old_run = |goal: &Goal, result: CheckResult| {
        signed_v1::sign_check_run(answer, goal.content_hash(), kernel(), result, &holder_key)
    };
    let run = |by: &SecretKey, goal: &Goal, checker: Hash, result: CheckResult| {
        Object::CheckReceipt(receipt(by, goal, checker, result))
    };
    let passes = |goal: &Goal, checkers: &[Hash]| -> Vec<Object> {
        checkers
            .iter()
            .map(|c| run(&holder_key, goal, *c, CheckResult::Passed))
            .collect()
    };
    let g = example_goal();
    let acceptance =
        |name, offer: &Envelope, goal: &Goal, receipts: Vec<Object>, accepted| Acceptance {
            name,
            offer: offer.clone(),
            goal: goal.clone(),
            construction: answer,
            receipts,
            holder: vec![signed::public_key(&holder_key)],
            accepted,
        };
    let reveal_fields = |party: &str, construction: Value| {
        vec![
            ("log", mh(&log)),
            ("party", t(party)),
            ("goal", mh(&h1().content_hash())),
            ("construction", construction),
        ]
    };
    let object = |o: Object| cbor::decode(&o.encode()).unwrap();
    let read_of = |from: u64| {
        Envelope::new(
            vec![0x56; 16],
            Payload::Call(
                Read {
                    log: example_log(),
                    from,
                }
                .to_call(),
            ),
        )
    };
    let encodings = witnessed().encodings();
    let page = |log: Hash, from: u64, positions: std::ops::Range<usize>| Entries {
        log,
        from,
        entries: encodings[positions].to_vec(),
    };
    let (read_0, read_2, read_9) = (read_of(0), read_of(2), read_of(9));
    let answer = |read: &Envelope, entries: Entries| entries_for(read, &entries, HOST, true);
    let named = example_log();
    let read_fields = |from: Value, log: Value| vec![("log", log), ("from", from)];
    let entries_fields =
        |entries: Value| vec![("log", mh(&named)), ("from", u(2)), ("entries", entries)];
    let host_signed = |payload: Response, required: bool| {
        let mut envelope = Envelope::new(vec![0x57; 16], Payload::Response(payload));
        signed::sign(&mut envelope, &secret(HOST), None, required).unwrap();
        envelope
    };
    let entries_result = |fields: Vec<(&str, Value)>| {
        Response::new(
            read_2.request_hash(),
            cronch_protocol::Outcome::Extension(extension(exchange::ENTRIES, fields)),
        )
    };
    let unsigned_entries = Envelope::new(
        vec![0x57; 16],
        Payload::Response(Response::new(
            read_2.request_hash(),
            page(named, 2, 2..5).to_outcome(),
        )),
    );
    let unsigned_entry = {
        let Payload::Response(r) = entry_response(&commit).payload else {
            unreachable!()
        };
        Envelope::new(vec![0x44; 16], Payload::Response(r))
    };

    Messages {
        valid: vec![
            ("an offer of a bounty", offer.clone(), Some(host)),
            (
                "an offer of a bounty that expires",
                bounty(log, 100, Some(86_400_000), example_goal(), vec![0x51; 16]),
                Some(host),
            ),
            (
                "an offer of a bounty whose rule is any of two checkers",
                any_offer.clone(),
                Some(host),
            ),
            ("a commit", commit.clone(), None),
            (
                "a reveal of a complete construction",
                revealed.clone(),
                None,
            ),
            (
                "a reveal of a construction with two holes",
                Envelope::new(vec![0x53; 16], Payload::Call(partial.to_call().unwrap())),
                None,
            ),
            ("a head", headed.clone(), None),
            ("an entry", entry_response(&commit), None),
            ("a read", read_2.clone(), None),
            (
                "entries 2 to 4 of a log",
                answer(&read_2, page(named, 2, 2..5)),
                None,
            ),
            (
                "no entries, at the end of a log",
                answer(&read_9, page(named, 9, 9..9)),
                None,
            ),
        ],
        invalid: vec![
            (
                "a bounty priced in two units",
                data(
                    m(vec![(CENTS, u(100)), ("budget/v1:iso4217_eur_e2", u(90))]),
                    vec![holder()],
                ),
            ),
            (
                "a bounty with an arbiter",
                data(
                    cents(100),
                    vec![holder(), ("arbiter", m(vec![("Ed25519", b(&[1; 32]))]))],
                ),
            ),
            ("a bounty without a holder", data(cents(100), vec![])),
            (
                "a bounty whose holder is a name, not a decentralized identifier",
                data(cents(100), vec![("holder", t("node.example"))]),
            ),
            (
                "a bounty whose expiry is zero",
                data(cents(100), vec![holder(), ("expiry", u(0))]),
            ),
            (
                "a bounty without checkers",
                posted(vec![("price", cents(100)), ("log", mh(&log)), holder()]),
            ),
            (
                "a sale with checkers",
                posted(vec![
                    ("price", cents(100)),
                    ("checkers", all_of(links(&[first, second]))),
                ]),
            ),
            (
                "a bounty whose checkers have no language",
                checked(m(vec![])),
            ),
            ("a rule that lists no checker", checked(all_of(links(&[])))),
            (
                "a rule that is both any and all",
                checked(m(vec![(
                    example.as_str(),
                    m(vec![("any", links(&[first])), ("all", links(&[second]))]),
                )])),
            ),
            (
                "a rule whose checkers are not in ascending order",
                checked(all_of(links(&[second, first]))),
            ),
            (
                "a rule that lists a checker twice",
                checked(all_of(links(&[first, first]))),
            ),
            (
                "a rule whose checker is a hash, not a link",
                checked(all_of(arr(vec![mh(&first)]))),
            ),
            (
                "a rule for a language named by its name",
                checked(m(vec![("example", m(vec![("all", links(&[first]))]))])),
            ),
            (
                "a rule for a language whose text has padding bits that are not zero",
                checked(m(vec![(
                    padded.as_str(),
                    m(vec![("all", links(&[first]))]),
                )])),
            ),
            (
                "a commit whose digest is a digest, not a hash",
                call(
                    exchange::COMMIT,
                    vec![("log", mh(&log)), ("digest", b(digest.digest()))],
                ),
            ),
            (
                "a commit that names its party",
                call(
                    exchange::COMMIT,
                    vec![("log", mh(&log)), ("digest", mh(&digest)), ("party", t(BO))],
                ),
            ),
            (
                "a reveal whose party is a name, not a decentralized identifier",
                call(
                    exchange::REVEAL,
                    reveal_fields("bo", object(Object::Construction(construction(BO, &[])))),
                ),
            ),
            (
                "a reveal of a goal, not a construction",
                call(
                    exchange::REVEAL,
                    reveal_fields(BO, object(Object::Goal(h1()))),
                ),
            ),
            (
                "a head of no entries",
                call(
                    exchange::HEAD,
                    vec![
                        ("log", mh(&log)),
                        ("size", u(0)),
                        ("entry", mh(&log)),
                        ("witness", cbor::decode(&head.witness.encode()).unwrap()),
                        ("signature", cbor::decode(&head.signature.encode()).unwrap()),
                    ],
                ),
            ),
            (
                "an entry whose signature is not required",
                entry_for(&commit, &commit, false),
            ),
            ("an unsigned entry", unsigned_entry),
            (
                "a read whose from is text",
                call(exchange::READ, read_fields(t("2"), mh(&named))),
            ),
            (
                "a read of a log named by its link, not its hash",
                call(exchange::READ, read_fields(u(2), named.to_link())),
            ),
            (
                "a read with an undefined key",
                call(exchange::READ, {
                    let mut fields = read_fields(u(2), mh(&named));
                    fields.push(("to", u(5)));
                    fields
                }),
            ),
            (
                "entries whose entry is a map, not a byte string",
                host_signed(
                    entries_result(entries_fields(arr(vec![
                        cbor::decode(&encodings[2]).unwrap()
                    ]))),
                    true,
                ),
            ),
            (
                "entries without a from",
                host_signed(
                    entries_result(vec![
                        ("log", mh(&named)),
                        ("entries", arr(vec![b(&encodings[2])])),
                    ]),
                    true,
                ),
            ),
            (
                "entries whose signature is not required",
                entries_for(&read_2, &page(named, 2, 2..5), HOST, false),
            ),
            ("unsigned entries", unsigned_entries),
        ],
        exchanges: vec![
            (
                "an entry for an offer of a bounty",
                offer.clone(),
                entry_response(&offer),
                None,
            ),
            (
                "an entry for a commit",
                commit.clone(),
                entry_response(&commit),
                None,
            ),
            (
                "an entry for a reveal",
                revealed.clone(),
                entry_response(&revealed),
                None,
            ),
            (
                "an entry for a head",
                headed.clone(),
                entry_response(&headed),
                None,
            ),
            (
                "an entry whose body is another call",
                commit.clone(),
                entry_for(&commit, &revealed, true),
                Some("mismatch"),
            ),
            (
                "an entry altered after signing",
                commit.clone(),
                {
                    let mut e = entry_response(&commit);
                    let Payload::Response(r) = &mut e.payload else {
                        unreachable!()
                    };
                    let mut entry = Entry::of(&r.result).unwrap().unwrap();
                    entry.time = 3;
                    r.result = entry.to_outcome();
                    e
                },
                Some("signature"),
            ),
            (
                "entries 0 and 1, from the start of a log",
                read_0.clone(),
                answer(&read_0, page(named, 0, 0..2)),
                None,
            ),
            (
                "entries 2 to 4 of a log",
                read_2.clone(),
                answer(&read_2, page(named, 2, 2..5)),
                None,
            ),
            (
                "no entries, at the end of a log",
                read_9.clone(),
                answer(&read_9, page(named, 9, 9..9)),
                None,
            ),
            (
                "entries for a commit",
                commit.clone(),
                answer(&commit, page(named, 2, 2..5)),
                Some("mismatch"),
            ),
            (
                "an entry for a read",
                read_2.clone(),
                entry_response(&read_2),
                Some("mismatch"),
            ),
            (
                "entries of another log",
                read_2.clone(),
                answer(&read_2, page(microsecond_log(), 2, 2..5)),
                Some("mismatch"),
            ),
            (
                "entries from another position",
                read_2.clone(),
                answer(&read_2, page(named, 3, 3..5)),
                Some("mismatch"),
            ),
            (
                "entries from the start of another log",
                read_0.clone(),
                answer(
                    &read_0,
                    Entries {
                        log: named,
                        from: 0,
                        entries: Book::new(10_000_000, 6).encodings(),
                    },
                ),
                Some("mismatch"),
            ),
            (
                "entries altered after signing",
                read_2.clone(),
                {
                    let mut e = answer(&read_2, page(named, 2, 2..5));
                    let Payload::Response(r) = &mut e.payload else {
                        unreachable!()
                    };
                    r.result = page(named, 2, 2..4).to_outcome();
                    e
                },
                Some("signature"),
            ),
            (
                "entries signed by a key that is not the host's",
                read_2.clone(),
                entries_for(&read_2, &page(named, 2, 2..5), WITNESS, true),
                Some("signature"),
            ),
        ],
        acceptances: vec![
            acceptance(
                "all of two checkers, and the holder passes both",
                &offer,
                &g,
                passes(&g, &[kernel(), axioms()]),
                true,
            ),
            acceptance(
                "all of two checkers, and the holder passes one",
                &offer,
                &g,
                passes(&g, &[kernel()]),
                false,
            ),
            acceptance(
                "any of two checkers, and the holder passes one",
                &any_offer,
                &g,
                passes(&g, &[kernel()]),
                true,
            ),
            acceptance(
                "any of two checkers, and the holder fails both",
                &any_offer,
                &g,
                vec![
                    run(&holder_key, &g, kernel(), CheckResult::Failed),
                    run(&holder_key, &g, axioms(), CheckResult::Failed),
                ],
                false,
            ),
            acceptance(
                "any of two checkers, and the holder has no check receipt",
                &any_offer,
                &g,
                vec![],
                false,
            ),
            acceptance(
                "only the holder's check receipts are trusted",
                &any_offer,
                &g,
                vec![
                    run(&eve, &g, kernel(), CheckResult::Passed),
                    run(&eve, &g, axioms(), CheckResult::Passed),
                ],
                false,
            ),
            acceptance(
                "the holder passes and fails the same checker",
                &any_offer,
                &g,
                vec![
                    run(&holder_key, &g, kernel(), CheckResult::Passed),
                    run(&holder_key, &g, kernel(), CheckResult::Failed),
                ],
                false,
            ),
            acceptance(
                "a check receipt of another construction",
                &any_offer,
                &g,
                vec![Object::CheckReceipt(
                    signed::sign_check_receipt(
                        other_answer,
                        g.content_hash(),
                        kernel(),
                        CheckResult::Passed,
                        &holder_key,
                    )
                    .unwrap(),
                )],
                false,
            ),
            acceptance(
                "a check receipt of the holder's whose result was altered after signing",
                &any_offer,
                &g,
                vec![Object::CheckReceipt(CheckReceipt {
                    result: CheckResult::Passed,
                    ..receipt(&holder_key, &g, kernel(), CheckResult::Failed)
                })],
                false,
            ),
            acceptance(
                "any of two checkers, and the holder passes one by a check run, read as a check receipt",
                &any_offer,
                &g,
                vec![Object::CheckRun(old_run(&g, CheckResult::Passed))],
                true,
            ),
            acceptance(
                "a check run of the holder's whose verdict was altered after signing",
                &any_offer,
                &g,
                vec![Object::CheckRun(cronch_protocol::CheckRun {
                    verdict: CheckResult::Passed,
                    ..old_run(&g, CheckResult::Failed)
                })],
                false,
            ),
            acceptance(
                "a checker passes that the rule does not list",
                &offer,
                &program,
                passes(&program, &[axioms()]),
                false,
            ),
            acceptance(
                "a goal in dafny, which the rule for dafny accepts",
                &offer,
                &program,
                passes(&program, &[kernel()]),
                true,
            ),
            acceptance(
                "a language that the offer has no rule for",
                &any_offer,
                &program,
                passes(&program, &[kernel(), axioms()]),
                false,
            ),
        ],
    }
}

fn log_hex(encodings: &[Vec<u8>]) -> String {
    hex(&cbor::encode(&arr(encodings
        .iter()
        .map(|e| b(e))
        .collect())))
}

fn log_vector(name: &str, encodings: Vec<Vec<u8>>, error: Option<&str>) -> Json {
    let got = exchange::read(&encodings);
    let kind = got.as_ref().err().map(|e| match e {
        exchange::LogError::Entry => "entry",
        exchange::LogError::Terms => "terms",
        exchange::LogError::Chain => "chain",
        exchange::LogError::Time => "time",
        exchange::LogError::Body => "body",
    });
    assert_eq!(kind, error, "{name}");
    let mut v = json!({
        "name": name, "kind": "log", "hex": log_hex(&encodings), "valid": error.is_none(),
    });
    match got {
        Ok(log) => {
            v["log"] = json!(log.name.to_string());
            v["reveal"] = json!(log.terms.reveal);
            v["clock"] = json!(format!("e{}", log.terms.clock));
        }
        Err(_) => v["error"] = json!(error),
    }
    v
}

/// The payout of the bounty at `position` in `book`, which the vector states and `expected`
/// repeats: the state, and each paid answer's party, effort and amount.
fn payout_vector(
    name: &str,
    book: &Book,
    position: usize,
    state: &str,
    expected: &[(&str, u64, u64)],
) -> Json {
    let log = exchange::read(&book.encodings()).unwrap();
    let got = exchange::payout(&log, position, &book.accepted).unwrap();
    let accepted: BTreeMap<String, Vec<String>> = book
        .accepted
        .iter()
        .map(|(at, holes)| (at.to_string(), holes.iter().map(Hash::to_string).collect()))
        .collect();
    let mut v = json!({
        "name": name,
        "kind": "payout",
        "hex": log_hex(&book.encodings()),
        "valid": true,
        "bounty": position,
        "accepted": accepted,
    });
    match got {
        Payout::Open => assert_eq!(state, "open", "{name}"),
        Payout::Expired => assert_eq!(state, "expired", "{name}"),
        Payout::Settled { closed, payments } => {
            assert_eq!(state, "settled", "{name}");
            let rows: Vec<(&str, u64, u64)> = payments
                .iter()
                .map(|p| (p.party.as_str(), p.effort, p.amount))
                .collect();
            assert_eq!(rows, expected, "{name}");
            v["closed"] = json!(closed);
            v["payments"] = payments
                .iter()
                .map(|p| {
                    json!({
                        "commit": p.order, "party": p.party, "effort": p.effort, "amount": p.amount,
                    })
                })
                .collect();
        }
    }
    v["state"] = json!(state);
    v
}

fn replaced(mut encodings: Vec<Vec<u8>>, at: usize, entry: &Entry) -> Vec<Vec<u8>> {
    encodings[at] = entry.encode();
    encodings
}

pub fn vectors() -> Json {
    let g = example_goal();
    let pure = program_goal(&[], "every run is a prefix of [halted (2 * n)]");
    let http = signatures::signature("http").content_hash();
    let effectful = program_goal(
        &[(http, &["get"])],
        "every run is a prefix of [requested http get url, answered r, halted r]",
    );
    let split = [(CY, 1, 8), (BO, 3, 23), (DI, 9, 69)];
    let mut out = Vec::new();

    let witnessed = witnessed();
    out.push(log_vector(
        "the example's log, with a witness's head",
        witnessed.encodings(),
        None,
    ));
    out.push(log_vector(
        "a log of its first entry alone, whose clock counts microseconds",
        Book::new(10_000_000, 6).encodings(),
        None,
    ));
    let entries = witnessed.entries.clone();
    let encodings = witnessed.encodings();
    out.push(log_vector(
        "a log without its first entry",
        encodings[1..].to_vec(),
        Some("terms"),
    ));
    let e3 = Entry {
        body: cbor::encode(&m(vec![
            ("host", cbor::decode(&key_of(HOST).encode()).unwrap()),
            ("reveal", u(10)),
            ("clock", t("e3")),
        ])),
        ..entries[0].clone()
    };
    out.push(log_vector(
        "terms that state the clock that they have without stating it",
        vec![e3.encode()],
        Some("terms"),
    ));
    out.push(log_vector(
        "an entry that is an envelope, not an entry",
        vec![encodings[0].clone(), entries[1].body.clone()],
        Some("entry"),
    ));
    let moved = Entry {
        time: 2,
        ..entries[2].clone()
    };
    out.push(log_vector(
        "an entry altered after the next was appended",
        replaced(encodings.clone(), 2, &moved),
        Some("chain"),
    ));
    let early = entries[3].next(0, entries[4].body.clone());
    out.push(log_vector(
        "an entry earlier than the one before it",
        replaced(encodings[..5].to_vec(), 4, &early),
        Some("time"),
    ));
    let append = |body: &Envelope| {
        let mut all = encodings[..2].to_vec();
        all.push(entries[1].next(1, body.encode()).encode());
        all
    };
    out.push(log_vector(
        "an entry whose body is an offer of a sale",
        append(&{
            let sale = Offer::new(BTreeMap::from([(CENTS.to_string(), 100)]), None).unwrap();
            sale.envelope(g.clone(), vec![9; 16], &secret(REQUESTER), None)
                .unwrap()
        }),
        Some("body"),
    ));
    let other = Book::new(11, 3);
    out.push(log_vector(
        "an entry whose body is a commit on another log",
        append(&Envelope::new(
            vec![9; 16],
            Payload::Call(
                Commit {
                    log: other.name(),
                    digest: other.made(BO, &h1(), &[]).digest().unwrap(),
                }
                .to_call(),
            ),
        )),
        Some("body"),
    ));
    out.push(log_vector(
        "an entry whose body is a response",
        append(&entry_response(&Envelope::new(vec![9; 16], solve()))),
        Some("body"),
    ));
    let ahead: Head =
        exchange::sign_head(&secret(WITNESS), witnessed.name(), 4, entries[3].hash()).unwrap();
    out.push(log_vector(
        "a head of more entries than come before it",
        append(&Envelope::new(vec![9; 16], Payload::Call(ahead.to_call()))),
        Some("body"),
    ));
    let forged = Head {
        entry: entries[0].hash(),
        ..exchange::sign_head(&secret(WITNESS), witnessed.name(), 2, entries[1].hash()).unwrap()
    };
    out.push(log_vector(
        "a head whose entry is not the one at its position",
        append(&Envelope::new(vec![9; 16], Payload::Call(forged.to_call()))),
        Some("body"),
    ));

    for (kind, goal) in [
        ("a proof", &g),
        ("a pure program", &pure),
        ("an effectful program", &effectful),
    ] {
        let mut book = example(goal, 1);
        book.witness(21);
        let name = format!("the example, for {kind}");
        out.push(payout_vector(&name, &book, 1, "settled", &split));
    }
    let mut book = example(&g, 1);
    out.push(payout_vector(
        "the example, read up to Di's reveal",
        &book,
        1,
        "open",
        &[],
    ));
    book.witness(20);
    out.push(payout_vector(
        "the example, read up to the reveal deadline after it closes",
        &book,
        1,
        "open",
        &[],
    ));

    let mut book = example(&g, 3);
    book.witness(21);
    out.push(payout_vector(
        "holes open when their answer is revealed",
        &book,
        1,
        "settled",
        &[(CY, 1, 11), (BO, 1, 11), (DI, 7, 78)],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &g, 100, None);
    book.answer(1, 1, CY, &g, &[&h1(), &h2()]);
    book.answer(2, 2, FAY, &g, &[&h4()]);
    book.answer(4, 4, BO, &h1(), &[]);
    book.answer(7, 7, GUS, &h4(), &[]);
    book.answer(10, 10, DI, &h2(), &[]);
    book.witness(21);
    out.push(payout_vector(
        "of two answers to the goal, the one whose holes close first is paid",
        &book,
        1,
        "settled",
        &[(FAY, 2, 29), (GUS, 5, 71)],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &g, 100, None);
    book.answer(1, 1, CY, &g, &[&h1(), &h2()]);
    book.answer(2, 2, FAY, &g, &[&h4()]);
    book.answer(4, 4, BO, &h1(), &[]);
    book.answer(10, 10, DI, &h2(), &[]);
    book.witness(21);
    out.push(payout_vector(
        "an answer whose hole never closes blocks nothing",
        &book,
        1,
        "settled",
        &split,
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &g, 100, None);
    book.answer(1, 1, CY, &g, &[&h1(), &h2()]);
    book.answer(4, 4, HOLDER, &h1(), &[]);
    book.answer(10, 10, DI, &h2(), &[]);
    book.witness(21);
    out.push(payout_vector(
        "the holder's answer has no effort",
        &book,
        1,
        "settled",
        &[(CY, 1, 10), (HOLDER, 0, 0), (DI, 9, 90)],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &g, 100, None);
    book.answer(0, 0, HOLDER, &g, &[]);
    book.witness(11);
    out.push(payout_vector(
        "the holder's answer alone: the price goes back",
        &book,
        1,
        "settled",
        &[(HOLDER, 0, 0)],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &h1(), 100, None);
    let bo = book.made(BO, &h1(), &[]);
    let eve = Reveal {
        party: EVE.into(),
        ..bo.clone()
    };
    book.commit(4, &bo);
    let at = book.reveal(5, &bo);
    book.accept(at, &[]);
    book.commit(5, &eve);
    let at = book.reveal(6, &eve);
    book.accept(at, &[]);
    book.witness(16);
    out.push(payout_vector(
        "a party that copies a revealed construction is later than its author",
        &book,
        1,
        "settled",
        &[(BO, 4, 100)],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &h1(), 100, None);
    book.commit(4, &bo);
    let at = book.reveal(15, &bo);
    book.accept(at, &[]);
    book.commit(16, &eve);
    book.commit(17, &bo);
    let at = book.reveal(18, &eve);
    book.accept(at, &[]);
    let at = book.reveal(18, &bo);
    book.accept(at, &[]);
    book.witness(27);
    out.push(payout_vector(
        "a reveal after the reveal deadline voids its commit",
        &book,
        1,
        "settled",
        &[(EVE, 16, 100)],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &h1(), 100, None);
    book.commit(4, &bo);
    book.reveal(5, &bo);
    book.witness(16);
    out.push(payout_vector(
        "an answer that the checkers do not accept",
        &book,
        1,
        "open",
        &[],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &g, 100, None);
    book.answer(1, 1, BO, &h1(), &[]);
    book.answer(2, 3, CY, &g, &[&h1()]);
    book.witness(14);
    out.push(payout_vector(
        "an answer committed before its goal opened does not count",
        &book,
        1,
        "open",
        &[],
    ));
    book.answer(15, 15, BO, &h1(), &[]);
    book.witness(26);
    out.push(payout_vector(
        "the same answer, committed again once its goal is open",
        &book,
        1,
        "settled",
        &[(CY, 2, 14), (BO, 12, 86)],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &g, 100, None);
    book.answer(1, 1, CY, &g, &[&h1()]);
    book.answer(2, 2, BO, &h1(), &[&g]);
    book.answer(3, 3, DI, &g, &[]);
    book.witness(14);
    out.push(payout_vector(
        "an answer one of whose holes is a goal above it does not close",
        &book,
        1,
        "settled",
        &[(DI, 3, 100)],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &g, 98, None);
    book.answer(1, 1, CY, &g, &[&h1(), &h2()]);
    book.answer(2, 2, BO, &h1(), &[]);
    book.answer(3, 3, DI, &h2(), &[]);
    book.witness(14);
    out.push(payout_vector(
        "of equal remainders, the earlier commit is paid the unit left over",
        &book,
        1,
        "settled",
        &[(CY, 1, 25), (BO, 1, 24), (DI, 2, 49)],
    ));

    for (name, rule, paid) in [
        (
            "an answer that one of two checkers fails, under all of them",
            Rule::All(both()),
            &split[..],
        ),
        (
            "an answer that one of two checkers fails, under any of them",
            Rule::Any(both()),
            &[(CY, 1, 9), (EVE, 1, 9), (DI, 9, 82)][..],
        ),
    ] {
        let language = example_language().content_hash();
        let mut book = Book::new(10, 3);
        let offer = book.offer_by(0, &g, 100, rule);
        let log = exchange::read(&book.encodings()).unwrap();
        let exchange::Item::Bounty { posting, .. } = &log.items[offer] else {
            unreachable!()
        };
        let mut passed = BTreeMap::new();
        for (time, party, goal, holes, passes) in [
            (1, CY, &g, &[&h1(), &h2()][..], both()),
            (2, EVE, &h1(), &[][..], BTreeSet::from([kernel()])),
            (4, BO, &h1(), &[][..], both()),
            (10, DI, &h2(), &[][..], both()),
        ] {
            let reveal = book.made(party, goal, holes);
            book.commit(time, &reveal);
            let at = book.reveal(time, &reveal);
            if posting.rule(&language).is_some_and(|r| r.met(&passes)) {
                book.accept(at, holes);
            }
            let passes: Vec<String> = passes.iter().map(Hash::to_string).collect();
            passed.insert(at.to_string(), passes);
        }
        book.witness(21);
        let mut v = payout_vector(name, &book, 1, "settled", paid);
        v["language"] = json!(language.to_string());
        v["passed"] = json!(passed);
        out.push(v);
    }

    for (name, expiry, state, paid) in [
        (
            "a bounty that closes after its expiry",
            8,
            "expired",
            &[][..],
        ),
        (
            "a bounty that closes at its expiry",
            10,
            "settled",
            &split[..],
        ),
    ] {
        let mut book = Book::new(10, 3);
        book.offer(0, &g, 100, Some(expiry));
        book.answer(1, 1, CY, &g, &[&h1(), &h2()]);
        book.answer(4, 4, BO, &h1(), &[]);
        book.answer(10, 10, DI, &h2(), &[]);
        book.witness(21);
        out.push(payout_vector(name, &book, 1, state, paid));
    }
    let mut book = Book::new(10, 3);
    book.offer(0, &g, 100, Some(8));
    book.witness(18);
    out.push(payout_vector(
        "a bounty with no answer, read up to the reveal deadline after its expiry",
        &book,
        1,
        "open",
        &[],
    ));

    let mut book = Book::new(10, 3);
    book.offer(0, &h1(), 100, None);
    book.offer(3, &h1(), 40, None);
    book.answer(5, 5, BO, &h1(), &[]);
    book.witness(16);
    out.push(payout_vector(
        "one goal in two bounties: the first",
        &book,
        1,
        "settled",
        &[(BO, 5, 100)],
    ));
    out.push(payout_vector(
        "one goal in two bounties: the second",
        &book,
        2,
        "settled",
        &[(BO, 2, 40)],
    ));

    json!({
        "description": "The logs and payouts of the exchange/v1 extension. In every vector, `hex` is the encoding of an array of byte strings: the encodings of a log's entries, in order. The log's host signs with the private key of RFC 8032, Section 7.1, test 1024, its witness with that of test SHA(abc), and the requester with that of test 1. A vector of kind `log` is a log that a party reads: for a valid vector, it accepts the log, whose name is `log`, whose reveal deadline is `reveal` and whose clock is `clock`; for an invalid vector, it MUST reject the log, and `error` is `entry` if an entry does not match the rule `entry`, `terms` if the first entry has a `prev` or a body that is not terms, `chain` if a `prev` is not the hash of the entry before, `time` if a time is less than that of the entry before, and `body` if the body of a later entry is not one that the host could append. A vector of kind `payout` is a log, the position `bounty` of an offer's entry in it, and `accepted`: for each answer that is accepted, the position of its reveal, in decimal, and the content hashes of its holes. As of the log's last entry, the bounty's state is `state`: `open`, `expired`, or `settled`. A settled bounty closed at `closed`, and `payments` lists its paid answers in ascending order of `commit`, the position of each one's commit, with its `party`, its `effort`, and the `amount` it is paid in the price's unit; what the amounts leave of the price goes back to the requester. A payout vector that has `passed` also states the results: every goal in it is in the language whose content hash has the text representation `language`, and `passed` lists, for each reveal, by its position, the checkers that pass its answer by the holder's check receipts; `accepted` then has exactly the reveals whose answers the offer's rule for that language accepts.",
        "vectors": out,
    })
}
