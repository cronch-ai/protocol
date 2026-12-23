use super::{
    b, carrying, complete, envelope_fields, example_goal, hex, m, mh, named, nonce, respond, t, u,
    Json,
};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::jobs::{self, JobCall, JobId, JobResult, Status};
use cronch_protocol::Reason;
use cronch_protocol::{Call, Envelope, Failure, Object, Outcome, Payload, Solve};
use serde_json::json;

fn failure(reason: Reason, detail: Option<&[u8]>) -> Failure {
    Failure {
        reason,
        detail: detail.map(<[u8]>::to_vec),
    }
}

pub fn vectors() -> Json {
    let id = JobId::new((0xa0u8..0xb0).collect()).unwrap();
    let solve = jobs::solve_accepting_job(nonce(), example_goal());
    let plain_solve = Envelope::new(
        nonce(),
        Payload::Call(Call::Solve(Solve::new(example_goal()))),
    );
    let call = |c: JobCall| Envelope::new(nonce(), Payload::Call(c.to_call()));
    let poll = call(JobCall::Poll(id.clone()));
    let cancel = call(JobCall::Cancel(id.clone()));
    let head = complete();
    let head_hash = head.content_hash();
    let status = |s: Status| JobResult::Status(s).to_outcome();
    let job = JobResult::Job(id.clone()).to_outcome();
    let valid = vec![
        ("a solve that will accept a job", solve.clone()),
        (
            "a job, in answer",
            respond(solve.request_hash(), job.clone()),
        ),
        (
            "a job with a 64-byte identifier",
            respond(
                solve.request_hash(),
                JobResult::Job(JobId::new(vec![7; 64]).unwrap()).to_outcome(),
            ),
        ),
        ("a poll", poll.clone()),
        ("a cancel", cancel.clone()),
        (
            "running, without a head",
            respond(poll.request_hash(), status(Status::Running(None))),
        ),
        (
            "running, with a head",
            respond(
                poll.request_hash(),
                status(Status::Running(Some(head_hash))),
            ),
        ),
        (
            "done, with a head",
            respond(cancel.request_hash(), status(Status::Finished(head_hash))),
        ),
        (
            "done, with a failure",
            respond(
                poll.request_hash(),
                status(Status::Failed(failure(Reason::Unsolved, None))),
            ),
        ),
        (
            "done, with an extension failure and its detail",
            respond(
                poll.request_hash(),
                status(Status::Failed(failure(
                    Reason::Extension("deadline/v1:expired".into()),
                    Some(b"after 60000 ms"),
                ))),
            ),
        ),
        (
            "an unknown job",
            respond(poll.request_hash(), Outcome::Failure(jobs::unknown_job())),
        ),
    ];

    let response = |result: Value| {
        m(envelope_fields(m(vec![
            ("type", t("response")),
            ("request", mh(&named("a poll"))),
            ("result", result),
        ])))
    };
    let status_map = |entries: Vec<(&str, Value)>| {
        let mut all = vec![("type", t(jobs::STATUS))];
        all.extend(entries);
        response(m(all))
    };
    let core_failure = || m(vec![("type", t("failure")), ("reason", t("unsolved"))]);
    let poll_map = |entries: Vec<(&str, Value)>| m(envelope_fields(m(entries)));
    let invalid_data: Vec<(&str, Vec<u8>)> = vec![
        (
            "jobs/v1 data with a key",
            cbor::encode(&m(vec![("grace_ms", u(1000))])),
        ),
        (
            "jobs/v1 data that is an array",
            cbor::encode(&Value::Array(vec![])),
        ),
        ("empty jobs/v1 data", vec![]),
    ];
    let invalid: Vec<(&str, Value)> = vec![
        (
            "a job with a 15-byte identifier",
            response(m(vec![("type", t(jobs::JOB)), ("id", b(&[1; 15]))])),
        ),
        (
            "a job with a 65-byte identifier",
            response(m(vec![("type", t(jobs::JOB)), ("id", b(&[1; 65]))])),
        ),
        (
            "a job without an identifier",
            response(m(vec![("type", t(jobs::JOB))])),
        ),
        (
            "a poll without a job",
            poll_map(vec![("type", t(jobs::POLL))]),
        ),
        (
            "a poll whose job is text",
            poll_map(vec![
                ("type", t(jobs::POLL)),
                ("job", t("job-1234567890abcdef")),
            ]),
        ),
        (
            "a cancel with an undefined key",
            poll_map(vec![
                ("type", t(jobs::CANCEL)),
                ("job", b(id.as_bytes())),
                ("reason", t("done")),
            ]),
        ),
        (
            "a jobs/v1 call that this document does not define",
            poll_map(vec![
                ("type", t("jobs/v1:resume")),
                ("job", b(id.as_bytes())),
            ]),
        ),
        (
            "running, with a failure",
            status_map(vec![("state", t("running")), ("failure", core_failure())]),
        ),
        (
            "done, with neither head nor failure",
            status_map(vec![("state", t("done"))]),
        ),
        (
            "done, with both head and failure",
            status_map(vec![
                ("state", t("done")),
                ("head", mh(&head_hash)),
                ("failure", core_failure()),
            ]),
        ),
        (
            "a state that this document does not define",
            status_map(vec![("state", t("failed")), ("head", mh(&head_hash))]),
        ),
        (
            "a failure that is not a failure",
            status_map(vec![
                ("state", t("done")),
                (
                    "failure",
                    cbor::decode(&Object::Goal(example_goal()).encode()).unwrap(),
                ),
            ]),
        ),
        (
            "a head that is a construction, not its hash",
            status_map(vec![
                ("state", t("done")),
                (
                    "head",
                    cbor::decode(&Object::Construction(head.clone()).encode()).unwrap(),
                ),
            ]),
        ),
        (
            "an unknown job, with a detail",
            response(m(vec![
                ("type", t("failure")),
                ("reason", t(jobs::UNKNOWN_JOB)),
                ("detail", b(b"expired")),
            ])),
        ),
    ];

    let exchanges: Vec<(&str, &Envelope, Envelope, bool)> = vec![
        (
            "a job, for a solve that will accept one",
            &solve,
            respond(solve.request_hash(), job.clone()),
            true,
        ),
        (
            "a construction, for a solve that will accept a job",
            &solve,
            respond(
                solve.request_hash(),
                Outcome::Object(Object::Construction(head.clone())),
            ),
            true,
        ),
        (
            "a job, for a solve that will not accept one",
            &plain_solve,
            respond(plain_solve.request_hash(), job.clone()),
            false,
        ),
        (
            "a status, for a poll",
            &poll,
            respond(poll.request_hash(), status(Status::Running(None))),
            true,
        ),
        (
            "a status, for a solve",
            &solve,
            respond(solve.request_hash(), status(Status::Running(None))),
            false,
        ),
        (
            "a job, for a poll",
            &poll,
            respond(poll.request_hash(), job),
            false,
        ),
        (
            "a construction, for a cancel",
            &cancel,
            respond(
                cancel.request_hash(),
                Outcome::Object(Object::Construction(head)),
            ),
            false,
        ),
    ];

    let mut out = Vec::new();
    for (name, envelope) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(decoded, envelope, "{name}");
        jobs::check(&decoded).unwrap();
        out.push(json!({
            "name": name,
            "kind": "message",
            "hex": hex(&bytes),
            "valid": true,
            "request_hash": envelope.request_hash().to_string(),
        }));
    }
    let invalid = invalid
        .into_iter()
        .map(|(name, value)| (name, cbor::encode(&value)))
        .chain(
            invalid_data
                .into_iter()
                .map(|(name, data)| (name, carrying(jobs::NAMESPACE, data).encode())),
        );
    for (name, bytes) in invalid {
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(jobs::check(&decoded).is_err(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "message", "hex": hex(&bytes), "valid": false, "error": "invalid",
        }));
    }
    for (name, request, response, valid) in exchanges {
        let Payload::Response(r) = &response.payload else {
            unreachable!()
        };
        let got = jobs::accept(request, r);
        assert_eq!(got.is_ok(), valid, "{name}: {got:?}");
        let mut v = json!({
            "name": name,
            "kind": "exchange",
            "request": hex(&request.encode()),
            "hex": hex(&response.encode()),
            "valid": valid,
        });
        if !valid {
            v["error"] = json!("mismatch");
        }
        out.push(v);
    }
    json!({
        "description": "The jobs/v1 extension. Every vector is a valid envelope under the core. A vector of kind `message` carries jobs/v1 data, or is a call or result of the extension: for a valid vector, it decodes, re-encodes to the same bytes, and has the request hash `request_hash`; for an invalid vector, a receiver that implements the extension MUST discard the message, and `error` is `invalid`. A vector of kind `exchange` is a response, in `hex`, to the call in `request`: for a valid vector, the requester accepts it; for an invalid vector, the requester MUST discard it, and `error` is `mismatch`.",
        "vectors": out,
    })
}
