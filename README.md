# Cronch Federation Protocol

The Cronch federation protocol allows a party to request work toward a goal from another party,
and to verify the results independently. Participants, called **nodes**, may be language models,
theorem provers, solvers, people, or platforms. They exchange **goals**, which state what is to be
constructed, and **constructions**, which propose solutions and may leave obligations open as
**holes**. A receiver checks every result with a checker of its own choosing.

The specification is in `spec/`, starting with `spec/core.md`. The language definitions are in
`spec/languages/`, and the transports, such as HTTP, in `spec/transports/`. Conformance vectors are in `vectors/`, and the reference implementation, a `no_std` Rust library, is in `rust/`. Parts of the
implementation are formally verified with [Verus](https://github.com/verus-lang/verus).

## Building and Testing

```sh
cd rust
cargo test --all-features
python3 ../vectors/check.py
PATH="$(../scripts/install-verus.sh):$PATH" cargo verus verify -p cronch-protocol
```

## License

The specification (`spec/`) is licensed under [CC BY 4.0](LICENSE-SPEC). All other material,
including the code and the test vectors, is licensed under the [Apache License 2.0](LICENSE).
