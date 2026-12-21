import cronch_protocol
import cronch_protocol/cbor.{Array, Bytes, Link, Map, Text, Uint}
import cronch_protocol/hash
import cronch_protocol/signed.{Signatures}
import gleam/bit_array
import gleam/list
import gleam/option.{None, Some}
import gleeunit

pub fn main() -> Nil {
  gleeunit.main()
}

fn unhex(text: String) -> BitArray {
  let assert Ok(bytes) = bit_array.base16_decode(text)
  bytes
}

@external(javascript, "./test_ffi.mts", "gleam_toml_version")
fn gleam_toml_version() -> String

@external(javascript, "./test_ffi.mts", "compiled_wasm")
fn compiled_wasm() -> cronch_protocol.Wasm

// Under Node the WebAssembly loads on first use. The bindings are released with the package, so
// a version bump that misses gleam.toml fails here.
pub fn version_test() {
  assert cronch_protocol.version() == gleam_toml_version()
}

// Loading the module again, as a Worker passes it, does nothing but name the release.
pub fn load_test() {
  assert cronch_protocol.load(compiled_wasm()) == Ok(gleam_toml_version())
}

// Hashes ---------------------------------------------------------------------------------------

// `a0` is the empty map; its SHA-256 is c19a797f...56a0.
pub fn hash_of_empty_map_test() {
  let h = hash.of(<<0xa0>>)
  assert hash.to_string(h)
    == "bafyreigbtj4x7ip5legnfznufuopl4sg4knzc2cof6duas4b3q2fy6swua"
  assert hash.digest(h)
    == unhex("C19A797FA1FD590CD2E5B42D1CF5F246E29B91684E2F87404B81DC345C7A56A0")
  assert hash.from_digest(hash.digest(h)) == Ok(h)
  assert hash.parse(hash.to_string(h)) == Ok(h)
}

pub fn hash_has_one_text_form_test() {
  let text = "bafyreigbtj4x7ip5legnfznufuopl4sg4knzc2cof6duas4b3q2fy6swua"
  // Uppercase, the `raw` codec (bafkrei: the same digest under codec 55), and a short text.
  assert hash.parse(
      "B" <> "AFYREIGBTJ4X7IP5LEGNFZNUFUOPL4SG4KNZC2COF6DUAS4B3Q2FY6SWUA",
    )
    == Error(Nil)
  assert hash.parse(
      "bafkreigbtj4x7ip5legnfznufuopl4sg4knzc2cof6duas4b3q2fy6swua",
    )
    == Error(Nil)
  assert hash.parse("bafyrei") == Error(Nil)
  assert hash.from_digest(<<0:size(248)>>) == Error(Nil)
  let assert Ok(_) = hash.parse(text)
}

// CBOR ------------------------------------------------------------------------------------------

// {"b": 1, "aa": 2, "a": 3} encodes as {"a": 3, "b": 1, "aa": 2}: keys by their encodings.
pub fn encode_sorts_keys_test() {
  let value = Map([#("b", Uint(1)), #("aa", Uint(2)), #("a", Uint(3))])
  let bytes = unhex("A3616103616201626161" <> "02")
  assert cbor.encode(value) == Ok(bytes)
  assert cbor.decode(bytes)
    == Ok(Map([#("a", Uint(3)), #("b", Uint(1)), #("aa", Uint(2))]))
}

pub fn values_round_trip_test() {
  let value =
    Map([
      #("to", Link(hash.of(<<"abc":utf8>>))),
      #("xs", Array([Bytes(<<1, 2>>), Text("é"), Uint(1000)])),
    ])
  let assert Ok(bytes) = cbor.encode(value)
  assert cbor.decode(bytes) == Ok(value)
  assert cbor.field(value, "xs")
    == Ok(Array([Bytes(<<1, 2>>), Text("é"), Uint(1000)]))
  assert cbor.field(value, "nope") == Error(Nil)
}

pub fn encode_refuses_what_the_profile_lacks_test() {
  let assert Error(_) = cbor.encode(Uint(-1))
  let assert Error(_) = cbor.encode(Map([#("a", Uint(1)), #("a", Uint(2))]))
  let deep = list.fold(list.repeat(Nil, 17), Uint(0), fn(v, _) { Array([v]) })
  let assert Error(_) = cbor.encode(deep)
}

pub fn decode_refuses_what_a_js_int_cannot_hold_test() {
  // 2^53 - 1 decodes; 2^53 is refused, not rounded.
  assert cbor.decode(unhex("1B001FFFFFFFFFFFFF"))
    == Ok(Uint(9_007_199_254_740_991))
  assert cbor.decode(unhex("1B0020000000000000")) == Error(Nil)
}

@external(javascript, "./test_ffi.mts", "cbor_vectors")
fn cbor_vectors() -> List(#(String, BitArray, Bool, Bool))

// Every vector: a valid one decodes and re-encodes to its bytes (unless it holds an integer past
// 2^53 - 1, which decodes to an error), an invalid one decodes to an error.
pub fn cbor_vectors_test() {
  // `cbor_vectors` calls the package itself, so it needs the WebAssembly loaded first.
  let _ = cronch_protocol.version()
  let vectors = cbor_vectors()
  assert vectors != []
  list.each(vectors, fn(v) {
    let #(name, bytes, valid, big) = v
    let got = case cbor.decode(bytes) {
      Ok(value) -> cbor.encode(value) == Ok(bytes)
      Error(Nil) -> False
    }
    assert #(name, got) == #(name, valid && !big)
  })
}

// signed/v1 -------------------------------------------------------------------------------------

// RFC 8032, Section 7.1, test 1: the public key d75a98...511a and its signature of the empty
// message. The key's text form is the hex of {"Ed25519": h'd75a98...'}.
const key =
  "a167456432353531395820d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

const rfc8032_signature =
  "E5564300C360AC729086E2CC806E828A84877F1EB8E5D974D873E065224901555FB8821590A33BACC61E39701CF9B46BD25BF5F0595BBE24655141438E7A100B"

pub fn verify_test() {
  let signatures =
    Signatures(ed25519: Some(unhex(rfc8032_signature)), ml_dsa_65: None)
  assert signed.verify(key, <<>>, signatures) == Ok(True)
  assert signed.verify(key, <<0>>, signatures) == Ok(False)
  assert signed.verify(key, <<>>, Signatures(None, None)) == Ok(False)
  let assert Error(_) = signed.verify("A1", <<>>, signatures)
  let assert Error(_) =
    signed.verify(key, <<>>, Signatures(Some(<<1, 2, 3>>), None))
}
