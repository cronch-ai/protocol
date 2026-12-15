// Usage: signer <ed|ml> pub        -> hex public key
//        signer <ed|ml> sign <hex> -> hex signature of the message
use cronch_protocol::signed::{public_key, sign_bytes, PerAlgorithm, SecretKey};
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ed = a[1] == "ed";
    let sk: SecretKey = if ed { PerAlgorithm::new(Some([1u8; 32]), None) } else { PerAlgorithm::new(None, Some([2u8; 32])) }.unwrap();
    match a[2].as_str() {
        "pub" => { let k = public_key(&sk); println!("{}", if ed { hex::encode(k.ed25519().unwrap()) } else { hex::encode(k.ml_dsa_65().unwrap()) }) }
        _ => { let s = sign_bytes(&sk, &hex::decode(&a[3]).unwrap()).unwrap(); println!("{}", if ed { hex::encode(s.ed25519().unwrap()) } else { hex::encode(s.ml_dsa_65().unwrap()) }) }
    }
}
