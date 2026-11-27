use cronch_protocol::cbor::{decode, encode, Value};

#[test]
fn smoke() {
    assert_eq!(decode(&[0x17]), Some(Value::Uint(23)));
    assert_eq!(decode(&[0x18, 0x17]), None); // not shortest
    assert_eq!(decode(&[0x18, 0x18]), Some(Value::Uint(24)));
    assert_eq!(decode(&[0x1b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]), Some(Value::Uint(u64::MAX)));
    assert_eq!(decode(&[0x63, b'a', b'b', b'c']), Some(Value::Text(b"abc".to_vec())));
    assert_eq!(decode(&[0x62, 0xc0, 0x80]), None); // overlong UTF-8
    assert_eq!(decode(&[0xa2, 0x61, b'b', 0x01, 0x61, b'a', 0x02]), None); // unsorted keys
    let m = Value::Map(vec![(b"a".to_vec(), Value::Uint(2)), (b"bb".to_vec(), Value::Array(vec![]))]);
    let bytes = encode(&m);
    assert_eq!(bytes, vec![0xa2, 0x61, b'a', 0x02, 0x62, b'b', b'b', 0x80]);
    assert_eq!(decode(&bytes), Some(m));
    let mut deep = vec![0x81u8; 17];
    deep.push(0x00);
    assert_eq!(decode(&deep), None);
    assert!(decode(&deep[1..]).is_some());
}
