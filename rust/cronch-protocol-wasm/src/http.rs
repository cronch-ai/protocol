//! The HTTP transport's node descriptor.

use super::{from_js, rejection, type_error, Result};
use cronch_protocol::http::Descriptor;
use cronch_protocol::{Hash, Key};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use wasm_bindgen::prelude::*;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
/** A node descriptor's fields: its lists as sets, in any order; each key in its text form. */
export interface DescriptorData {
  endpoint: string;
  versions: bigint[];
  extensions: string[];
  languages: Hash[];
  keys: string[];
  max_message_bytes: bigint;
  /** The names of the logs that the node hosts; absent if it hosts none. */
  logs?: Hash[];
}
"#;

#[derive(Serialize, Deserialize)]
struct DescriptorData {
    endpoint: String,
    versions: BTreeSet<u64>,
    extensions: BTreeSet<String>,
    languages: BTreeSet<String>,
    keys: BTreeSet<String>,
    max_message_bytes: u64,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    logs: BTreeSet<String>,
}

/// The encoding of the descriptor `data` describes. Throws a `CronchError` unless it is a valid
/// descriptor, for example for an endpoint that is neither `https` nor `http` on a loopback
/// authority.
#[wasm_bindgen(js_name = encodeDescriptor)]
pub fn encode_descriptor(
    #[wasm_bindgen(unchecked_param_type = "DescriptorData")] data: JsValue,
) -> Result<Vec<u8>> {
    let data: DescriptorData = from_js(&data)?;
    let languages = data
        .languages
        .iter()
        .map(|h| h.parse::<Hash>().map_err(|e| type_error(&format!("{e}"))))
        .collect::<Result<_>>()?;
    let keys = data
        .keys
        .iter()
        .map(|k| {
            k.parse::<Key>()
                .map_err(|_| type_error("a key is its encoding as lowercase hexadecimal digits"))
        })
        .collect::<Result<_>>()?;
    let logs = data
        .logs
        .iter()
        .map(|h| h.parse::<Hash>().map_err(|e| type_error(&format!("{e}"))))
        .collect::<Result<_>>()?;
    let descriptor = Descriptor::new(
        data.endpoint,
        data.versions,
        data.extensions,
        languages,
        keys,
        data.max_message_bytes,
        logs,
    )
    .ok_or_else(|| rejection(cronch_protocol::Error::Invalid("not a valid descriptor")))?;
    Ok(descriptor.encode())
}

/// The fields of the descriptor `bytes` encode. Throws a `CronchError` unless the bytes are a
/// valid descriptor.
#[wasm_bindgen(js_name = decodeDescriptor, unchecked_return_type = "DescriptorData")]
pub fn decode_descriptor(bytes: &[u8]) -> Result<JsValue> {
    let d = Descriptor::decode(bytes).map_err(rejection)?;
    let data = DescriptorData {
        endpoint: d.endpoint().to_string(),
        versions: d.versions().clone(),
        extensions: d.extensions().clone(),
        languages: d.languages().iter().map(Hash::to_string).collect(),
        keys: d.keys().iter().map(Key::to_string).collect(),
        max_message_bytes: d.max_message_bytes(),
        logs: d.logs().iter().map(Hash::to_string).collect(),
    };
    let serializer =
        serde_wasm_bindgen::Serializer::new().serialize_large_number_types_as_bigints(true);
    Ok(data
        .serialize(&serializer)
        .expect("a descriptor has a JavaScript form"))
}
