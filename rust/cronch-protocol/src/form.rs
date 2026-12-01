//! Forms (spec/core.md, "Forms"): a `spec`, `term` or `body` is its language's text, or a typed
//! form, one item of the CBOR profile that is a map naming its form in `"type"`.

use crate::cbor::{self, Value};
use crate::error::Error;
use alloc::string::String;

#[derive(Debug, PartialEq, Eq)]
pub enum Form {
    Text,
    Typed { name: String, value: Value },
}

/// The bytes that begin a CBOR map: https://www.rfc-editor.org/rfc/rfc8949#section-3.1
pub fn begins_typed(bytes: &[u8]) -> bool {
    matches!(bytes.first(), Some(0xa0..=0xbf))
}

pub fn form(bytes: &[u8]) -> Result<Form, Error> {
    if !begins_typed(bytes) {
        return Ok(Form::Text);
    }
    let value = cbor::decode(bytes).ok_or(Error::NotCanonical)?;
    let Value::Map(entries) = &value else {
        return Err(Error::NotCanonical);
    };
    let name = match entries.iter().find(|(k, _)| k == b"type") {
        Some((_, Value::Text(t))) => {
            String::from_utf8(t.clone()).map_err(|_| Error::NotCanonical)?
        }
        Some(_) => return Err(Error::Invalid("a typed form whose `type` isn't text")),
        None => return Err(Error::Missing("type")),
    };
    Ok(Form::Typed { name, value })
}
