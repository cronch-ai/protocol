use core::fmt;

/// Why bytes are not a message or object of the protocol, or not one to act on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// Not one item of the CBOR profile, in its one encoding (spec/core.md, Section 2).
    NotCanonical,
    /// An envelope of a protocol version this implementation does not implement.
    UnsupportedVersion(u64),
    /// A map without a key its kind requires.
    Missing(&'static str),
    /// An item of the profile that is not the message or object expected here.
    Invalid(&'static str),
    /// A `signed/v1` signature that does not verify (spec/signed-v1.md, Section 5).
    BadSignature,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::NotCanonical => f.write_str("not one canonical item of the CBOR profile"),
            Error::UnsupportedVersion(v) => write!(f, "protocol version {v} isn't supported"),
            Error::Missing(key) => write!(f, "a map without its `{key}`"),
            Error::Invalid(why) => f.write_str(why),
            Error::BadSignature => f.write_str("a signature that doesn't verify"),
        }
    }
}

impl core::error::Error for Error {}
