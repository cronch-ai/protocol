//! Hashes (spec/core.md, Section 3): SHA-256 digests, encoded as multihashes.

use core::fmt;
use core::str::FromStr;
use sha2::{Digest, Sha256};

/// The multihash code for SHA2-256.
pub const SHA2_256: u8 = 0x12;

/// A hash's length on the wire: its code, its length and its digest.
pub const MULTIHASH_LEN: usize = 34;

/// A SHA-256 content hash. Ordered as its multihash bytes are, which is the order `context`
/// and `deps` must be in.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(feature = "tsify", tsify(type = "string"))]
pub struct Hash([u8; 32]);

impl Hash {
    /// The SHA-256 digest of `bytes`. An object's content hash is the digest of its header
    /// (`Object::header`); a call's request hash is the digest of its envelope's encoding.
    pub fn of(bytes: &[u8]) -> Hash {
        Hash(Sha256::digest(bytes).into())
    }

    pub const fn from_digest(digest: [u8; 32]) -> Hash {
        Hash(digest)
    }

    pub const fn digest(&self) -> &[u8; 32] {
        &self.0
    }

    /// The hash as a multihash: `0x12`, `0x20` and the digest.
    pub fn to_multihash(&self) -> [u8; MULTIHASH_LEN] {
        let mut out = [0u8; MULTIHASH_LEN];
        out[0] = SHA2_256;
        out[1] = 32;
        out[2..].copy_from_slice(&self.0);
        out
    }

    /// Reads a multihash, refusing any algorithm but SHA2-256 and any other length.
    pub fn from_multihash(bytes: &[u8]) -> Option<Hash> {
        match bytes {
            [SHA2_256, 32, digest @ ..] => digest.try_into().ok().map(Hash),
            _ => None,
        }
    }
}

/// The text form: `sha256:` and 64 lowercase hex digits.
impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("sha256:")?;
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseHashError;

impl fmt::Display for ParseHashError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("not a hash's text form: `sha256:` and 64 lowercase hex digits")
    }
}

/// Reads the text form. Only lowercase hex is accepted, so a hash has one text form too.
impl FromStr for Hash {
    type Err = ParseHashError;

    fn from_str(s: &str) -> Result<Hash, ParseHashError> {
        let hex = s.strip_prefix("sha256:").ok_or(ParseHashError)?.as_bytes();
        if hex.len() != 64 {
            return Err(ParseHashError);
        }
        let (pairs, _) = hex.as_chunks::<2>();
        let mut digest = [0u8; 32];
        for (byte, [hi, lo]) in digest.iter_mut().zip(pairs) {
            *byte = (nibble(*hi)? << 4) | nibble(*lo)?;
        }
        Ok(Hash(digest))
    }
}

fn nibble(c: u8) -> Result<u8, ParseHashError> {
    match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        _ => Err(ParseHashError),
    }
}
