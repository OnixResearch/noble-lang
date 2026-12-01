#![forbid(unsafe_code)]

use std::fmt;

use serde::{Deserialize, Serialize};

/// Structured fail-closed error carrying an exact machine-checkable error code (`E_CALL_*`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallError {
    pub code: String,
    pub message: String,
}

impl CallError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }
}

impl fmt::Display for CallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for CallError {}

/// Compute domain-separated BLAKE3 hex digest: `BLAKE3(domain || 0x00 || data)`.
pub fn blake3_domain(domain: &str, data: &[u8]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(b"\0");
    h.update(data);
    h.finalize().to_hex().to_string()
}

/// Canonical PCC `.text` byte domain (identical to `pcc_elf::PCC_TEXT_DOMAIN`).
pub const PCC_TEXT_DOMAIN: &str = "noble-pcc-text/v1";

/// Canonical PCC `.nssa` source domain (identical to `pcc_elf::PCC_SSA_DOMAIN`).
pub const PCC_SSA_DOMAIN: &str = "noble-pcc-ssa/v1";

/// Canonical Unison-style alpha-normalized scalar-call IR Merkle hash domain.
pub const NSSA1_CALL_MERKLE_DOMAIN: &str = "noble-nssa1-call-merkle/v1";

/// Compute domain-separated BLAKE3 of exact machine `.text` bytes.
pub fn hash_pcc_text_bytes(text_bytes: &[u8]) -> String {
    blake3_domain(PCC_TEXT_DOMAIN, text_bytes)
}

/// Compute domain-separated BLAKE3 of `.nssa` source text.
pub fn hash_pcc_ssa_source(ssa_source: &str) -> String {
    blake3_domain(PCC_SSA_DOMAIN, ssa_source.as_bytes())
}

/// Encode bytes as lowercase hex string.
pub fn bytes_to_hex(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decode a lowercase/uppercase hex string into exact bytes.
pub fn hex_to_bytes(hex: &str) -> Result<Vec<u8>, CallError> {
    let s = hex.trim();
    if !s.len().is_multiple_of(2) {
        return Err(CallError::new(
            "E_CALL_HEX_DECODE",
            format!("odd hex string length {}", s.len()),
        ));
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for chunk in bytes.chunks_exact(2) {
        let hi = decode_nibble(chunk[0])?;
        let lo = decode_nibble(chunk[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn decode_nibble(b: u8) -> Result<u8, CallError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(CallError::new(
            "E_CALL_HEX_DECODE",
            format!("invalid hex byte 0x{b:02x}"),
        )),
    }
}
