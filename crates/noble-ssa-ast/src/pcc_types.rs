#![forbid(unsafe_code)]
//! Minimal shared PCC error, hex, domain-hashing, and carrier identifier validation primitives.
//!
//! Zero `serde` / `serde_json` / codegen dependencies (single external dependency: `blake3`).

use alloc::{format, string::String, vec::Vec};
use core::fmt;
use crate::merkle::{blake3_domain, encode_hex_bytes};

pub const PCC_TEXT_DOMAIN: &str = "noble-pcc-text/v1";
pub const PCC_SSA_DOMAIN: &str = "noble-pcc-ssa/v1";
pub const MAX_PCC_SSA_BYTES: usize = 32_768;

/// Structured fail-closed PCC / ELF verification error shared across `noble-pcc`,
/// `noble-witness-check`, `noble-ssa`, and legacy/compiler crates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PccElfError {
    pub code: String,
    pub message: String,
    pub lean_ms: Option<u64>,
    pub axioms: Vec<String>,
    pub lean_output: Option<String>,
}

impl PccElfError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            lean_ms: None,
            axioms: Vec::new(),
            lean_output: None,
        }
    }

    pub fn with_lean_details(
        mut self,
        lean_ms: u64,
        axioms: Vec<String>,
        lean_output: Option<String>,
    ) -> Self {
        self.lean_ms = Some(lean_ms);
        self.axioms = axioms;
        self.lean_output = lean_output;
        self
    }
}

impl fmt::Display for PccElfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for PccElfError {}

pub fn bytes_to_hex(bytes: &[u8]) -> String {
    encode_hex_bytes(bytes)
}

pub fn hash_pcc_text_bytes(text_bytes: &[u8]) -> String {
    blake3_domain(PCC_TEXT_DOMAIN, text_bytes)
}

pub fn hash_pcc_ssa_source(ssa_source: &str) -> String {
    blake3_domain(PCC_SSA_DOMAIN, ssa_source.as_bytes())
}

/// Validates strict carrier grammar for function names (`^[A-Za-z_][A-Za-z0-9_]{0,63}$`).
pub fn validate_carrier_fn_name(fn_name: &str) -> Result<(), PccElfError> {
    let bytes = fn_name.as_bytes();
    if bytes.is_empty() || bytes.len() > 64 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!(
                "invalid fn_name `{fn_name}`: length {} must be in 1..=64",
                bytes.len()
            ),
        ));
    }
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid fn_name `{fn_name}`: must match ^[A-Za-z_][A-Za-z0-9_]{{0,63}}$"),
        ));
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid fn_name `{fn_name}`: must match ^[A-Za-z_][A-Za-z0-9_]{{0,63}}$"),
        ));
    }
    Ok(())
}

/// Validates strict carrier grammar for SSA identifiers (`^%[A-Za-z_][A-Za-z0-9_]{0,63}$`).
pub fn validate_carrier_ssa_ident(ident: &str) -> Result<(), PccElfError> {
    let Some(rest) = ident.strip_prefix('%') else {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid SSA identifier `{ident}`: must start with `%`"),
        ));
    };
    let bytes = rest.as_bytes();
    if bytes.is_empty() || bytes.len() > 64 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!(
                "invalid SSA identifier `{ident}`: name length {} must be in 1..=64",
                bytes.len()
            ),
        ));
    }
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        || !bytes
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid SSA identifier `{ident}`: must match ^%[A-Za-z_][A-Za-z0-9_]{{0,63}}$"),
        ));
    }
    Ok(())
}
