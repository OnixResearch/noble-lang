#![forbid(unsafe_code)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::{
    ast::concat_strs,
    merkle::{blake3_domain, encode_hex_bytes},
};
use alloc::{string::String, vec::Vec};
use core::fmt;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_TEXT_DOMAIN: &'static str = "noble-pcc-text/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_SSA_DOMAIN: &'static str = "noble-pcc-ssa/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_PCC_SSA_BYTES: usize = 32_768;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PccElfError {
    pub code: String,
    pub message: String,
    pub lean_ms: Option<u64>,
    pub axioms: Vec<String>,
    pub lean_output: Option<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PccElfError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            lean_ms: None,
            axioms: Vec::new(),
            lean_output: None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn with_lean_details(
        self,
        lean_ms: u64,
        axioms: Vec<String>,
        lean_output: Option<String>,
    ) -> Self {
        Self {
            code: self.code,
            message: self.message,
            lean_ms: Some(lean_ms),
            axioms,
            lean_output,
        }
    }
}
impl fmt::Display for PccElfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}
impl core::error::Error for PccElfError {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn bytes_to_hex(bytes: &[u8]) -> String {
    encode_hex_bytes(bytes)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_pcc_text_bytes(text_bytes: &[u8]) -> String {
    blake3_domain(PCC_TEXT_DOMAIN, text_bytes)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_pcc_ssa_source(ssa_source: &str) -> String {
    blake3_domain(PCC_SSA_DOMAIN, ssa_source.as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_ident_start(c: u8) -> bool {
    (0x41u8 <= c && c <= 0x5au8) || (0x61u8 <= c && c <= 0x7au8) || c == 0x5fu8
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_ident_cont(c: u8) -> bool {
    is_ident_start(c) || (0x30u8 <= c && c <= 0x39u8)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn validate_carrier_ident_bytes(
    b: &[u8],
    orig: &str,
    kind: &str,
    pat: &str,
) -> Result<(), PccElfError> {
    if b.is_empty() || b.len() > 64 || !is_ident_start(b[0]) {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            concat_strs(&["invalid ", kind, " `", orig, "`: must match ", pat]),
        ));
    }
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= b@.len(), decreases b@.len() - i)
    )]
    while i < b.len() {
        if !is_ident_cont(b[i]) {
            return Err(PccElfError::new(
                "E_PCC_INVALID_CARRIER_SYNTAX",
                concat_strs(&["invalid ", kind, " `", orig, "`: must match ", pat]),
            ));
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_carrier_fn_name(fn_name: &str) -> Result<(), PccElfError> {
    validate_carrier_ident_bytes(
        fn_name.as_bytes(),
        fn_name,
        "fn_name",
        "^[A-Za-z_][A-Za-z0-9_]{0,63}$",
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_carrier_ssa_ident(ident: &str) -> Result<(), PccElfError> {
    let b = ident.as_bytes();
    if b.is_empty() || b[0] != 0x25u8 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            concat_strs(&["invalid SSA identifier `", ident, "`: must start with `%`"]),
        ));
    }
    validate_carrier_ident_bytes(
        &b[1..b.len()],
        ident,
        "SSA identifier",
        "^%[A-Za-z_][A-Za-z0-9_]{0,63}$",
    )
}
