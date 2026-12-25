#![forbid(unsafe_code)]
use crate::{
    ast::ensure,
    merkle::{blake3_domain, encode_hex_bytes},
};
use alloc::{format, string::String, vec::Vec};
use core::fmt;
pub const PCC_TEXT_DOMAIN: &str = "noble-pcc-text/v1";
pub const PCC_SSA_DOMAIN: &str = "noble-pcc-ssa/v1";
pub const MAX_PCC_SSA_BYTES: usize = 32_768;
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
fn validate_carrier_ident(raw: &str, orig: &str, kind: &str, pat: &str) -> Result<(), PccElfError> {
    let b = raw.as_bytes();
    ensure!(
        !b.is_empty()
            && b.len() <= 64
            && (b[0].is_ascii_alphabetic() || b[0] == b'_')
            && b.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_'),
        PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid {kind} `{orig}`: must match {pat}")
        )
    );
    Ok(())
}
pub fn validate_carrier_fn_name(fn_name: &str) -> Result<(), PccElfError> {
    validate_carrier_ident(fn_name, fn_name, "fn_name", "^[A-Za-z_][A-Za-z0-9_]{0,63}$")
}
pub fn validate_carrier_ssa_ident(ident: &str) -> Result<(), PccElfError> {
    validate_carrier_ident(
        ident.strip_prefix('%').ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_CARRIER_SYNTAX",
                format!("invalid SSA identifier `{ident}`: must start with `%`"),
            )
        })?,
        ident,
        "SSA identifier",
        "^%[A-Za-z_][A-Za-z0-9_]{0,63}$",
    )
}
