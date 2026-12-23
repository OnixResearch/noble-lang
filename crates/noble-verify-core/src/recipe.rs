#![forbid(unsafe_code)]
//! Minimal `#![no_std]` + `alloc` caller-import compatibility check (`noble-verify-core::recipe`).
//!
//! The full `NobleRecipeV1` derivation/alpha-rename/early-cutoff engine lives out-of-TCB
//! in `noble-verify-ext::recipe`; `noble-verify-core` retains ONLY the minimal
//! [`RecipeLayerIdentity`] and [`verify_caller_import_compatibility`] check required by
//! `.npkg` v3 upgrade validation.

use alloc::{format, string::String};
use core::fmt;

/// Denial code: invalid lowercase 64-hex BLAKE3 digest.
pub const E_RECIPE_INVALID_DIGEST: &str = "E_RECIPE_INVALID_DIGEST";
/// Denial code: caller expects a stale `contract_id` incompatible with updated callee.
pub const E_RECIPE_STALE_CALLER_CONTRACT: &str = "E_RECIPE_STALE_CALLER_CONTRACT";

/// Fail-closed error returned by recipe identity and caller-import compatibility APIs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecipeError {
    pub code: &'static str,
    pub message: String,
}

impl RecipeError {
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for RecipeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for RecipeError {}

/// Strict lowercase 64-hex BLAKE3 digest validator (`[0-9a-f]{64}`).
pub fn validate_blake3_hex64(value: &str, field_name: &str) -> Result<(), RecipeError> {
    if value.len() != 64 {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_DIGEST,
            format!(
                "field `{field_name}` must be exactly 64 lowercase hex chars, got {}",
                value.len()
            ),
        ));
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_DIGEST,
            format!("field `{field_name}` contains non-lowercase-hex character"),
        ));
    }
    Ok(())
}

/// Typed 4-layer semantic identity projection for early-cutoff & caller-import compatibility.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecipeLayerIdentity {
    pub canonical_ssa_blake3: String,
    pub contract_id: String,
    pub abi_id: String,
}

impl RecipeLayerIdentity {
    pub fn new(
        canonical_ssa_blake3: impl Into<String>,
        contract_id: impl Into<String>,
        abi_id: impl Into<String>,
    ) -> Result<Self, RecipeError> {
        let id = Self {
            canonical_ssa_blake3: canonical_ssa_blake3.into(),
            contract_id: contract_id.into(),
            abi_id: abi_id.into(),
        };
        id.validate()?;
        Ok(id)
    }

    pub fn validate(&self) -> Result<(), RecipeError> {
        let Self {
            canonical_ssa_blake3,
            contract_id,
            abi_id,
        } = self;
        validate_blake3_hex64(canonical_ssa_blake3, "canonical_ssa_blake3")?;
        validate_blake3_hex64(contract_id, "contract_id")?;
        validate_blake3_hex64(abi_id, "abi_id")?;
        Ok(())
    }
}

/// Verify that a caller's pinned `caller_expected_contract_id` is still compatible with
/// `new_callee.contract_id`.
pub fn verify_caller_import_compatibility(
    caller_expected_contract_id: &str,
    new_callee: &RecipeLayerIdentity,
) -> Result<(), RecipeError> {
    validate_blake3_hex64(caller_expected_contract_id, "caller_expected_contract_id")?;
    new_callee.validate()?;
    if caller_expected_contract_id != new_callee.contract_id {
        return Err(RecipeError::new(
            E_RECIPE_STALE_CALLER_CONTRACT,
            format!(
                "stale caller contract_id `{caller_expected_contract_id}` disagrees with updated callee contract_id `{}`",
                new_callee.contract_id
            ),
        ));
    }
    Ok(())
}
