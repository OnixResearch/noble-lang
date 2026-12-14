#![forbid(unsafe_code)]
//! Sealed structured checker-emitted execution bound (`CertifiedExecutionBound`).
//!
//! `Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`, ZERO silent scalar fallbacks.
//! A `CertifiedExecutionBound` can ONLY be minted from a live consumer-generated
//! `ReleaseReceipt` (`statement_authority == ConsumerGenerated`, `verification_depth` in
//! `{CompilationVerified, SpecVerified}`) paired with explicit closed-enum unit, accounting
//! rule, execution model, non-placeholder canonical `BoundExpr` JSON, theorem reference,
//! and non-zero 32-byte theorem digest.

use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::receipt::{OptionBStatementAuthority, ReleaseReceipt, VerificationDepth};
use serde::Serialize;

use crate::{parse_strict_json, werr, WitnessCheckError};

/// Closed resource accounting unit for [`CertifiedExecutionBound`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertifiedResourceUnit {
    InclusiveNativeInstructions,
    RegionFragments,
    SourceSteps,
    StackBytes,
}

impl CertifiedResourceUnit {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InclusiveNativeInstructions => "inclusive_native_instructions",
            Self::RegionFragments => "region_fragments",
            Self::SourceSteps => "source_steps",
            Self::StackBytes => "stack_bytes",
        }
    }
}

/// Closed accounting rule paired 1-to-1 with [`CertifiedResourceUnit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertifiedAccountingRule {
    InclusiveNativeInsnCount,
    RegionFragmentExecutions,
    SourceStepFuel,
    StaticPeakStackBytes,
}

impl CertifiedAccountingRule {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InclusiveNativeInsnCount => "inclusive_native_insn_count",
            Self::RegionFragmentExecutions => "region_fragment_executions",
            Self::SourceStepFuel => "source_step_fuel",
            Self::StaticPeakStackBytes => "static_peak_stack_bytes",
        }
    }

    pub const fn expected_unit(self) -> CertifiedResourceUnit {
        match self {
            Self::InclusiveNativeInsnCount => CertifiedResourceUnit::InclusiveNativeInstructions,
            Self::RegionFragmentExecutions => CertifiedResourceUnit::RegionFragments,
            Self::SourceStepFuel => CertifiedResourceUnit::SourceSteps,
            Self::StaticPeakStackBytes => CertifiedResourceUnit::StackBytes,
        }
    }
}

/// Closed native execution model eligible for certified execution bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertifiedExecutionModel {
    X86_64StoreWorld,
    X86_64RegAllocLinked,
    X86_64NativeAdmitted,
}

impl CertifiedExecutionModel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64StoreWorld => "x86_64_store_world",
            Self::X86_64RegAllocLinked => "x86_64_regalloc_linked",
            Self::X86_64NativeAdmitted => "x86_64_native_admitted",
        }
    }
}

/// Sealed structured execution bound emitted by `noble-witness-check` when certified
/// (`Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`).
///
/// Uncertified or diagnostic-only verification paths MUST emit `None` (`null` in JSON)
/// rather than fabricating defaults or bare scalars.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CertifiedExecutionBound {
    unit: &'static str,
    expr_json: String,
    execution_model: &'static str,
    accounting_rule: &'static str,
    theorem_ref: String,
    theorem_digest: String,
}

/// Exact inputs required to construct a [`CertifiedExecutionBound`] from a certified receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertifiedBoundSpec {
    pub unit: CertifiedResourceUnit,
    pub accounting_rule: CertifiedAccountingRule,
    pub execution_model: CertifiedExecutionModel,
    pub expr_json: String,
    pub theorem_ref: String,
    pub theorem_digest: [u8; 32],
}

impl CertifiedExecutionBound {
    /// Format a non-placeholder constant `BoundExpr` canonical JSON string (`{"op":"const","value":"<N>"}`).
    pub fn const_expr_json(steps: u64) -> Result<String, WitnessCheckError> {
        if steps == u64::MAX {
            return Err(werr(
                "E_BOUND_PLACEHOLDER_FORBIDDEN",
                "u64::MAX step-bound placeholder is forbidden in CertifiedExecutionBound",
            ));
        }
        Ok(format!("{{\"op\":\"const\",\"value\":\"{steps}\"}}"))
    }

    /// Mint a [`CertifiedExecutionBound`] strictly from a live consumer-generated [`ReleaseReceipt`].
    pub fn from_certified_receipt(
        receipt: &ReleaseReceipt,
        spec: CertifiedBoundSpec,
    ) -> Result<Self, WitnessCheckError> {
        if receipt.statement_authority() != Some(OptionBStatementAuthority::ConsumerGenerated) {
            return Err(werr(
                "E_BOUND_NOT_CONSUMER_GENERATED",
                "CertifiedExecutionBound requires statement_authority == consumer_generated",
            ));
        }
        match receipt.verification_depth() {
            VerificationDepth::CompilationVerified | VerificationDepth::SpecVerified => {}
            VerificationDepth::StatementChecked => {
                return Err(werr(
                    "E_BOUND_STATEMENT_CHECKED_ONLY",
                    "CertifiedExecutionBound cannot be minted from diagnostic statement_checked depth",
                ));
            }
        }
        Self::validate_spec(spec)
    }

    fn validate_spec(spec: CertifiedBoundSpec) -> Result<Self, WitnessCheckError> {
        let CertifiedBoundSpec {
            unit,
            accounting_rule,
            execution_model,
            expr_json,
            theorem_ref,
            theorem_digest,
        } = spec;

        if accounting_rule.expected_unit() != unit {
            return Err(werr(
                "E_BOUND_ACCOUNTING_UNIT_MISMATCH",
                format!(
                    "accounting_rule `{}` requires unit `{}`, got `{}`",
                    accounting_rule.as_str(),
                    accounting_rule.expected_unit().as_str(),
                    unit.as_str(),
                ),
            ));
        }

        let trimmed_expr = expr_json.trim();
        if trimmed_expr.is_empty() {
            return Err(werr(
                "E_BOUND_JSON_INVALID",
                "CertifiedExecutionBound expr_json must be non-empty",
            ));
        }
        let parsed_expr = parse_strict_json(
            trimmed_expr,
            "E_BOUND_JSON_INVALID",
            "E_BOUND_JSON_INVALID",
            "certified bound expr_json",
        )?;
        let Some(op) = parsed_expr.get("op").and_then(serde_json::Value::as_str) else {
            return Err(werr(
                "E_BOUND_JSON_INVALID",
                "CertifiedExecutionBound expr_json missing string `op`",
            ));
        };
        if op.trim().is_empty() {
            return Err(werr(
                "E_BOUND_JSON_INVALID",
                "CertifiedExecutionBound expr_json `op` must be non-empty",
            ));
        }
        if contains_u64_max_sentinel(&parsed_expr) {
            return Err(werr(
                "E_BOUND_PLACEHOLDER_FORBIDDEN",
                "CertifiedExecutionBound expr_json contains forbidden u64::MAX placeholder",
            ));
        }

        let trimmed_ref = theorem_ref.trim();
        if trimmed_ref.is_empty() {
            return Err(werr(
                "E_BOUND_MISSING_THEOREM_REF",
                "CertifiedExecutionBound theorem_ref must be non-empty",
            ));
        }
        if theorem_digest == [0u8; 32] {
            return Err(werr(
                "E_BOUND_ZERO_THEOREM_DIGEST",
                "CertifiedExecutionBound theorem_digest must be non-zero",
            ));
        }

        Ok(Self {
            unit: unit.as_str(),
            expr_json: trimmed_expr.to_string(),
            execution_model: execution_model.as_str(),
            accounting_rule: accounting_rule.as_str(),
            theorem_ref: trimmed_ref.to_string(),
            theorem_digest: encode_hex(&theorem_digest),
        })
    }

    pub const fn unit(&self) -> &'static str { self.unit }
    pub fn expr_json(&self) -> &str { &self.expr_json }
    pub const fn execution_model(&self) -> &'static str { self.execution_model }
    pub const fn accounting_rule(&self) -> &'static str { self.accounting_rule }
    pub fn theorem_ref(&self) -> &str { &self.theorem_ref }
    pub fn theorem_digest(&self) -> &str { &self.theorem_digest }
}

fn contains_u64_max_sentinel(val: &serde_json::Value) -> bool {
    const MAX_DECIMAL: &str = "18446744073709551615";
    match val {
        serde_json::Value::Number(n) => n.as_u64() == Some(u64::MAX),
        serde_json::Value::String(s) => s.trim() == MAX_DECIMAL,
        serde_json::Value::Array(items) => items.iter().any(contains_u64_max_sentinel),
        serde_json::Value::Object(map) => map.values().any(contains_u64_max_sentinel),
        serde_json::Value::Null | serde_json::Value::Bool(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn const_expr_json_formats_canonical_and_rejects_u64_max() {
        assert_eq!(
            CertifiedExecutionBound::const_expr_json(64).expect("valid const bound"),
            r#"{"op":"const","value":"64"}"#
        );
        let err = CertifiedExecutionBound::const_expr_json(u64::MAX).expect_err("u64::MAX rejected");
        assert_eq!(err.code, "E_BOUND_PLACEHOLDER_FORBIDDEN");
    }

    #[test]
    fn certified_bound_spec_serializes_all_six_fields_and_rejects_invalid_inputs() {
        let valid = CertifiedExecutionBound::validate_spec(CertifiedBoundSpec {
            unit: CertifiedResourceUnit::InclusiveNativeInstructions,
            accounting_rule: CertifiedAccountingRule::InclusiveNativeInsnCount,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: CertifiedExecutionBound::const_expr_json(128).expect("const"),
            theorem_ref: "NobleCert.step_bound".to_string(),
            theorem_digest: [0x5a; 32],
        })
        .expect("valid certified bound");

        let json: serde_json::Value = serde_json::to_value(&valid).expect("serialize");
        assert_eq!(json["unit"], "inclusive_native_instructions");
        assert_eq!(json["expr_json"], r#"{"op":"const","value":"128"}"#);
        assert_eq!(json["execution_model"], "x86_64_store_world");
        assert_eq!(json["accounting_rule"], "inclusive_native_insn_count");
        assert_eq!(json["theorem_ref"], "NobleCert.step_bound");
        assert_eq!(json["theorem_digest"], "5a".repeat(32));

        // Unit / accounting_rule mismatch rejected.
        let bad_unit = CertifiedExecutionBound::validate_spec(CertifiedBoundSpec {
            unit: CertifiedResourceUnit::StackBytes,
            accounting_rule: CertifiedAccountingRule::InclusiveNativeInsnCount,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: r#"{"op":"const","value":"128"}"#.to_string(),
            theorem_ref: "NobleCert.step_bound".to_string(),
            theorem_digest: [0x5a; 32],
        })
        .expect_err("unit mismatch must fail");
        assert_eq!(bad_unit.code, "E_BOUND_ACCOUNTING_UNIT_MISMATCH");

        // Zero digest rejected.
        let bad_digest = CertifiedExecutionBound::validate_spec(CertifiedBoundSpec {
            unit: CertifiedResourceUnit::InclusiveNativeInstructions,
            accounting_rule: CertifiedAccountingRule::InclusiveNativeInsnCount,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: r#"{"op":"const","value":"128"}"#.to_string(),
            theorem_ref: "NobleCert.step_bound".to_string(),
            theorem_digest: [0u8; 32],
        })
        .expect_err("zero digest must fail");
        assert_eq!(bad_digest.code, "E_BOUND_ZERO_THEOREM_DIGEST");

        // Empty theorem_ref rejected.
        let bad_ref = CertifiedExecutionBound::validate_spec(CertifiedBoundSpec {
            unit: CertifiedResourceUnit::InclusiveNativeInstructions,
            accounting_rule: CertifiedAccountingRule::InclusiveNativeInsnCount,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: r#"{"op":"const","value":"128"}"#.to_string(),
            theorem_ref: "   ".to_string(),
            theorem_digest: [0x5a; 32],
        })
        .expect_err("empty theorem_ref must fail");
        assert_eq!(bad_ref.code, "E_BOUND_MISSING_THEOREM_REF");

        // u64::MAX sentinel inside expr_json rejected.
        let bad_max = CertifiedExecutionBound::validate_spec(CertifiedBoundSpec {
            unit: CertifiedResourceUnit::InclusiveNativeInstructions,
            accounting_rule: CertifiedAccountingRule::InclusiveNativeInsnCount,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: r#"{"op":"const","value":"18446744073709551615"}"#.to_string(),
            theorem_ref: "NobleCert.step_bound".to_string(),
            theorem_digest: [0x5a; 32],
        })
        .expect_err("u64::MAX expr_json must fail");
        assert_eq!(bad_max.code, "E_BOUND_PLACEHOLDER_FORBIDDEN");
    }
}
