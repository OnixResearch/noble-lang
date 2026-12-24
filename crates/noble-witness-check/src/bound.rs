#![forbid(unsafe_code)]
//! Sealed structured checker-emitted execution bound (`CertifiedExecutionBound`).
//!
//! `Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`, ZERO silent scalar fallbacks.
//! Constructible ONLY from a live [`noble_verify_core::npkg_v3_core::NpkgV3Admitted`]
//! admission token paired with explicit consumer-pinned bound parameters.

use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::receipt::{
    compute_certified_bound_blake3, CERTIFIED_BOUND_COMMITMENT_DOMAIN as PCC_BOUND_COMMIT_DOMAIN,
};
use serde::Serialize;

use crate::{werr, WitnessCheckError};

pub const CERTIFIED_BOUND_DIGEST_DOMAIN: &str = "noble-certified-execution-bound/v1";
pub const CERTIFIED_BOUND_COMMITMENT_DOMAIN: &str = PCC_BOUND_COMMIT_DOMAIN;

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

/// Sealed structured execution bound (`Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CertifiedExecutionBound {
    unit: &'static str,
    expr_json: String,
    execution_model: &'static str,
    accounting_rule: &'static str,
    theorem_ref: String,
    theorem_digest: String,
    certified_bound_blake3: String,
    receipt_blake3: String,
    claim_id: String,
    artifact_blake3: String,
}

/// Named inputs for [`derive_bound_theorem_digest`] (prevents swapping adjacent 32-byte digests).
#[derive(Clone, Copy, Debug)]
pub struct BoundTheoremDigestInputs<'a> {
    pub receipt_blake3: &'a [u8; 32],
    pub claim_id: &'a [u8; 32],
    pub artifact_blake3: &'a [u8; 32],
    pub unit: CertifiedResourceUnit,
    pub accounting_rule: CertifiedAccountingRule,
    pub execution_model: CertifiedExecutionModel,
    pub expr_json: &'a str,
    pub theorem_ref: &'a str,
}

pub fn derive_certified_bound_blake3(
    claim_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    unit: CertifiedResourceUnit,
    accounting_rule: CertifiedAccountingRule,
    execution_model: CertifiedExecutionModel,
    expr_json: &str,
    theorem_ref: &str,
) -> [u8; 32] {
    compute_certified_bound_blake3(
        claim_id,
        artifact_blake3,
        unit.as_str(),
        accounting_rule.as_str(),
        execution_model.as_str(),
        expr_json,
        theorem_ref,
    )
}

pub fn derive_bound_theorem_digest(inputs: &BoundTheoremDigestInputs<'_>) -> [u8; 32] {
    let BoundTheoremDigestInputs {
        receipt_blake3, claim_id, artifact_blake3, unit, accounting_rule,
        execution_model, expr_json, theorem_ref,
    } = *inputs;
    let mut h = blake3::Hasher::new();
    h.update(CERTIFIED_BOUND_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(receipt_blake3);
    h.update(claim_id);
    h.update(artifact_blake3);
    for field in [unit.as_str(), accounting_rule.as_str(), execution_model.as_str(), expr_json.trim(), theorem_ref.trim()] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

impl CertifiedExecutionBound {
    pub fn const_expr_json(steps: u64) -> Result<String, WitnessCheckError> {
        if steps == u64::MAX {
            return Err(werr("E_BOUND_PLACEHOLDER_FORBIDDEN", "u64::MAX step-bound placeholder is forbidden"));
        }
        Ok(format!("{{\"op\":\"const\",\"value\":\"{steps}\"}}"))
    }

    pub fn from_admitted_npkg_v3(
        admitted: &noble_verify_core::npkg_v3_core::NpkgV3Admitted<'_>,
        unit: CertifiedResourceUnit,
        accounting_rule: CertifiedAccountingRule,
        execution_model: CertifiedExecutionModel,
        steps_const: u64,
        theorem_ref: &str,
    ) -> Result<Self, WitnessCheckError> {
        if accounting_rule.expected_unit() != unit {
            return Err(werr("E_BOUND_RULE_MISMATCH", "accounting_rule disagrees with unit"));
        }
        let trimmed_ref = theorem_ref.trim();
        if trimmed_ref.is_empty() {
            return Err(werr("E_BOUND_THEOREM_REF_EMPTY", "theorem_ref must be non-empty"));
        }
        let expr_json = Self::const_expr_json(steps_const)?;
        let s = admitted.view().structure();
        let (rcpt_b3, claim_b3, art_b3) = (*s.header_blake3(), *s.proof_table_blake3(), *s.artifact_blake3());
        let cert_b3 = derive_certified_bound_blake3(&claim_b3, &art_b3, unit, accounting_rule, execution_model, &expr_json, trimmed_ref);
        let thm_b3 = derive_bound_theorem_digest(&BoundTheoremDigestInputs {
            receipt_blake3: &rcpt_b3, claim_id: &claim_b3, artifact_blake3: &art_b3,
            unit, accounting_rule, execution_model, expr_json: &expr_json, theorem_ref: trimmed_ref,
        });
        Ok(Self {
            unit: unit.as_str(), expr_json, execution_model: execution_model.as_str(),
            accounting_rule: accounting_rule.as_str(), theorem_ref: trimmed_ref.to_string(),
            theorem_digest: encode_hex(&thm_b3), certified_bound_blake3: encode_hex(&cert_b3),
            receipt_blake3: encode_hex(&rcpt_b3), claim_id: encode_hex(&claim_b3),
            artifact_blake3: encode_hex(&art_b3),
        })
    }

    pub const fn unit(&self) -> &'static str { self.unit }
    pub fn expr_json(&self) -> &str { &self.expr_json }
    pub const fn execution_model(&self) -> &'static str { self.execution_model }
    pub const fn accounting_rule(&self) -> &'static str { self.accounting_rule }
    pub fn theorem_ref(&self) -> &str { &self.theorem_ref }
    pub fn theorem_digest(&self) -> &str { &self.theorem_digest }
    pub fn certified_bound_blake3(&self) -> &str { &self.certified_bound_blake3 }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub fn claim_id(&self) -> &str { &self.claim_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
}
