#![forbid(unsafe_code)]
//! Sealed structured checker-emitted execution bound (`CertifiedExecutionBound`).
//!
//! `Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`, ZERO silent scalar fallbacks.
//! A `CertifiedExecutionBound` can ONLY be minted from a live consumer-generated
//! `ReleaseReceipt` (`statement_authority == ConsumerGenerated`, `verification_depth` in
//! `{CompilationVerified, SpecVerified}`, pinned schema/trust model/nanoda stack) paired
//! with explicit closed-enum unit, accounting rule, execution model, non-placeholder
//! canonical `BoundExpr` JSON, theorem reference, and a theorem digest cryptographically
//! bound to `(receipt_blake3, claim_id, artifact_blake3)` and all bound metadata.

use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::custody::{RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL};
use noble_pcc::release::receipt::{
    compute_certified_bound_blake3, FormatValidatedUnreplayed, OptionBStatementAuthority,
    ReleaseReceipt, VerificationDepth, CERTIFIED_BOUND_COMMITMENT_DOMAIN as PCC_BOUND_COMMIT_DOMAIN,
    RELEASE_RECEIPT_SCHEMA,
};
use serde::Serialize;

use crate::{decode_strict_hex_32, parse_strict_json, werr, WitnessCheckError};

/// Domain separator for binding a certified execution bound to its `ReleaseReceipt`.
pub const CERTIFIED_BOUND_DIGEST_DOMAIN: &str = "noble-certified-execution-bound/v1";

/// Domain separator for canonical `ProvenBound` commitment stored inside
/// `ReleaseReceipt.certified_bound_blake3` (hashed into `receipt_blake3`).
pub const CERTIFIED_BOUND_COMMITMENT_DOMAIN: &str = PCC_BOUND_COMMIT_DOMAIN;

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
/// Cryptographically tied to the live `ReleaseReceipt` identity (`receipt_blake3`,
/// `claim_id`, `artifact_blake3`). Uncertified or diagnostic-only verification paths
/// MUST emit `None` (`null` in JSON) rather than fabricating defaults or bare scalars.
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

/// Exact inputs required to construct a [`CertifiedExecutionBound`] from a certified receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertifiedBoundSpec {
    pub unit: CertifiedResourceUnit,
    pub accounting_rule: CertifiedAccountingRule,
    pub execution_model: CertifiedExecutionModel,
    pub expr_json: String,
    pub theorem_ref: String,
    pub theorem_digest: [u8; 32],
    pub expected_receipt_blake3: [u8; 32],
    pub expected_claim_id: [u8; 32],
    pub expected_artifact_blake3: [u8; 32],
}

/// Receipt identity snapshot extracted exclusively from a live [`ReleaseReceipt`].
struct ReceiptIdentityView<'a> {
    schema: &'a str,
    trust_model: &'a str,
    nanoda_stack_size_bytes: u64,
    statement_authority: Option<OptionBStatementAuthority>,
    verification_depth: VerificationDepth,
    certified_bound_blake3: Option<&'a str>,
    receipt_blake3: &'a str,
    claim_id: &'a str,
    artifact_blake3: &'a str,
}

/// Compute the canonical `ProvenBound` commitment digest committed inside
/// `ReleaseReceipt.certified_bound_blake3` (and hashed into `receipt_blake3`).
///
/// Prevents any holder of a boundless or differently-bound receipt from forging
/// an arbitrary `expr_json` or bound metadata.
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

/// Compute the canonical receipt-bound theorem digest tying a certified execution bound
/// to `(receipt_blake3, claim_id, artifact_blake3)` and all bound metadata.
pub fn derive_bound_theorem_digest(inputs: &BoundTheoremDigestInputs<'_>) -> [u8; 32] {
    let BoundTheoremDigestInputs {
        receipt_blake3,
        claim_id,
        artifact_blake3,
        unit,
        accounting_rule,
        execution_model,
        expr_json,
        theorem_ref,
    } = *inputs;
    let mut h = blake3::Hasher::new();
    h.update(CERTIFIED_BOUND_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(receipt_blake3);
    h.update(claim_id);
    h.update(artifact_blake3);
    for field in [
        unit.as_str(),
        accounting_rule.as_str(),
        execution_model.as_str(),
        expr_json.trim(),
        theorem_ref.trim(),
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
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

    /// Mint a [`CertifiedExecutionBound`] strictly from a live [`NpkgV3Admitted`] admission
    /// witness paired with explicit consumer-pinned execution bound parameters.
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
        let rcpt_b3 = *s.header_blake3();
        let claim_b3 = *s.proof_table_blake3();
        let art_b3 = *s.artifact_blake3();
        let cert_b3 = derive_certified_bound_blake3(
            &claim_b3, &art_b3, unit, accounting_rule, execution_model, &expr_json, trimmed_ref,
        );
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

    /// Mint a [`CertifiedExecutionBound`] strictly from a live consumer-generated [`ReleaseReceipt`],
    /// requiring `receipt.certified_bound_blake3()` to match the canonical `ProvenBound` commitment
    /// and binding `(receipt.receipt_blake3(), receipt.claim_id(), receipt.artifact_blake3())`.
    pub fn from_certified_receipt(
        receipt: &ReleaseReceipt,
        spec: CertifiedBoundSpec,
    ) -> Result<Self, WitnessCheckError> {
        Self::validate_with_receipt_view(
            ReceiptIdentityView {
                schema: receipt.schema(),
                trust_model: receipt.trust_model(),
                nanoda_stack_size_bytes: receipt.nanoda_stack_size_bytes(),
                statement_authority: receipt.statement_authority(),
                verification_depth: receipt.verification_depth(),
                certified_bound_blake3: receipt.certified_bound_blake3(),
                receipt_blake3: receipt.receipt_blake3(),
                claim_id: receipt.claim_id(),
                artifact_blake3: receipt.artifact_blake3(),
            },
            spec,
        )
    }

    /// Mint a [`CertifiedExecutionBound`] for a live consumer-generated StoreWorld stack bound
    /// receipt, verifying `receipt.certified_bound_blake3()` against [`derive_certified_bound_blake3`].
    pub fn from_store_world_stack_receipt(
        receipt: &ReleaseReceipt,
        max_stack_bytes: u64,
        theorem_ref: &str,
    ) -> Result<Self, WitnessCheckError> {
        let rcpt_b3 = decode_non_zero_hex_32(receipt.receipt_blake3(), "receipt_blake3")?;
        let claim_b3 = decode_non_zero_hex_32(receipt.claim_id(), "claim_id")?;
        let art_b3 = decode_non_zero_hex_32(receipt.artifact_blake3(), "artifact_blake3")?;
        let expr_json = Self::const_expr_json(max_stack_bytes)?;
        let theorem_digest = derive_bound_theorem_digest(&BoundTheoremDigestInputs {
            receipt_blake3: &rcpt_b3,
            claim_id: &claim_b3,
            artifact_blake3: &art_b3,
            unit: CertifiedResourceUnit::StackBytes,
            accounting_rule: CertifiedAccountingRule::StaticPeakStackBytes,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: &expr_json,
            theorem_ref,
        });
        Self::from_certified_receipt(
            receipt,
            CertifiedBoundSpec {
                unit: CertifiedResourceUnit::StackBytes,
                accounting_rule: CertifiedAccountingRule::StaticPeakStackBytes,
                execution_model: CertifiedExecutionModel::X86_64StoreWorld,
                expr_json,
                theorem_ref: theorem_ref.to_string(),
                theorem_digest,
                expected_receipt_blake3: rcpt_b3,
                expected_claim_id: claim_b3,
                expected_artifact_blake3: art_b3,
            },
        )
    }

    /// Verify a [`CertifiedExecutionBound`] against a pinned-policy revalidated
    /// [`FormatValidatedUnreplayed`] receipt whose `certified_bound_blake3` was committed in
    /// `receipt_blake3` (used during live-replayed `.so`/`.npkg` symbol receipt verification).
    pub fn from_revalidated_receipt(
        validated: &FormatValidatedUnreplayed,
        spec: CertifiedBoundSpec,
    ) -> Result<Self, WitnessCheckError> {
        let claim_hex = validated.claim_id_hex();
        let art_hex = validated.artifact_blake3_hex();
        Self::validate_with_receipt_view(
            ReceiptIdentityView {
                schema: RELEASE_RECEIPT_SCHEMA,
                trust_model: validated.trust_model(),
                nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
                statement_authority: validated.statement_authority(),
                verification_depth: validated.verification_depth(),
                certified_bound_blake3: validated.certified_bound_blake3(),
                receipt_blake3: validated.receipt_blake3(),
                claim_id: &claim_hex,
                artifact_blake3: &art_hex,
            },
            spec,
        )
    }

    /// Verify a StoreWorld stack [`CertifiedExecutionBound`] against a pinned-policy revalidated
    /// [`FormatValidatedUnreplayed`] receipt + live-replayed theorem name + signed stack bound.
    pub fn from_revalidated_store_world_stack(
        validated: &FormatValidatedUnreplayed,
        max_stack_bytes: u64,
        theorem_ref: &str,
    ) -> Result<Self, WitnessCheckError> {
        let rcpt_b3 = decode_non_zero_hex_32(validated.receipt_blake3(), "receipt_blake3")?;
        let claim_b3 = *validated.claim_id();
        let art_b3 = *validated.artifact_blake3();
        let expr_json = Self::const_expr_json(max_stack_bytes)?;
        let theorem_digest = derive_bound_theorem_digest(&BoundTheoremDigestInputs {
            receipt_blake3: &rcpt_b3,
            claim_id: &claim_b3,
            artifact_blake3: &art_b3,
            unit: CertifiedResourceUnit::StackBytes,
            accounting_rule: CertifiedAccountingRule::StaticPeakStackBytes,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: &expr_json,
            theorem_ref,
        });
        Self::from_revalidated_receipt(
            validated,
            CertifiedBoundSpec {
                unit: CertifiedResourceUnit::StackBytes,
                accounting_rule: CertifiedAccountingRule::StaticPeakStackBytes,
                execution_model: CertifiedExecutionModel::X86_64StoreWorld,
                expr_json,
                theorem_ref: theorem_ref.to_string(),
                theorem_digest,
                expected_receipt_blake3: rcpt_b3,
                expected_claim_id: claim_b3,
                expected_artifact_blake3: art_b3,
            },
        )
    }

    fn validate_with_receipt_view(
        view: ReceiptIdentityView<'_>,
        spec: CertifiedBoundSpec,
    ) -> Result<Self, WitnessCheckError> {
        let ReceiptIdentityView {
            schema,
            trust_model,
            nanoda_stack_size_bytes,
            statement_authority,
            verification_depth,
            certified_bound_blake3,
            receipt_blake3,
            claim_id,
            artifact_blake3,
        } = view;

        if schema != RELEASE_RECEIPT_SCHEMA {
            return Err(werr(
                "E_BOUND_RECEIPT_METADATA_MISMATCH",
                format!("unexpected receipt schema `{schema}` (expected `{RELEASE_RECEIPT_SCHEMA}`)"),
            ));
        }
        if trust_model != RELEASE_TRUST_MODEL {
            return Err(werr(
                "E_BOUND_RECEIPT_METADATA_MISMATCH",
                format!("unexpected receipt trust_model `{trust_model}` (expected `{RELEASE_TRUST_MODEL}`)"),
            ));
        }
        if nanoda_stack_size_bytes != RELEASE_NANODA_STACK_BYTES {
            return Err(werr(
                "E_BOUND_RECEIPT_METADATA_MISMATCH",
                format!(
                    "unexpected receipt nanoda_stack_size_bytes={nanoda_stack_size_bytes} (expected {RELEASE_NANODA_STACK_BYTES})"
                ),
            ));
        }
        if statement_authority != Some(OptionBStatementAuthority::ConsumerGenerated) {
            return Err(werr(
                "E_BOUND_NOT_CONSUMER_GENERATED",
                "CertifiedExecutionBound requires statement_authority == consumer_generated",
            ));
        }
        match verification_depth {
            VerificationDepth::CompilationVerified | VerificationDepth::SpecVerified => {}
            VerificationDepth::StatementChecked => {
                return Err(werr(
                    "E_BOUND_STATEMENT_CHECKED_ONLY",
                    "CertifiedExecutionBound cannot be minted from diagnostic statement_checked depth",
                ));
            }
        }

        let rcpt_b3 = decode_non_zero_hex_32(receipt_blake3, "receipt_blake3")?;
        let claim_b3 = decode_non_zero_hex_32(claim_id, "claim_id")?;
        let art_b3 = decode_non_zero_hex_32(artifact_blake3, "artifact_blake3")?;
        let Some(committed_bound_hex) = certified_bound_blake3 else {
            return Err(werr(
                "E_BOUND_NOT_COMMITTED_IN_RECEIPT",
                "ReleaseReceipt carries no certified_bound_blake3 commitment; cannot mint CertifiedExecutionBound",
            ));
        };
        let committed_bound_b3 = decode_non_zero_hex_32(committed_bound_hex, "certified_bound_blake3")?;

        let CertifiedBoundSpec {
            unit,
            accounting_rule,
            execution_model,
            expr_json,
            theorem_ref,
            theorem_digest,
            expected_receipt_blake3,
            expected_claim_id,
            expected_artifact_blake3,
        } = spec;

        if expected_receipt_blake3 != rcpt_b3 {
            return Err(werr(
                "E_BOUND_RECEIPT_MISMATCH",
                "CertifiedBoundSpec expected_receipt_blake3 disagrees with live ReleaseReceipt",
            ));
        }
        if expected_claim_id != claim_b3 {
            return Err(werr(
                "E_BOUND_CLAIM_MISMATCH",
                "CertifiedBoundSpec expected_claim_id disagrees with live ReleaseReceipt claim_id",
            ));
        }
        if expected_artifact_blake3 != art_b3 {
            return Err(werr(
                "E_BOUND_ARTIFACT_MISMATCH",
                "CertifiedBoundSpec expected_artifact_blake3 disagrees with live ReleaseReceipt artifact_blake3",
            ));
        }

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

        let expected_commitment = derive_certified_bound_blake3(
            &claim_b3,
            &art_b3,
            unit,
            accounting_rule,
            execution_model,
            trimmed_expr,
            trimmed_ref,
        );
        if committed_bound_b3 != expected_commitment {
            return Err(werr(
                "E_BOUND_COMMITMENT_MISMATCH",
                "CertifiedBoundSpec disagrees with ReleaseReceipt certified_bound_blake3 commitment",
            ));
        }

        let expected_theorem_digest = derive_bound_theorem_digest(&BoundTheoremDigestInputs {
            receipt_blake3: &rcpt_b3,
            claim_id: &claim_b3,
            artifact_blake3: &art_b3,
            unit,
            accounting_rule,
            execution_model,
            expr_json: trimmed_expr,
            theorem_ref: trimmed_ref,
        });
        if theorem_digest != expected_theorem_digest {
            return Err(werr(
                "E_BOUND_THEOREM_DIGEST_MISMATCH",
                "CertifiedExecutionBound theorem_digest is not cryptographically bound to the live ReleaseReceipt and bound spec",
            ));
        }

        Ok(Self {
            unit: unit.as_str(),
            expr_json: trimmed_expr.to_string(),
            execution_model: execution_model.as_str(),
            accounting_rule: accounting_rule.as_str(),
            theorem_ref: trimmed_ref.to_string(),
            theorem_digest: encode_hex(&theorem_digest),
            certified_bound_blake3: encode_hex(&committed_bound_b3),
            receipt_blake3: encode_hex(&rcpt_b3),
            claim_id: encode_hex(&claim_b3),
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

    /// Re-verify this bound's `certified_bound_blake3` against [`derive_certified_bound_blake3`].
    pub fn verify_commitment(&self) -> Result<(), WitnessCheckError> {
        let unit = match self.unit {
            "inclusive_native_instructions" => CertifiedResourceUnit::InclusiveNativeInstructions,
            "region_fragments" => CertifiedResourceUnit::RegionFragments,
            "source_steps" => CertifiedResourceUnit::SourceSteps,
            "stack_bytes" => CertifiedResourceUnit::StackBytes,
            other => return Err(werr("E_BOUND_RECEIPT_METADATA_MISMATCH", format!("unknown unit `{other}`"))),
        };
        let rule = match self.accounting_rule {
            "inclusive_native_insn_count" => CertifiedAccountingRule::InclusiveNativeInsnCount,
            "region_fragment_executions" => CertifiedAccountingRule::RegionFragmentExecutions,
            "source_step_fuel" => CertifiedAccountingRule::SourceStepFuel,
            "static_peak_stack_bytes" => CertifiedAccountingRule::StaticPeakStackBytes,
            other => return Err(werr("E_BOUND_RECEIPT_METADATA_MISMATCH", format!("unknown accounting_rule `{other}`"))),
        };
        let model = match self.execution_model {
            "x86_64_store_world" => CertifiedExecutionModel::X86_64StoreWorld,
            "x86_64_regalloc_linked" => CertifiedExecutionModel::X86_64RegAllocLinked,
            "x86_64_native_admitted" => CertifiedExecutionModel::X86_64NativeAdmitted,
            other => return Err(werr("E_BOUND_RECEIPT_METADATA_MISMATCH", format!("unknown execution_model `{other}`"))),
        };
        let claim_b3 = decode_non_zero_hex_32(&self.claim_id, "bound.claim_id")?;
        let art_b3 = decode_non_zero_hex_32(&self.artifact_blake3, "bound.artifact_blake3")?;
        let expected = derive_certified_bound_blake3(
            &claim_b3, &art_b3, unit, rule, model, &self.expr_json, &self.theorem_ref,
        );
        if self.certified_bound_blake3 != encode_hex(&expected) {
            return Err(werr(
                "E_BOUND_COMMITMENT_MISMATCH",
                "CertifiedExecutionBound commitment disagrees with derive_certified_bound_blake3",
            ));
        }
        Ok(())
    }
}

pub(crate) fn verify_optional_bound(
    opt: Option<&CertifiedExecutionBound>,
) -> Result<Option<CertifiedExecutionBound>, WitnessCheckError> {
    match opt {
        Some(b) => {
            b.verify_commitment()?;
            Ok(Some(b.clone()))
        }
        None => Ok(None),
    }
}

pub(crate) type PackageBoundMetadata = (
    Option<String>,
    Option<String>,
    Option<String>,
    Option<CertifiedExecutionBound>,
);

pub(crate) fn derive_package_bound_metadata(
    symbol_receipts: Option<&crate::multisym_so::VerifiedSymbolReceiptsSummary>,
    certified: Option<(&ReleaseReceipt, CertifiedBoundSpec)>,
) -> Result<PackageBoundMetadata, WitnessCheckError> {
    if let Some((receipt, spec)) = certified {
        let bound = CertifiedExecutionBound::from_certified_receipt(receipt, spec)?;
        return Ok((Some(bound.execution_model().to_string()), None, None, Some(bound)));
    }
    let Some(sr) = symbol_receipts.filter(|sr| sr.live_replayed() && sr.all_exported_symbols_bound()) else {
        return Ok((None, None, None, None));
    };
    let mut verified_bound: Option<CertifiedExecutionBound> = None;
    for sym in sr.symbols() {
        if let Some(b) = verify_optional_bound(sym.proven_execution_bound())? {
            if verified_bound.is_none() {
                verified_bound = Some(b);
            }
        }
    }
    Ok(match verified_bound {
        Some(b) => (Some(b.execution_model().to_string()), None, None, Some(b)),
        None => (None, None, None, None),
    })
}

fn decode_non_zero_hex_32(hex: &str, label: &str) -> Result<[u8; 32], WitnessCheckError> {
    let bytes = decode_strict_hex_32(hex, label)?;
    if bytes == [0u8; 32] {
        return Err(werr(
            "E_BOUND_RECEIPT_METADATA_MISMATCH",
            format!("receipt `{label}` must be non-zero"),
        ));
    }
    Ok(bytes)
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

