#![forbid(unsafe_code)]
//! Unified Machine-Readable "Proven vs Assumed vs Residual TCB" Boundary Ledger (`noble-boundary-ledger/v1`).
//!
//! `BoundaryAuditLedger` has private fields, `Serialize` ONLY (ZERO `Deserialize`, ZERO `Default`),
//! constructed solely from live checker-authenticated `ReleaseReceipt` + optional `VerifiedSpecProfileManifest`.

use std::collections::BTreeSet;
use crate::strict_json::{parse_strict_json_object, StrictJsonError};
use serde::{Deserialize, Serialize};
use super::check::{decode_hex_32, Subject};
use super::custody::{ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL};
use super::option_b_sandbox::PINNED_PERMITTED_AXIOM_MERKLE_PINS;
use super::receipt::{
    OptionBStatementAuthority, ReleasePolicy, ReleaseReceipt, UntrustedReceipt, VerificationDepth,
    VALID_SUBJECT_KINDS,
};
use super::spec_manifest::VerifiedSpecProfileManifest;

pub const BOUNDARY_LEDGER_SCHEMA: &str = "noble-boundary-ledger/v1";
pub const BOUNDARY_LEDGER_DIGEST_DOMAIN: &str = "noble-boundary-ledger/v1";
pub const OFFLINE_BOUNDARY_AUDIT_SCHEMA: &str = "noble-boundary-audit-offline/v1";
pub const VERMILION_CORE_PROBE_SCHEMA: &str = "noble-vermilion-core-probe/v3";
pub const VERMILION_SOLVER_PROVENANCE_STATUSES: [&str; 3] =
    ["measured_no_smt_discharge", "measured_smt_discharge", "unknown"];

pub const E_BOUNDARY_LEDGER_INVALID_JSON: &str = "E_BOUNDARY_LEDGER_INVALID_JSON";
pub const E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY: &str = "E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY";
pub const E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD: &str = "E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD";
pub const E_BOUNDARY_LEDGER_SCHEMA_MISMATCH: &str = "E_BOUNDARY_LEDGER_SCHEMA_MISMATCH";
pub const E_BOUNDARY_LEDGER_DIGEST_MISMATCH: &str = "E_BOUNDARY_LEDGER_DIGEST_MISMATCH";
pub const E_BOUNDARY_LEDGER_INVALID_HEX: &str = "E_BOUNDARY_LEDGER_INVALID_HEX";
pub const E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM: &str = "E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM";
pub const E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH: &str = "E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH";
pub const E_BOUNDARY_LEDGER_INVALID_INPUT: &str = "E_BOUNDARY_LEDGER_INVALID_INPUT";
pub const E_BOUNDARY_LEDGER_RECEIPT_MISMATCH: &str = "E_BOUNDARY_LEDGER_RECEIPT_MISMATCH";
pub const E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID: &str = "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID";

fn bl_err(code: &'static str, msg: impl Into<String>) -> ReleaseDenial { ReleaseDenial::new(code, msg) }
fn hex32(bytes: &[u8; 32]) -> String { blake3::Hash::from_bytes(*bytes).to_hex().to_string() }
fn hash_str(h: &mut blake3::Hasher, s: &str) { h.update(&(s.len() as u64).to_le_bytes()); h.update(s.as_bytes()); h.update(&[0u8]); }
fn hash_str_slice(h: &mut blake3::Hasher, xs: &[String]) { h.update(&(xs.len() as u64).to_le_bytes()); for s in xs { hash_str(h, s); } }

fn parse_strict_obj(raw: &str, dup_code: &'static str, bad_code: &'static str, label: &str) -> Result<serde_json::Value, ReleaseDenial> {
    parse_strict_json_object(raw).map_err(|err| match err {
        StrictJsonError::DuplicateKey(k) => bl_err(dup_code, format!("{label} JSON contains duplicate key `{k}`")),
        StrictJsonError::NonObjectRoot => bl_err(bad_code, format!("{label} JSON root must be an object")),
        StrictJsonError::Syntax(m) => bl_err(bad_code, format!("{label} JSON syntax error: {m}")),
    })
}

fn validate_lower_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_HEX, format!("field `{field}` must be 64 lowercase hex chars")));
    }
    decode_hex_32(hex, field).map_err(|e| bl_err(E_BOUNDARY_LEDGER_INVALID_HEX, e.message))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerificationTier {
    #[serde(rename = "T1_NATIVE_BYTES")] T1NativeBytes,
    #[serde(rename = "T1_RTL_HARDWARE")] T1RtlHardware,
    #[serde(rename = "T2_PORTABLE_BYTECODE")] T2PortableBytecode,
    #[serde(rename = "T3_ACCEL_IR")] T3AccelIr,
}

impl VerificationTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::T1NativeBytes => "T1_NATIVE_BYTES",
            Self::T1RtlHardware => "T1_RTL_HARDWARE",
            Self::T2PortableBytecode => "T2_PORTABLE_BYTECODE",
            Self::T3AccelIr => "T3_ACCEL_IR",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FourLayerIdentity {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub ssa_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProvenObligation {
    pub claim_id: String,
    pub subject_kind: String,
    pub target_theorem: String,
    pub trust_model: String,
    pub verification_depth: String,
    pub statement_authority: Option<String>,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub preflight_checked: bool,
    pub receipt_blake3: String,
    pub manifest_blake3: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedAxiomEntry {
    pub axiom: String,
    pub merkle_pin_blake3: String,
}

pub fn compiled_in_permitted_axiom_entries() -> Vec<PinnedAxiomEntry> {
    PINNED_PERMITTED_AXIOM_MERKLE_PINS
        .iter()
        .map(|&(axiom, pin)| PinnedAxiomEntry { axiom: axiom.to_string(), merkle_pin_blake3: pin.to_string() })
        .collect()
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VermilionCoreBoundarySummary {
    pub status: String,
    pub all_target_modules_fully_verified: bool,
    pub z3_used_for_lean_verified_obligations: Option<bool>,
    pub solver_provenance_status: String,
    pub zero_smt_discharge_modules: Vec<String>,
    pub total_obligations: u64,
    pub passed_obligations: u64,
    pub audited_verified_functions: u64,
    pub audited_verified_obligations: u64,
}

mod probe;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResidualTcbDisclosure {
    pub unverified_text_bytes: u64,
    pub isa_required: Vec<String>,
    pub vermilion_core_zero_smt_discharge_modules: Vec<String>,
    pub residual_assumptions: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedPreflightToken { _sealed: () }
impl VerifiedPreflightToken { pub const fn from_verified_receipt(_r: &ReleaseReceipt) -> Self { Self { _sealed: () } } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreflightEvidence { NotChecked, Checked(VerifiedPreflightToken) }
impl PreflightEvidence { pub const fn is_checked(self) -> bool { matches!(self, Self::Checked(_)) } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegacyStatementToken { _sealed: () }
impl LegacyStatementToken {
    pub fn from_legacy_receipt(r: &ReleaseReceipt) -> Result<Self, ReleaseDenial> {
        if r.subject_kind() == "option_b_verified_export" && (r.verification_depth() == VerificationDepth::StatementChecked || r.statement_authority() == Some(OptionBStatementAuthority::LegacyCallerSupplied)) { Ok(Self { _sealed: () }) } else { Err(bl_err(E_BOUNDARY_LEDGER_RECEIPT_MISMATCH, "receipt is not a legacy option_b_verified_export statement")) }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryObligationContext {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub target_theorem: String,
    pub verification_tier: VerificationTier,
    pub preflight: PreflightEvidence,
}

fn validate_vermilion_summary(v: &VermilionCoreBoundarySummary) -> Result<(), ReleaseDenial> {
    let VermilionCoreBoundarySummary {
        ref status,
        all_target_modules_fully_verified,
        z3_used_for_lean_verified_obligations,
        ref solver_provenance_status,
        ref zero_smt_discharge_modules,
        total_obligations,
        passed_obligations,
        audited_verified_functions,
        audited_verified_obligations,
    } = *v;
    if status.trim().is_empty() { return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "vermilion_core.status must be non-empty")); }
    if !VERMILION_SOLVER_PROVENANCE_STATUSES.contains(&solver_provenance_status.as_str()) { return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, format!("unrecognized vermilion_core solver provenance status `{solver_provenance_status}`"))); }
    if z3_used_for_lean_verified_obligations == Some(false) { return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "vermilion_core cannot record an unmeasured z3_used=false")); }
    if passed_obligations > total_obligations || audited_verified_obligations > passed_obligations { return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "vermilion_core obligation counts out of range")); }
    if z3_used_for_lean_verified_obligations == Some(true) && solver_provenance_status != "measured_smt_discharge" { return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "vermilion_core measured smt discharge must record provenance status measured_smt_discharge")); }
    if solver_provenance_status == "measured_smt_discharge" && z3_used_for_lean_verified_obligations != Some(true) { return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "vermilion_core measured_smt_discharge requires z3_used=true")); }
    if solver_provenance_status == "measured_no_smt_discharge" && (z3_used_for_lean_verified_obligations.is_some() || zero_smt_discharge_modules.is_empty()) { return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "vermilion_core measured_no_smt_discharge requires z3_used=null and non-empty measured modules")); }
    if solver_provenance_status == "unknown" && z3_used_for_lean_verified_obligations.is_some() { return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "vermilion_core unknown solver provenance requires z3_used=null")); }
    if all_target_modules_fully_verified && (audited_verified_functions == 0 || audited_verified_functions > total_obligations || passed_obligations != total_obligations || audited_verified_obligations != total_obligations) {
        return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "vermilion_core cannot claim all_target_modules_fully_verified without >0 obligations and 100% passed & audited obligations"));
    }
    Ok(())
}

pub struct BoundaryLedgerDigestInput<'a> {
    pub schema: &'a str,
    pub identity: &'a FourLayerIdentity,
    pub verification_tier: VerificationTier,
    pub proven: &'a ProvenObligation,
    pub permitted_axioms: &'a [PinnedAxiomEntry],
    pub declared_axioms: &'a [String],
    pub vermilion_core: &'a VermilionCoreBoundarySummary,
    pub residual_tcb: &'a ResidualTcbDisclosure,
}

/// Exhaustively compute canonical `ledger_blake3` (`BLAKE3("noble-boundary-ledger/v1", ...)`)
/// over EVERY field of EVERY nested struct (ZERO `..` wildcards!).
pub fn compute_boundary_ledger_blake3(input: &BoundaryLedgerDigestInput<'_>) -> String {
    let BoundaryLedgerDigestInput {
        schema, identity, verification_tier, proven,
        permitted_axioms, declared_axioms, vermilion_core, residual_tcb,
    } = *input;
    let FourLayerIdentity { ref spec_id, ref contract_id, ref abi_id, ref artifact_blake3, ref ssa_blake3 } = *identity;
    let ProvenObligation {
        ref claim_id, ref subject_kind, ref target_theorem, ref trust_model,
        ref verification_depth, ref statement_authority,
        nanoda_stack_size_bytes, con_ron_passed, leanchecker_paranoid_passed,
        preflight_checked, ref receipt_blake3, ref manifest_blake3,
    } = *proven;
    let VermilionCoreBoundarySummary {
        ref status, all_target_modules_fully_verified, z3_used_for_lean_verified_obligations,
        ref solver_provenance_status, ref zero_smt_discharge_modules, total_obligations, passed_obligations,
        audited_verified_functions, audited_verified_obligations,
    } = *vermilion_core;
    let ResidualTcbDisclosure {
        unverified_text_bytes, ref isa_required,
        ref vermilion_core_zero_smt_discharge_modules, ref residual_assumptions,
    } = *residual_tcb;

    let mut h = blake3::Hasher::new();
    h.update(BOUNDARY_LEDGER_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for s in [schema, spec_id, contract_id, abi_id, artifact_blake3, ssa_blake3, verification_tier.as_str(),
              claim_id, subject_kind, target_theorem, trust_model, verification_depth] {
        hash_str(&mut h, s);
    }
    match statement_authority { Some(a) => { h.update(&[1u8]); hash_str(&mut h, a); } None => { h.update(&[0u8]); } }
    h.update(&nanoda_stack_size_bytes.to_le_bytes());
    h.update(&[u8::from(con_ron_passed), u8::from(leanchecker_paranoid_passed), u8::from(preflight_checked)]);
    hash_str(&mut h, receipt_blake3);
    match manifest_blake3 {
        Some(m) => { h.update(&[1u8]); hash_str(&mut h, m); }
        None => { h.update(&[0u8]); }
    }
    h.update(&(permitted_axioms.len() as u64).to_le_bytes());
    for entry in permitted_axioms {
        let PinnedAxiomEntry { ref axiom, ref merkle_pin_blake3 } = *entry;
        hash_str(&mut h, axiom);
        hash_str(&mut h, merkle_pin_blake3);
    }
    hash_str_slice(&mut h, declared_axioms);
    hash_str(&mut h, status);
    h.update(&[u8::from(all_target_modules_fully_verified)]);
    match z3_used_for_lean_verified_obligations {
        Some(true) => { h.update(&[1u8]); }
        None => { h.update(&[0u8]); }
        Some(false) => { h.update(&[2u8]); }
    }
    hash_str(&mut h, solver_provenance_status);
    hash_str_slice(&mut h, zero_smt_discharge_modules);
    for n in [total_obligations, passed_obligations, audited_verified_functions, audited_verified_obligations, unverified_text_bytes] {
        h.update(&n.to_le_bytes());
    }
    hash_str_slice(&mut h, isa_required);
    hash_str_slice(&mut h, vermilion_core_zero_smt_discharge_modules);
    hash_str_slice(&mut h, residual_assumptions);
    h.finalize().to_hex().to_string()
}

/// Private-constructor witness proving a [`ReleaseReceipt`], [`VerifiedSpecProfileManifest`], and
/// [`BoundaryObligationContext`] agree on exact `claim_id`, 4-layer identity, semantics closure,
/// `ConsumerGenerated` statement authority, and non-`StatementChecked` verification depth.
///
/// Private fields, ZERO `Deserialize`, ZERO `Default` — minted strictly via
/// [`ClaimBoundLedgerContext::bind`] so mismatched Kernel-A / Kernel-B ledgers are unrepresentable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBoundLedgerContext {
    identity: FourLayerIdentity,
    verification_tier: VerificationTier,
    proven: ProvenObligation,
    declared_axioms: Vec<String>,
}

impl ClaimBoundLedgerContext {
    /// Prove exact `claim_id` + 4-layer identity + manifest closure + authority/depth coupling
    /// between `receipt`, `manifest`, and `context`, minting a sealed [`ClaimBoundLedgerContext`].
    pub fn bind(
        receipt: &ReleaseReceipt,
        manifest: &VerifiedSpecProfileManifest,
        context: BoundaryObligationContext,
    ) -> Result<Self, ReleaseDenial> {
        Self::bind_inner(receipt, Some(manifest), context, false)
    }

    pub fn identity(&self) -> &FourLayerIdentity { &self.identity }
    pub const fn verification_tier(&self) -> VerificationTier { self.verification_tier }
    pub fn proven(&self) -> &ProvenObligation { &self.proven }
    pub fn declared_axioms(&self) -> &[String] { &self.declared_axioms }

    fn bind_inner(
        receipt: &ReleaseReceipt,
        manifest: Option<&VerifiedSpecProfileManifest>,
        context: BoundaryObligationContext,
        allow_legacy_statement: bool,
    ) -> Result<Self, ReleaseDenial> {
        let BoundaryObligationContext {
            spec_id, contract_id, abi_id, ssa_blake3,
            target_theorem, verification_tier, preflight,
        } = context;
        if target_theorem.trim().is_empty() {
            return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "target_theorem must be non-empty"));
        }
        if receipt.trust_model() != RELEASE_TRUST_MODEL
            || receipt.nanoda_stack_size_bytes() != RELEASE_NANODA_STACK_BYTES
            || receipt.con_ron_declarations_checked() == 0
            || !VALID_SUBJECT_KINDS.contains(&receipt.subject_kind())
        {
            return Err(bl_err(E_BOUNDARY_LEDGER_RECEIPT_MISMATCH, "receipt failed strict triple-kernel policy invariant"));
        }
        let artifact_b3 = validate_lower_hex_32(receipt.artifact_blake3(), "artifact_blake3")?;
        let receipt_claim_b3 = validate_lower_hex_32(receipt.claim_id(), "claim_id")?;
        let _ = validate_lower_hex_32(receipt.receipt_blake3(), "receipt_blake3")?;
        if receipt.subject_kind() == "option_b_verified_export" && !allow_legacy_statement {
            if receipt.verification_depth() == VerificationDepth::StatementChecked
                || receipt.statement_authority() != Some(OptionBStatementAuthority::ConsumerGenerated)
            {
                return Err(bl_err(
                    E_BOUNDARY_LEDGER_RECEIPT_MISMATCH,
                    "option_b_verified_export ledger requires consumer_generated statement_authority and non-statement_checked depth",
                ));
            }
        }
        let mut declared_set: BTreeSet<String> = BTreeSet::new();
        for ax in receipt.axioms() {
            if !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
                return Err(bl_err(E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM, format!("unpermitted axiom `{ax}`")));
            }
            declared_set.insert(ax.clone());
        }
        let declared_axioms: Vec<String> = declared_set.into_iter().collect();
        let manifest_blake3 = match manifest {
            Some(m) => {
                let m_sem_hex = hex32(m.semantics_closure_blake3());
                let closure_matches = if receipt.subject_kind() == "option_b_verified_export" {
                    receipt.source_closure_blake3() == m_sem_hex && receipt.base_closure_blake3() == m_sem_hex
                } else {
                    receipt.source_closure_blake3() == m_sem_hex || receipt.base_closure_blake3() == m_sem_hex
                };
                if *m.spec_id() != spec_id || *m.contract_id() != contract_id || *m.abi_id() != abi_id || !closure_matches {
                    return Err(bl_err(
                        E_BOUNDARY_LEDGER_RECEIPT_MISMATCH,
                        "4-layer identity or semantics_closure_blake3 disagrees with VerifiedSpecProfileManifest",
                    ));
                }
                if receipt.subject_kind() == "option_b_verified_export" {
                    let expected_claim = Subject::OptionBVerifiedExport {
                        spec_id, contract_id, abi_id, candidate_ssa_blake3: ssa_blake3,
                        artifact_blake3: artifact_b3, theorem_name: target_theorem.clone(),
                        target_theorem_ast_blake3: *m.target_theorem_ast_blake3(),
                    }
                    .claim_id(m.semantics_closure_blake3());
                    if receipt_claim_b3 != expected_claim {
                        return Err(bl_err(
                            E_BOUNDARY_LEDGER_RECEIPT_MISMATCH,
                            format!("receipt claim_id `{}` disagrees with recomputed OptionBVerifiedExport claim_id `{}`", receipt.claim_id(), hex32(&expected_claim)),
                        ));
                    }
                }
                Some(m.manifest_blake3_hex().to_string())
            }
            None => {
                if receipt.subject_kind() == "option_b_verified_export" {
                    return Err(bl_err(
                        E_BOUNDARY_LEDGER_RECEIPT_MISMATCH,
                        "option_b_verified_export BoundaryAuditLedger requires VerifiedSpecProfileManifest",
                    ));
                }
                None
            }
        };
        let identity = FourLayerIdentity {
            spec_id: hex32(&spec_id), contract_id: hex32(&contract_id), abi_id: hex32(&abi_id),
            artifact_blake3: receipt.artifact_blake3().to_string(), ssa_blake3: hex32(&ssa_blake3),
        };
        let proven = ProvenObligation {
            claim_id: receipt.claim_id().to_string(), subject_kind: receipt.subject_kind().to_string(),
            target_theorem, trust_model: receipt.trust_model().to_string(),
            verification_depth: receipt.verification_depth().as_str().to_string(),
            statement_authority: receipt.statement_authority().map(|a| a.as_str().to_string()),
            nanoda_stack_size_bytes: receipt.nanoda_stack_size_bytes(),
            con_ron_passed: receipt.con_ron_declarations_checked() > 0,
            leanchecker_paranoid_passed: true, preflight_checked: preflight.is_checked(),
            receipt_blake3: receipt.receipt_blake3().to_string(), manifest_blake3,
        };
        Ok(Self { identity, verification_tier, proven, declared_axioms })
    }
}

/// Authenticated unified "Proven vs Assumed vs Residual TCB" Boundary Ledger.
/// Private fields, `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryAuditLedger {
    schema: String,
    identity: FourLayerIdentity,
    verification_tier: VerificationTier,
    proven: ProvenObligation,
    permitted_axioms: Vec<PinnedAxiomEntry>,
    declared_axioms: Vec<String>,
    vermilion_core: VermilionCoreBoundarySummary,
    residual_tcb: ResidualTcbDisclosure,
    ledger_blake3: String,
}

impl BoundaryAuditLedger {
    /// Mint a [`BoundaryAuditLedger`] strictly from a compile-time-bound [`ClaimBoundLedgerContext`].
    pub fn from_claim_bound(
        bound: ClaimBoundLedgerContext,
        vermilion_core: VermilionCoreBoundarySummary,
        mut residual_tcb: ResidualTcbDisclosure,
    ) -> Result<Self, ReleaseDenial> {
        let ClaimBoundLedgerContext { identity, verification_tier, proven, declared_axioms } = bound;
        validate_vermilion_summary(&vermilion_core)?;
        if residual_tcb.vermilion_core_zero_smt_discharge_modules.is_empty() && !vermilion_core.zero_smt_discharge_modules.is_empty() {
            residual_tcb.vermilion_core_zero_smt_discharge_modules = vermilion_core.zero_smt_discharge_modules.clone();
        } else if residual_tcb.vermilion_core_zero_smt_discharge_modules != vermilion_core.zero_smt_discharge_modules {
            return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "residual_tcb.vermilion_core_zero_smt_discharge_modules disagrees with vermilion_core"));
        }
        let schema = BOUNDARY_LEDGER_SCHEMA.to_string();
        let permitted_axioms = compiled_in_permitted_axiom_entries();
        let ledger_blake3 = compute_boundary_ledger_blake3(&BoundaryLedgerDigestInput {
            schema: &schema, identity: &identity, verification_tier, proven: &proven,
            permitted_axioms: &permitted_axioms, declared_axioms: &declared_axioms,
            vermilion_core: &vermilion_core, residual_tcb: &residual_tcb,
        });
        Ok(Self { schema, identity, verification_tier, proven, permitted_axioms, declared_axioms, vermilion_core, residual_tcb, ledger_blake3 })
    }

    pub fn from_authenticated(
        receipt: &ReleaseReceipt,
        manifest: Option<&VerifiedSpecProfileManifest>,
        context: BoundaryObligationContext,
        vermilion_core: VermilionCoreBoundarySummary,
        residual_tcb: ResidualTcbDisclosure,
    ) -> Result<Self, ReleaseDenial> {
        let bound = ClaimBoundLedgerContext::bind_inner(receipt, manifest, context, false)?;
        Self::from_claim_bound(bound, vermilion_core, residual_tcb)
    }

    /// Legacy compatibility path for Wave 6-13 E2E `certify_option_b` proofs whose receipts carry
    /// `StatementChecked`/`LegacyCallerSupplied`; still enforces `manifest` presence and exact
    /// recomputed `Subject::OptionBVerifiedExport::claim_id` equality.
    #[doc(hidden)]
    pub fn from_authenticated_legacy_statement(
        receipt: &ReleaseReceipt,
        _legacy_token: LegacyStatementToken,
        manifest: Option<&VerifiedSpecProfileManifest>,
        context: BoundaryObligationContext,
        vermilion_core: VermilionCoreBoundarySummary,
        residual_tcb: ResidualTcbDisclosure,
    ) -> Result<Self, ReleaseDenial> {
        let bound = ClaimBoundLedgerContext::bind_inner(receipt, manifest, context, true)?;
        Self::from_claim_bound(bound, vermilion_core, residual_tcb)
    }

    pub fn schema(&self) -> &str { &self.schema }
    pub fn identity(&self) -> &FourLayerIdentity { &self.identity }
    pub const fn verification_tier(&self) -> VerificationTier { self.verification_tier }
    pub fn proven(&self) -> &ProvenObligation { &self.proven }
    pub fn permitted_axioms(&self) -> &[PinnedAxiomEntry] { &self.permitted_axioms }
    pub fn declared_axioms(&self) -> &[String] { &self.declared_axioms }
    pub fn vermilion_core(&self) -> &VermilionCoreBoundarySummary { &self.vermilion_core }
    pub fn residual_tcb(&self) -> &ResidualTcbDisclosure { &self.residual_tcb }
    pub fn ledger_blake3(&self) -> &str { &self.ledger_blake3 }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawBoundaryAuditLedger {
    schema: String,
    identity: FourLayerIdentity,
    verification_tier: VerificationTier,
    proven: ProvenObligation,
    permitted_axioms: Vec<PinnedAxiomEntry>,
    declared_axioms: Vec<String>,
    vermilion_core: VermilionCoreBoundarySummary,
    residual_tcb: ResidualTcbDisclosure,
    ledger_blake3: String,
}

/// Offline format-, policy-, axiom-pin-, and canonical-digest-verified ledger witness (`Serialize` ONLY).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedBoundaryLedger {
    offline_digest_verified_only: bool,
    live_replayed: bool,
    schema: String,
    identity: FourLayerIdentity,
    verification_tier: VerificationTier,
    proven: ProvenObligation,
    permitted_axioms: Vec<PinnedAxiomEntry>,
    declared_axioms: Vec<String>,
    vermilion_core: VermilionCoreBoundarySummary,
    residual_tcb: ResidualTcbDisclosure,
    ledger_blake3: String,
}

impl VerifiedBoundaryLedger {
    pub const fn is_offline_digest_verified_only(&self) -> bool { self.offline_digest_verified_only }
    pub const fn is_live_replayed(&self) -> bool { self.live_replayed }
    pub fn schema(&self) -> &str { &self.schema }
    pub fn identity(&self) -> &FourLayerIdentity { &self.identity }
    pub const fn verification_tier(&self) -> VerificationTier { self.verification_tier }
    pub fn proven(&self) -> &ProvenObligation { &self.proven }
    pub fn permitted_axioms(&self) -> &[PinnedAxiomEntry] { &self.permitted_axioms }
    pub fn declared_axioms(&self) -> &[String] { &self.declared_axioms }
    pub fn vermilion_core(&self) -> &VermilionCoreBoundarySummary { &self.vermilion_core }
    pub fn residual_tcb(&self) -> &ResidualTcbDisclosure { &self.residual_tcb }
    pub fn ledger_blake3(&self) -> &str { &self.ledger_blake3 }
}

/// Fail-closed re-validator for serialized `"noble-boundary-ledger/v1"` JSON.
pub fn verify_boundary_ledger_json(raw_json: &str) -> Result<VerifiedBoundaryLedger, ReleaseDenial> {
    let val = parse_strict_obj(raw_json, E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY, E_BOUNDARY_LEDGER_INVALID_JSON, "boundary ledger")?;
    let raw: RawBoundaryAuditLedger = serde_json::from_value(val).map_err(|e| {
        let msg = e.to_string();
        let code = if msg.contains("unknown field") { E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD } else { E_BOUNDARY_LEDGER_INVALID_JSON };
        bl_err(code, format!("boundary ledger JSON error: {msg}"))
    })?;
    let RawBoundaryAuditLedger {
        schema, identity, verification_tier, proven,
        permitted_axioms, declared_axioms, vermilion_core, residual_tcb, ledger_blake3,
    } = raw;

    if schema != BOUNDARY_LEDGER_SCHEMA {
        return Err(bl_err(E_BOUNDARY_LEDGER_SCHEMA_MISMATCH, format!("unexpected schema `{schema}`")));
    }
    for (h, f) in [
        (identity.spec_id.as_str(), "identity.spec_id"), (identity.contract_id.as_str(), "identity.contract_id"),
        (identity.abi_id.as_str(), "identity.abi_id"), (identity.artifact_blake3.as_str(), "identity.artifact_blake3"),
        (identity.ssa_blake3.as_str(), "identity.ssa_blake3"), (proven.claim_id.as_str(), "proven.claim_id"),
        (proven.receipt_blake3.as_str(), "proven.receipt_blake3"), (ledger_blake3.as_str(), "ledger_blake3"),
    ] {
        let _ = validate_lower_hex_32(h, f)?;
    }
    if let Some(ref mhex) = proven.manifest_blake3 { let _ = validate_lower_hex_32(mhex, "proven.manifest_blake3")?; }
    if !VALID_SUBJECT_KINDS.contains(&proven.subject_kind.as_str()) || proven.target_theorem.trim().is_empty() {
        return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "invalid proven.subject_kind or empty target_theorem"));
    }
    let _ = VerificationDepth::parse_strict(&proven.verification_depth).map_err(|e| bl_err(E_BOUNDARY_LEDGER_RECEIPT_MISMATCH, e.message))?;
    if let Some(ref sa) = proven.statement_authority { let _ = OptionBStatementAuthority::parse_strict(sa).map_err(|e| bl_err(E_BOUNDARY_LEDGER_RECEIPT_MISMATCH, e.message))?; }
    if proven.trust_model != RELEASE_TRUST_MODEL
        || proven.nanoda_stack_size_bytes != RELEASE_NANODA_STACK_BYTES
        || !proven.con_ron_passed
        || !proven.leanchecker_paranoid_passed
    {
        return Err(bl_err(E_BOUNDARY_LEDGER_RECEIPT_MISMATCH, "proven obligation violates strict triple-kernel policy"));
    }
    if permitted_axioms != compiled_in_permitted_axiom_entries() {
        return Err(bl_err(E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH, "permitted_axioms disagrees with compiled-in Lean 4.35 Merkle pins"));
    }
    for ax in &declared_axioms {
        if !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(bl_err(E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM, format!("unpermitted axiom `{ax}`")));
        }
    }
    validate_vermilion_summary(&vermilion_core)?;
    if residual_tcb.vermilion_core_zero_smt_discharge_modules != vermilion_core.zero_smt_discharge_modules {
        return Err(bl_err(E_BOUNDARY_LEDGER_INVALID_INPUT, "residual_tcb.vermilion_core_zero_smt_discharge_modules disagrees with vermilion_core"));
    }
    let recomputed = compute_boundary_ledger_blake3(&BoundaryLedgerDigestInput {
        schema: &schema, identity: &identity, verification_tier, proven: &proven,
        permitted_axioms: &permitted_axioms, declared_axioms: &declared_axioms,
        vermilion_core: &vermilion_core, residual_tcb: &residual_tcb,
    });
    if recomputed != ledger_blake3 {
        return Err(bl_err(E_BOUNDARY_LEDGER_DIGEST_MISMATCH, format!("ledger_blake3 mismatch: stored `{ledger_blake3}`, recomputed `{recomputed}`")));
    }
    Ok(VerifiedBoundaryLedger {
        offline_digest_verified_only: true, live_replayed: false,
        schema, identity, verification_tier, proven, permitted_axioms, declared_axioms, vermilion_core, residual_tcb, ledger_blake3,
    })
}

/// Honest offline boundary audit report (`admitted: false`, `live_replayed: false`, `Serialize` ONLY).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OfflineBoundaryAuditReport {
    schema: String,
    status: String,
    admitted: bool,
    live_replayed: bool,
    all_expected_pins_supplied: bool,
    pinned_fields: Vec<&'static str>,
    subject_kind: String,
    trust_model: String,
    artifact_blake3: String,
    claim_id: String,
    receipt_blake3: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize,
    permitted_axioms: Vec<PinnedAxiomEntry>,
    declared_axioms: Vec<String>,
    vermilion_core: Option<VermilionCoreBoundarySummary>,
    note: String,
}

impl OfflineBoundaryAuditReport {
    pub fn schema(&self) -> &str { &self.schema }
    pub fn status(&self) -> &str { &self.status }
    pub const fn is_admitted(&self) -> bool { self.admitted }
    pub const fn is_live_replayed(&self) -> bool { self.live_replayed }
    pub const fn all_expected_pins_supplied(&self) -> bool { self.all_expected_pins_supplied }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn claim_id(&self) -> &str { &self.claim_id }
    pub fn vermilion_core(&self) -> Option<&VermilionCoreBoundarySummary> { self.vermilion_core.as_ref() }
}

/// Fail-closed offline audit of an [`UntrustedReceipt`] via [`UntrustedReceipt::revalidate_against`].
/// Emits honest `admitted: false, live_replayed: false` — NEVER mints an admitted ledger!
pub fn audit_untrusted_receipt_offline(
    receipt: &UntrustedReceipt,
    policy: &ReleasePolicy,
    expected_artifact_blake3: Option<[u8; 32]>,
    expected_claim_id: Option<[u8; 32]>,
    vermilion_core: Option<VermilionCoreBoundarySummary>,
) -> Result<OfflineBoundaryAuditReport, ReleaseDenial> {
    if let Some(ref vc) = vermilion_core { validate_vermilion_summary(vc)?; }
    let mut pinned_fields = Vec::new();
    let exp_artifact = match expected_artifact_blake3 {
        Some(a) => { pinned_fields.push("artifact_blake3"); a }
        None => decode_hex_32(&receipt.artifact_blake3, "artifact_blake3")?,
    };
    let exp_claim = match expected_claim_id {
        Some(c) => { pinned_fields.push("claim_id"); c }
        None => decode_hex_32(&receipt.claim_id, "claim_id")?,
    };
    let validated = receipt.revalidate_against(policy, exp_artifact, exp_claim)?;
    let declared_axioms: Vec<String> = receipt.axioms.iter().cloned().collect::<BTreeSet<_>>().into_iter().collect();
    Ok(OfflineBoundaryAuditReport {
        schema: OFFLINE_BOUNDARY_AUDIT_SCHEMA.to_string(),
        status: "format_validated_unreplayed".to_string(),
        admitted: false,
        live_replayed: validated.is_live_replayed(),
        all_expected_pins_supplied: expected_artifact_blake3.is_some() && expected_claim_id.is_some(),
        pinned_fields,
        subject_kind: validated.subject_kind().to_string(),
        trust_model: validated.trust_model().to_string(),
        artifact_blake3: validated.artifact_blake3_hex(),
        claim_id: validated.claim_id_hex(),
        receipt_blake3: validated.receipt_blake3().to_string(),
        source_closure_blake3: validated.source_closure_blake3().to_string(),
        base_closure_blake3: validated.base_closure_blake3().to_string(),
        nanoda_stack_size_bytes: receipt.nanoda_stack_size_bytes,
        con_ron_declarations_checked: validated.con_ron_declarations_checked(),
        permitted_axioms: compiled_in_permitted_axiom_entries(),
        declared_axioms,
        vermilion_core,
        note: "Offline UntrustedReceipt revalidation only (admitted=false, live_replayed=false); admitted noble-boundary-ledger/v1 ledgers require live triple-kernel ReleaseReceipt.".to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pqc_lms::{
        canonical_spec_manifest_signing_message, LmsKeypair, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
    };
    use crate::release::receipt::RELEASE_RECEIPT_SCHEMA;
    use crate::release::spec_manifest::{
        compute_spec_profile_manifest_blake3, verify_spec_profile_manifest, HardeningPolicy,
        SpecProfileIdentityInput, UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
    };

    fn make_valid_untrusted_receipt_with_meta(
        artifact: [u8; 32],
        claim: [u8; 32],
        sem_closure: [u8; 32],
        depth: Option<VerificationDepth>,
        authority: Option<OptionBStatementAuthority>,
    ) -> UntrustedReceipt {
        let policy = ReleasePolicy::pinned_435();
        let artifact_hex = hex32(&artifact);
        let claim_hex = hex32(&claim);
        let source_hex = hex32(&sem_closure);
        let base_hex = hex32(&sem_closure);
        let export_hex = hex32(blake3::hash(b"boundary-ledger-test-export").as_bytes());
        let axioms = vec!["propext".to_string(), "Quot.sound".to_string()];
        let receipt_blake3 = crate::release::receipt::compute_receipt_blake3_with_metadata(
            crate::release::receipt::ReceiptDigestInput {
                schema: RELEASE_RECEIPT_SCHEMA,
                subject_kind: "option_b_verified_export",
                trust_model: policy.expected_trust_model.as_str(),
                artifact_blake3: artifact_hex.as_str(),
                claim_id: claim_hex.as_str(),
                source_closure_blake3: source_hex.as_str(),
                base_closure_blake3: base_hex.as_str(),
                export_blake3: export_hex.as_str(),
                lean_binary_sha256: policy.expected_lean_binary_sha256.as_str(),
                libleanshared_sha256: policy.expected_libleanshared_sha256.as_str(),
                leanexport_sha256: policy.expected_leanexport_sha256.as_str(),
                nanoda_sha256: policy.expected_nanoda_sha256.as_str(),
                nanoda_stack_size_bytes: policy.required_nanoda_stack_size_bytes,
                con_ron_sha256: policy.expected_con_ron_sha256.as_str(),
                con_ron_declarations_checked: 128,
                leanchecker_paranoid_sha256: policy.expected_leanchecker_paranoid_sha256.as_str(),
                axioms: &axioms,
            },
            depth,
            authority,
        );

        UntrustedReceipt {
            schema: RELEASE_RECEIPT_SCHEMA.to_string(),
            subject_kind: "option_b_verified_export".to_string(),
            trust_model: policy.expected_trust_model,
            verification_depth: depth.map(|d| d.as_str().to_string()),
            statement_authority: authority.map(|a| a.as_str().to_string()),
            certified_bound_blake3: None,
            artifact_blake3: artifact_hex,
            claim_id: claim_hex,
            source_closure_blake3: source_hex,
            base_closure_blake3: base_hex,
            export_blake3: export_hex,
            lean_binary_sha256: policy.expected_lean_binary_sha256,
            libleanshared_sha256: policy.expected_libleanshared_sha256,
            leanexport_sha256: policy.expected_leanexport_sha256,
            nanoda_sha256: policy.expected_nanoda_sha256,
            nanoda_stack_size_bytes: policy.required_nanoda_stack_size_bytes,
            con_ron_sha256: policy.expected_con_ron_sha256,
            con_ron_declarations_checked: 128,
            leanchecker_paranoid_sha256: policy.expected_leanchecker_paranoid_sha256,
            axioms,
            receipt_blake3,
        }
    }

    fn make_valid_untrusted_receipt(artifact: [u8; 32], claim: [u8; 32], sem_closure: [u8; 32]) -> UntrustedReceipt {
        make_valid_untrusted_receipt_with_meta(
            artifact,
            claim,
            sem_closure,
            Some(VerificationDepth::CompilationVerified),
            Some(OptionBStatementAuthority::ConsumerGenerated),
        )
    }

    #[test]
    fn boundary_ledger_from_authenticated_roundtrip_and_tamper_kills() {
        let spec_id = *blake3::hash(b"bl-spec").as_bytes();
        let contract_id = *blake3::hash(b"bl-contract").as_bytes();
        let abi_id = *blake3::hash(b"bl-abi").as_bytes();
        let ssa_b3 = *blake3::hash(b"bl-ssa").as_bytes();
        let artifact = *blake3::hash(b"bl-artifact").as_bytes();
        let sem_b3 = *blake3::hash(b"bl-sem").as_bytes();
        let ast_b3 = *blake3::hash(b"bl-ast").as_bytes();
        let target_theorem = "NobleKeccakF1600FullByteProof.keccakF1600_sw_pcc_sound".to_string();
        let claim = Subject::OptionBVerifiedExport {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3: ssa_b3,
            artifact_blake3: artifact,
            theorem_name: target_theorem.clone(),
            target_theorem_ast_blake3: ast_b3,
        }
        .claim_id(&sem_b3);

        let receipt = ReleaseReceipt::from_untrusted_for_test(make_valid_untrusted_receipt(artifact, claim, sem_b3));

        let mut kp = LmsKeypair::from_seed_deterministic([0x31u8; 16], *blake3::hash(b"bl-kp").as_bytes());
        let manifest_b3 = compute_spec_profile_manifest_blake3(&SpecProfileIdentityInput {
            spec_id,
            contract_id,
            abi_id,
            semantics_closure_blake3: sem_b3,
            target_theorem_ast_blake3: ast_b3,
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: 4096,
            max_unverified_rx_bytes: 0,
            hardening_policy: HardeningPolicy::strict_all(),
        });
        let msg = canonical_spec_manifest_signing_message(&manifest_b3, &spec_id, &contract_id, &abi_id);
        let sig = kp.sign_lms_message_for_key(1, [0x42u8; 32], &msg).expect("sign manifest");
        let untrusted_manifest = UntrustedSpecProfileManifest {
            schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
            spec_id: hex32(&spec_id),
            contract_id: hex32(&contract_id),
            abi_id: hex32(&abi_id),
            semantics_closure_blake3: hex32(&sem_b3),
            target_theorem_ast_blake3: hex32(&ast_b3),
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: 4096,
            max_unverified_rx_bytes: 0,
            hardening_policy: HardeningPolicy::strict_all(),
            manifest_blake3: hex32(&manifest_b3),
            signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
            lms_signature_hex: sig.to_hex(),
            display_metadata: None,
        };
        let manifest = verify_spec_profile_manifest(&untrusted_manifest, &kp.public_key(), &[])
            .expect("verified manifest");

        let vermilion = VermilionCoreBoundarySummary {
            status: "fully_verified_lean4_kernel_checked".to_string(),
            all_target_modules_fully_verified: true,
            z3_used_for_lean_verified_obligations: None,
            solver_provenance_status: "measured_no_smt_discharge".to_string(),
            zero_smt_discharge_modules: vec![
                "elf64_loader".to_string(),
                "extent_math".to_string(),
                "interval_math".to_string(),
            ],
            total_obligations: 680,
            passed_obligations: 680,
            audited_verified_functions: 57,
            audited_verified_obligations: 680,
        };
        let residual = ResidualTcbDisclosure {
            unverified_text_bytes: 0,
            isa_required: vec!["x86_64".to_string(), "AVX2".to_string()],
            vermilion_core_zero_smt_discharge_modules: Vec::new(),
            residual_assumptions: vec!["x86-64 hardware silicon execution".to_string()],
        };
        let ctx = BoundaryObligationContext {
            spec_id,
            contract_id,
            abi_id,
            ssa_blake3: ssa_b3,
            target_theorem: "NobleKeccakF1600FullByteProof.keccakF1600_sw_pcc_sound".to_string(),
            verification_tier: VerificationTier::T1NativeBytes,
            preflight: PreflightEvidence::Checked(VerifiedPreflightToken::from_verified_receipt(&receipt)),
        };

        let ledger1 = BoundaryAuditLedger::from_authenticated(
            &receipt,
            Some(&manifest),
            ctx.clone(),
            vermilion.clone(),
            residual.clone(),
        )
        .expect("build ledger1");
        let ledger2 = BoundaryAuditLedger::from_authenticated(
            &receipt,
            Some(&manifest),
            ctx,
            vermilion,
            residual,
        )
        .expect("build ledger2");
        assert_eq!(ledger1.ledger_blake3(), ledger2.ledger_blake3());
        assert_eq!(ledger1.schema(), BOUNDARY_LEDGER_SCHEMA);
        assert_eq!(ledger1.permitted_axioms().len(), 3);
        assert_eq!(
            ledger1.residual_tcb().vermilion_core_zero_smt_discharge_modules,
            vec!["elf64_loader", "extent_math", "interval_math"]
        );

        let json = serde_json::to_string_pretty(&ledger1).expect("serialize ledger");
        let verified = verify_boundary_ledger_json(&json).expect("verify serialized ledger");
        assert_eq!(verified.ledger_blake3(), ledger1.ledger_blake3());
        assert!(verified.is_offline_digest_verified_only());
        assert!(!verified.is_live_replayed());

        // 1-byte tamper on `unverified_text_bytes` -> E_BOUNDARY_LEDGER_DIGEST_MISMATCH
        let tampered = json.replace("\"unverified_text_bytes\": 0", "\"unverified_text_bytes\": 1");
        let err = verify_boundary_ledger_json(&tampered).expect_err("tampered ledger must fail");
        assert_eq!(err.code, E_BOUNDARY_LEDGER_DIGEST_MISMATCH);

        // Manifest identity mismatch -> E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
        let bad_ctx = BoundaryObligationContext {
            spec_id: [0x99u8; 32],
            contract_id,
            abi_id,
            ssa_blake3: ssa_b3,
            target_theorem: "thm".to_string(),
            verification_tier: VerificationTier::T1NativeBytes,
            preflight: PreflightEvidence::Checked(VerifiedPreflightToken::from_verified_receipt(&receipt)),
        };
        let err = BoundaryAuditLedger::from_authenticated(
            &receipt,
            Some(&manifest),
            bad_ctx,
            VermilionCoreBoundarySummary::none_reported(),
            ResidualTcbDisclosure {
                unverified_text_bytes: 0,
                isa_required: vec![],
                vermilion_core_zero_smt_discharge_modules: vec![],
                residual_assumptions: vec![],
            },
        )
        .expect_err("manifest mismatch must fail");
        assert_eq!(err.code, E_BOUNDARY_LEDGER_RECEIPT_MISMATCH);

        // P2-2: Manifest semantics_closure_blake3 mismatch against receipt closure MUST fail closed!
        let mismatched_sem_receipt = ReleaseReceipt::from_untrusted_for_test(
            make_valid_untrusted_receipt(artifact, claim, *blake3::hash(b"wrong-sem").as_bytes()),
        );
        let good_ctx = BoundaryObligationContext {
            spec_id,
            contract_id,
            abi_id,
            ssa_blake3: ssa_b3,
            target_theorem: target_theorem.clone(),
            verification_tier: VerificationTier::T1NativeBytes,
            preflight: PreflightEvidence::Checked(VerifiedPreflightToken::from_verified_receipt(&receipt)),
        };
        let err_sem = BoundaryAuditLedger::from_authenticated(
            &mismatched_sem_receipt,
            Some(&manifest),
            good_ctx.clone(),
            VermilionCoreBoundarySummary::none_reported(),
            ResidualTcbDisclosure {
                unverified_text_bytes: 0,
                isa_required: vec![],
                vermilion_core_zero_smt_discharge_modules: vec![],
                residual_assumptions: vec![],
            },
        )
        .expect_err("semantics_closure_blake3 mismatch must fail closed");
        assert_eq!(err_sem.code, E_BOUNDARY_LEDGER_RECEIPT_MISMATCH);

        // P2-2: validate_vermilion_summary rejects all_target_modules_fully_verified=true with 0 obligations
        // or audited_verified_obligations < total_obligations.
        for bad_vc in [
            VermilionCoreBoundarySummary {
                status: "fully_verified_lean4_kernel_checked".to_string(),
                all_target_modules_fully_verified: true,
                z3_used_for_lean_verified_obligations: None,
                solver_provenance_status: "measured_no_smt_discharge".to_string(),
                zero_smt_discharge_modules: vec!["extent_math".to_string()],
                total_obligations: 0,
                passed_obligations: 0,
                audited_verified_functions: 0,
                audited_verified_obligations: 0,
            },
            VermilionCoreBoundarySummary {
                status: "fully_verified_lean4_kernel_checked".to_string(),
                all_target_modules_fully_verified: true,
                z3_used_for_lean_verified_obligations: None,
                solver_provenance_status: "measured_no_smt_discharge".to_string(),
                zero_smt_discharge_modules: vec!["extent_math".to_string()],
                total_obligations: 100,
                passed_obligations: 100,
                audited_verified_functions: 10,
                audited_verified_obligations: 99,
            },
            VermilionCoreBoundarySummary {
                status: "fully_verified_lean4_kernel_checked".to_string(),
                all_target_modules_fully_verified: true,
                z3_used_for_lean_verified_obligations: None,
                solver_provenance_status: "measured_no_smt_discharge".to_string(),
                zero_smt_discharge_modules: vec!["extent_math".to_string()],
                total_obligations: 100,
                passed_obligations: 99,
                audited_verified_functions: 10,
                audited_verified_obligations: 99,
            },
        ] {
            let err_vc = BoundaryAuditLedger::from_authenticated(
                &receipt,
                Some(&manifest),
                good_ctx.clone(),
                bad_vc,
                ResidualTcbDisclosure {
                    unverified_text_bytes: 0,
                    isa_required: vec![],
                    vermilion_core_zero_smt_discharge_modules: vec!["extent_math".to_string()],
                    residual_assumptions: vec![],
                },
            )
            .expect_err("inconsistent all_target_modules_fully_verified must fail closed");
            assert_eq!(err_vc.code, E_BOUNDARY_LEDGER_INVALID_INPUT);
        }

        // P1-2 Exploit 1: Kernel A receipt paired with Kernel B manifest & context (same semantics_closure_blake3!)
        let spec_b = *blake3::hash(b"bl-spec-kernel-b").as_bytes();
        let contract_b = *blake3::hash(b"bl-contract-kernel-b").as_bytes();
        let abi_b = *blake3::hash(b"bl-abi-kernel-b").as_bytes();
        let ast_b = *blake3::hash(b"bl-ast-kernel-b").as_bytes();
        let manifest_b_b3 = compute_spec_profile_manifest_blake3(&SpecProfileIdentityInput {
            spec_id: spec_b,
            contract_id: contract_b,
            abi_id: abi_b,
            semantics_closure_blake3: sem_b3,
            target_theorem_ast_blake3: ast_b,
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: 4096,
            max_unverified_rx_bytes: 0,
            hardening_policy: HardeningPolicy::strict_all(),
        });
        let msg_b = canonical_spec_manifest_signing_message(&manifest_b_b3, &spec_b, &contract_b, &abi_b);
        let sig_b = kp.sign_lms_message_for_key(2, [0x43u8; 32], &msg_b).expect("sign manifest B");
        let manifest_b = verify_spec_profile_manifest(
            &UntrustedSpecProfileManifest {
                schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
                spec_id: hex32(&spec_b),
                contract_id: hex32(&contract_b),
                abi_id: hex32(&abi_b),
                semantics_closure_blake3: hex32(&sem_b3),
                target_theorem_ast_blake3: hex32(&ast_b),
                allowed_sw_imports: Vec::new(),
                max_stack_bytes: 4096,
                max_unverified_rx_bytes: 0,
                hardening_policy: HardeningPolicy::strict_all(),
                manifest_blake3: hex32(&manifest_b_b3),
                signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
                lms_signature_hex: sig_b.to_hex(),
                display_metadata: None,
            },
            &kp.public_key(),
            &[],
        )
        .expect("verified manifest B");
        let ctx_b = BoundaryObligationContext {
            spec_id: spec_b,
            contract_id: contract_b,
            abi_id: abi_b,
            ssa_blake3: *blake3::hash(b"bl-ssa-kernel-b").as_bytes(),
            target_theorem: "KernelB.pcc_sound".to_string(),
            verification_tier: VerificationTier::T1NativeBytes,
            preflight: PreflightEvidence::Checked(VerifiedPreflightToken::from_verified_receipt(&receipt)),
        };
        let empty_res = ResidualTcbDisclosure {
            unverified_text_bytes: 0,
            isa_required: vec![],
            vermilion_core_zero_smt_discharge_modules: vec![],
            residual_assumptions: vec![],
        };
        let err_swap = BoundaryAuditLedger::from_authenticated(
            &receipt,
            Some(&manifest_b),
            ctx_b,
            VermilionCoreBoundarySummary::none_reported(),
            empty_res.clone(),
        )
        .expect_err("Kernel A receipt paired with Kernel B manifest/context MUST fail closed");
        assert_eq!(err_swap.code, E_BOUNDARY_LEDGER_RECEIPT_MISMATCH);

        // P1-2 Exploit 2: option_b_verified_export with manifest=None MUST fail closed!
        let err_no_manifest = BoundaryAuditLedger::from_authenticated(
            &receipt,
            None,
            good_ctx.clone(),
            VermilionCoreBoundarySummary::none_reported(),
            empty_res.clone(),
        )
        .expect_err("option_b_verified_export without manifest MUST fail closed");
        assert_eq!(err_no_manifest.code, E_BOUNDARY_LEDGER_RECEIPT_MISMATCH);

        // P1-2 Exploit 3: StatementChecked or LegacyCallerSupplied receipt MUST fail closed!
        let rcpt_stmt = ReleaseReceipt::from_untrusted_for_test(make_valid_untrusted_receipt_with_meta(
            artifact, claim, sem_b3,
            Some(VerificationDepth::StatementChecked),
            Some(OptionBStatementAuthority::ConsumerGenerated),
        ));
        assert_eq!(
            BoundaryAuditLedger::from_authenticated(
                &rcpt_stmt, Some(&manifest), good_ctx.clone(),
                VermilionCoreBoundarySummary::none_reported(), empty_res.clone(),
            ).unwrap_err().code,
            E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
        );
        let rcpt_legacy = ReleaseReceipt::from_untrusted_for_test(make_valid_untrusted_receipt_with_meta(
            artifact, claim, sem_b3,
            Some(VerificationDepth::CompilationVerified),
            Some(OptionBStatementAuthority::LegacyCallerSupplied),
        ));
        assert_eq!(
            BoundaryAuditLedger::from_authenticated(
                &rcpt_legacy, Some(&manifest), good_ctx.clone(),
                VermilionCoreBoundarySummary::none_reported(), empty_res.clone(),
            ).unwrap_err().code,
            E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
        );

        // Compile-time ClaimBoundLedgerContext::bind + BoundaryAuditLedger::from_claim_bound:
        let bound_ctx = ClaimBoundLedgerContext::bind(&receipt, &manifest, good_ctx.clone())
            .expect("exact matching receipt+manifest+context mints ClaimBoundLedgerContext");
        assert_eq!(bound_ctx.proven().claim_id, hex32(&claim));
        let ledger_from_bound = BoundaryAuditLedger::from_claim_bound(
            bound_ctx,
            VermilionCoreBoundarySummary::none_reported(),
            empty_res,
        )
        .expect("from_claim_bound succeeds on matching ClaimBoundLedgerContext");
        assert_eq!(ledger_from_bound.proven().claim_id, hex32(&claim));

        // Mismatched Kernel-B manifest or legacy/statement_checked receipt CANNOT mint ClaimBoundLedgerContext:
        let ctx_b_check = BoundaryObligationContext {
            spec_id: spec_b,
            contract_id: contract_b,
            abi_id: abi_b,
            ssa_blake3: *blake3::hash(b"bl-ssa-kernel-b").as_bytes(),
            target_theorem: "KernelB.pcc_sound".to_string(),
            verification_tier: VerificationTier::T1NativeBytes,
            preflight: PreflightEvidence::Checked(VerifiedPreflightToken::from_verified_receipt(&receipt)),
        };
        assert_eq!(
            ClaimBoundLedgerContext::bind(&receipt, &manifest_b, ctx_b_check)
                .unwrap_err()
                .code,
            E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
        );
        assert_eq!(
            ClaimBoundLedgerContext::bind(&rcpt_stmt, &manifest, good_ctx.clone())
                .unwrap_err()
                .code,
            E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
        );
        assert_eq!(
            ClaimBoundLedgerContext::bind(&rcpt_legacy, &manifest, good_ctx.clone())
                .unwrap_err()
                .code,
            E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
        );

        // [R2-P1-11] LegacyStatementToken rejects non-legacy consumer receipt; binds depth & authority into ledger_blake3!
        assert_eq!(
            LegacyStatementToken::from_legacy_receipt(&receipt).unwrap_err().code,
            E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
        );
        let legacy_tok = LegacyStatementToken::from_legacy_receipt(&rcpt_legacy)
            .expect("legacy receipt mints LegacyStatementToken");
        let legacy_ledger = BoundaryAuditLedger::from_authenticated_legacy_statement(
            &rcpt_legacy,
            legacy_tok,
            Some(&manifest),
            good_ctx,
            VermilionCoreBoundarySummary::none_reported(),
            ResidualTcbDisclosure {
                unverified_text_bytes: 0,
                isa_required: vec![],
                vermilion_core_zero_smt_discharge_modules: vec![],
                residual_assumptions: vec![],
            },
        )
        .expect("legacy ledger succeeds with LegacyStatementToken");
        assert_eq!(legacy_ledger.proven().statement_authority.as_deref(), Some("legacy_caller_supplied"));
        let legacy_json = serde_json::to_string_pretty(&legacy_ledger).unwrap();
        assert!(verify_boundary_ledger_json(&legacy_json).is_ok());
        let forged_auth = legacy_json.replace("\"legacy_caller_supplied\"", "\"consumer_generated\"");
        assert_eq!(
            verify_boundary_ledger_json(&forged_auth).unwrap_err().code,
            E_BOUNDARY_LEDGER_DIGEST_MISMATCH
        );
    }
}
