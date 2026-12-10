#![forbid(unsafe_code)]
//! Option A R5 Static-PVH Admission Authority: `VerifiedDossierApproval`, `VerifiedR5BootAudit`,
//! `ReplayedKernelClaim`, `AdmittedEntry`, `AdmittedOsImage`, and `StaticPvhAdmissionExt`.
//!
//! Relocated from `noble-pcc::loader_image` during Wave 15 TCB Diet Phase 8 so core `noble-pcc`
//! stays Option-B-only.

use std::fs;
use std::path::Path;

use noble_pcc_core::elf64_loader::PF_X;
use noble_pcc_core::interval_math::{
    compute_unverified_exec_bytes, merge_sorted_intervals_in_place, validate_canonical_intervals,
    HalfOpenInterval,
};
use noble_pcc_core::pvh_pt_audit::{R5BootFacts, StaticPvhBootLayout};

pub use noble_pcc::loader_image::{
    verify_lms_signed_dossier_approval, DynamicCarrier, FileOffset, ImageOffset, LoaderImage,
    LoaderImageError, PhysAddr, RxRange, StaticPvh, UntrustedLmsDossierApproval,
    VerifiedLmsDossierApproval, VirtAddr, E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH,
    E_LOADER_ELF_HEADER, E_LOADER_EMPTY_RANGE, E_LOADER_IMAGE_MISMATCH,
    E_LOADER_INVALID_REPLAYED_CLAIM, E_LOADER_NON_FILE_BACKED_RX, E_LOADER_PHDR_PARSE,
    E_LOADER_PT_LOAD_GEOMETRY, E_LOADER_PVH_PHYSICAL_PLACEMENT, E_LOADER_R5_BOOT_AUDIT,
    E_LOADER_RANGE_FLAGS_MISMATCH, E_LOADER_RANGE_NOT_CONTAINED,
    E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC, E_PROFILE_DOSSIER_APPROVAL_INVALID,
    LMS_DOSSIER_APPROVAL_SCHEMA, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
    PINNED_STEP2_COMPOSED_AUTH_NVME_ABI_ID, PINNED_STEP2_COMPOSED_AUTH_NVME_CONTRACT_ID,
    PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3,
    PINNED_STEP2_COMPOSED_AUTH_NVME_LMS_APPROVAL_BLAKE3,
    PINNED_STEP2_COMPOSED_AUTH_NVME_LMS_PUBKEY_HEX, PINNED_STEP2_COMPOSED_AUTH_NVME_SPEC_ID,
    STEP2_COMPOSED_AUTH_NVME_LMS_APPROVAL_REL_PATH,
};

use crate::release::check::{
    decode_hex_32, ReleaseEvidence, Subject, COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM,
    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES, COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET,
    COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES,
};
use crate::release::custody::RELEASE_TRUST_MODEL;
use crate::release::receipt::ReleaseReceipt;

const REPLAYED_CLAIM_CERT_DOMAIN: &str = "noble-replayed-kernel-claim/v1";
const ADMITTED_OS_IMAGE_DOMAIN: &str = "noble-admitted-os-image/v1";

pub const E_LOADER_ENTRY_OUT_OF_RANGE: &str = "E_LOADER_ENTRY_OUT_OF_RANGE";
pub const E_LOADER_ENTRY_SYMBOL_MISMATCH: &str = "E_LOADER_ENTRY_SYMBOL_MISMATCH";
pub const E_LOADER_PROOF_ARTIFACT_MISMATCH: &str = "E_LOADER_PROOF_ARTIFACT_MISMATCH";
pub const E_LOADER_RANGE_BLAKE3_MISMATCH: &str = "E_LOADER_RANGE_BLAKE3_MISMATCH";
pub const E_LOADER_CLAIM_POLICY_MISMATCH: &str = "E_LOADER_CLAIM_POLICY_MISMATCH";
pub const E_LOADER_OBSERVATION_MODEL_MISMATCH: &str = "E_LOADER_OBSERVATION_MODEL_MISMATCH";
pub const E_LOADER_COMPOSITION_THEOREM_MISMATCH: &str = "E_LOADER_COMPOSITION_THEOREM_MISMATCH";
pub const E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE: &str = "E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE";
pub const E_LOADER_ASSUMPTION_MISMATCH: &str = "E_LOADER_ASSUMPTION_MISMATCH";
pub const E_LOADER_SLOT_VADDR_MISMATCH: &str = "E_LOADER_SLOT_VADDR_MISMATCH";
pub const E_LOADER_REL32_OUT_OF_RANGE: &str = "E_LOADER_REL32_OUT_OF_RANGE";
pub const E_PROFILE_MISSING_CONNECTED_OBLIGATION: &str = "E_PROFILE_MISSING_CONNECTED_OBLIGATION";
pub const E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED: &str =
    "E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED";
pub const E_PROFILE_BOOT_POLICY_MISMATCH: &str = "E_PROFILE_BOOT_POLICY_MISMATCH";
pub const E_PROFILE_EMPTY_SPEC: &str = "E_PROFILE_EMPTY_SPEC";
pub const E_PROFILE_UNEXPECTED_ENTRY: &str = "E_PROFILE_UNEXPECTED_ENTRY";
pub const E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED: &str = "E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED";
pub const E_PROFILE_COMPOSED_WITNESS_MISMATCH: &str = "E_PROFILE_COMPOSED_WITNESS_MISMATCH";
pub const E_PROFILE_DOSSIER_NOT_PINNED: &str = "E_PROFILE_DOSSIER_NOT_PINNED";
pub const E_PROFILE_GRAPH_CATALOG_UNVERIFIED: &str = "E_PROFILE_GRAPH_CATALOG_UNVERIFIED";

pub const PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3: &str =
    "6a36014a76e731c328929cf02eecca562e2d2d06c05bff2f787404acb79009f7";
pub const STEP2_COMPOSED_AUTH_NVME_APPROVAL_SCHEMA: &str =
    "noble-spec-dossier-human-approval/v1";
pub const STEP2_COMPOSED_AUTH_NVME_APPROVAL_SIGNATURE_KIND: &str =
    "detached_repository_approval_record_no_external_pk_key";
pub const STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH: &str =
    "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.approval.json";
pub const STEP2_COMPOSED_AUTH_NVME_DOSSIER_REL_PATH: &str =
    "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json";


/// Sealed, verified detached human-approval record over the frozen Step 2 dossier.
///
/// Strictly PRIVATE fields; ZERO `Deserialize` / `Default` derivations anywhere in `loader_image.rs`.
/// Minted ONLY by [`VerifiedDossierApproval::verify_step2_composed_nvme_approval_bytes`] or
/// [`VerifiedDossierApproval::verify_step2_composed_nvme_approval_path`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedDossierApproval {
    approval_blake3: [u8; 32],
    dossier_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    approved_by: String,
    approved_at_utc: String,
    signature_kind: String,
}

impl VerifiedDossierApproval {
    /// Verify raw bytes of `r5-composed-auth-nvme.v1.approval.json` against compiled-in Step 2
    /// dossier + detached-approval pins (strict exact key-set check; ZERO unknown fields;
    /// ZERO `..` wildcards; fail-closed on ANY mismatch).
    pub fn verify_step2_composed_nvme_approval_bytes(
        raw_bytes: &[u8],
    ) -> Result<Self, LoaderImageError> {
        let raw_hash = *blake3::hash(raw_bytes).as_bytes();
        let pinned_approval =
            decode_hex_32(PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3, "approval_blake3")
                .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        if raw_hash != pinned_approval {
            return Err(LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!(
                    "detached dossier approval BLAKE3 `{}` disagrees with compiled-in pin `{PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3}`",
                    blake3::Hash::from_bytes(raw_hash).to_hex()
                ),
            ));
        }

        let val: serde_json::Value = serde_json::from_slice(raw_bytes).map_err(|e| {
            LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!("malformed detached dossier approval JSON: {e}"),
            )
        })?;
        let obj = val.as_object().ok_or_else(|| {
            LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                "detached dossier approval JSON root must be an object",
            )
        })?;
        if obj.len() != 14 {
            return Err(LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!(
                    "detached dossier approval JSON must contain exactly 14 fields, got {}",
                    obj.len()
                ),
            ));
        }
        let req_str = |key: &str| -> Result<&str, LoaderImageError> {
            obj.get(key)
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    LoaderImageError::new(
                        E_PROFILE_DOSSIER_APPROVAL_INVALID,
                        format!("detached dossier approval missing/non-string field `{key}`"),
                    )
                })
        };
        let req_u64 = |key: &str| -> Result<u64, LoaderImageError> {
            obj.get(key)
                .and_then(serde_json::Value::as_u64)
                .ok_or_else(|| {
                    LoaderImageError::new(
                        E_PROFILE_DOSSIER_APPROVAL_INVALID,
                        format!("detached dossier approval missing/non-u64 field `{key}`"),
                    )
                })
        };
        let req_bool = |key: &str| -> Result<bool, LoaderImageError> {
            obj.get(key)
                .and_then(serde_json::Value::as_bool)
                .ok_or_else(|| {
                    LoaderImageError::new(
                        E_PROFILE_DOSSIER_APPROVAL_INVALID,
                        format!("detached dossier approval missing/non-bool field `{key}`"),
                    )
                })
        };

        let schema = req_str("schema")?;
        let dossier_path = req_str("dossier_path")?;
        let dossier_blake3 = req_str("dossier_blake3")?;
        let spec_id = req_str("spec_id")?;
        let contract_id = req_str("contract_id")?;
        let abi_id = req_str("abi_id")?;
        let frozen_commit = req_str("frozen_commit")?;
        let approved_by = req_str("approved_by")?;
        let approved_at_utc = req_str("approved_at_utc")?;
        let approval_channel = req_str("approval_channel")?;
        let signature_kind = req_str("signature_kind")?;
        let decision_table_rows = req_u64("decision_table_rows")?;
        let flush_requires_write = req_bool("flush_requires_write")?;
        let poll_cqe_ingress_16b_before_root_entry =
            req_bool("poll_cqe_ingress_16b_before_root_entry")?;

        if schema != STEP2_COMPOSED_AUTH_NVME_APPROVAL_SCHEMA
            || dossier_path != STEP2_COMPOSED_AUTH_NVME_DOSSIER_REL_PATH
            || dossier_blake3 != PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3
            || spec_id != PINNED_STEP2_COMPOSED_AUTH_NVME_SPEC_ID
            || contract_id != PINNED_STEP2_COMPOSED_AUTH_NVME_CONTRACT_ID
            || abi_id != PINNED_STEP2_COMPOSED_AUTH_NVME_ABI_ID
            || frozen_commit != "70c6266c"
            || approved_by != "Britton"
            || approved_at_utc != "2026-12-06T19:04:06Z"
            || approval_channel != "explicit_interactive_human_approval_before_wave1_dispatch"
            || signature_kind != STEP2_COMPOSED_AUTH_NVME_APPROVAL_SIGNATURE_KIND
            || decision_table_rows != 12
            || !flush_requires_write
            || !poll_cqe_ingress_16b_before_root_entry
        {
            return Err(LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                "detached dossier approval record fields disagree with frozen Step 2 policy",
            ));
        }

        let dossier_b3 = decode_hex_32(dossier_blake3, "dossier_blake3")
            .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        let spec_b3 = decode_hex_32(spec_id, "spec_id")
            .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        let contract_b3 = decode_hex_32(contract_id, "contract_id")
            .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        let abi_b3 = decode_hex_32(abi_id, "abi_id")
            .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;

        Ok(Self {
            approval_blake3: raw_hash,
            dossier_blake3: dossier_b3,
            spec_id: spec_b3,
            contract_id: contract_b3,
            abi_id: abi_b3,
            approved_by: approved_by.to_string(),
            approved_at_utc: approved_at_utc.to_string(),
            signature_kind: signature_kind.to_string(),
        })
    }

    /// Read and verify the detached Step 2 human approval JSON from disk.
    pub fn verify_step2_composed_nvme_approval_path(path: &Path) -> Result<Self, LoaderImageError> {
        let bytes = fs::read(path).map_err(|e| {
            LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!(
                    "failed reading detached dossier approval record `{}`: {e}",
                    path.display()
                ),
            )
        })?;
        Self::verify_step2_composed_nvme_approval_bytes(&bytes)
    }

    pub fn approval_blake3(&self) -> [u8; 32] {
        self.approval_blake3
    }

    pub fn dossier_blake3(&self) -> [u8; 32] {
        self.dossier_blake3
    }

    pub fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub fn approved_by(&self) -> &str {
        &self.approved_by
    }

    pub fn approved_at_utc(&self) -> &str {
        &self.approved_at_utc
    }

    pub fn signature_kind(&self) -> &str {
        &self.signature_kind
    }
}

/// Sealed proof-witness binding a Verus-verified [`R5BootFacts`] result strictly to one
/// immutable [`LoaderImage<StaticPvh>`] instance and generation.
///
/// Intentionally has strictly PRIVATE fields and does NOT implement `Deserialize` or `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedR5BootAudit {
    image_blake3: [u8; 32],
    image_generation: u64,
    facts: R5BootFacts,
}

impl VerifiedR5BootAudit {
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn facts(&self) -> R5BootFacts {
        self.facts
    }

    pub fn boot_entry_vaddr(&self) -> VirtAddr {
        VirtAddr(self.facts.boot_entry_vaddr)
    }

    pub fn boot_entry_paddr(&self) -> PhysAddr {
        PhysAddr(u64::from(self.facts.xen_phys32_entry))
    }

    pub fn pml4_vaddr(&self) -> VirtAddr {
        VirtAddr(self.facts.pml4_vaddr)
    }

    pub fn guard_vaddr(&self) -> VirtAddr {
        VirtAddr(self.facts.guard_vaddr)
    }

    pub fn initial_embedded_mappings_only(&self) -> bool {
        self.facts.initial_embedded_mappings_only
    }
}

/// Closed candidate-pinning policy for a required [`ProfileEntry`].
///
/// - [`Self::PinnedCandidate`] pins the slot to one exact candidate `(canonical_ssa_blake3,
///   artifact_blake3)`. Production R5 release profiles MUST use `PinnedCandidate` in both static
///   and live modes.
/// - [`Self::BehavioralContractOnly`] is reserved strictly for Step 3 candidate-parametric
///   connected obligations and is **UNCONDITIONALLY REFUSED** with
///   [`E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED`] at every admission/verification authority
///   constructor (`LoaderImage::<StaticPvh>::admit_entry`, `AdmittedOsImage::admit_static_pvh`,
///   and `run_verify_release_profile_with_spec`).
///
/// Intentionally does NOT implement `Deserialize` or `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CandidatePinPolicy {
    PinnedCandidate {
        expected_canonical_ssa_blake3: [u8; 32],
        expected_artifact_blake3: [u8; 32],
    },
    BehavioralContractOnly,
}

/// Pure, read-only policy-identity comparison witness returned by
/// [`ProfileEntry::matches_policy_identity`].
///
/// Strictly private fields; NO `Deserialize`, NO `Default`, and intentionally CANNOT convert to
/// [`AdmittedEntry`] or [`AdmittedOsImage`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyIdentityMatch {
    entry_symbol: String,
    entry_vaddr: u64,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    candidate_canonical_ssa_blake3: [u8; 32],
    candidate_artifact_blake3: [u8; 32],
    composition_theorem_name: String,
    candidate_pin: CandidatePinPolicy,
}

impl PolicyIdentityMatch {
    pub fn entry_symbol(&self) -> &str {
        &self.entry_symbol
    }

    pub fn entry_vaddr(&self) -> u64 {
        self.entry_vaddr
    }

    pub fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub fn candidate_canonical_ssa_blake3(&self) -> [u8; 32] {
        self.candidate_canonical_ssa_blake3
    }

    pub fn candidate_artifact_blake3(&self) -> [u8; 32] {
        self.candidate_artifact_blake3
    }

    pub fn composition_theorem_name(&self) -> &str {
        &self.composition_theorem_name
    }

    pub fn candidate_pin(&self) -> CandidatePinPolicy {
        self.candidate_pin
    }
}

/// Policy-selected required kernel slot inside a compiled-in release profile.
///
/// Exhaustively matched with ZERO `..` wildcards in [`ProfileEntry::matches_policy_identity`],
/// `LoaderImage::<StaticPvh>::admit_entry`, and `AdmittedOsImage::admit_static_pvh`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProfileEntry {
    pub entry_symbol: String,
    pub entry_vaddr: u64,
    pub expected_len: u64,
    pub expected_spec_id: [u8; 32],
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub candidate_pin: CandidatePinPolicy,
    pub required_source_observation_model: String,
    pub required_target_observation_model: String,
    pub required_composition_theorem: String,
    pub required_assumptions: Vec<String>,
    pub connected_proof_available: bool,
    pub missing_obligation_reason: Option<String>,
}

impl ProfileEntry {
    /// Pure, non-admission policy identity check comparing a sealed [`ReplayedKernelClaim`]
    /// against this [`ProfileEntry`] without minting any admission authority.
    ///
    /// - Enforces strict fixed-slot matching (`claim.slot_vaddr() == Some(self.entry_vaddr)`).
    /// - Under [`CandidatePinPolicy::PinnedCandidate`], checks exact candidate SSA & artifact digests.
    /// - Under [`CandidatePinPolicy::BehavioralContractOnly`], matches strictly on behavioral
    ///   4-layer identity `(spec_id, contract_id, abi_id)`, slot, observation models, composition
    ///   theorem, and assumptions — permitting multiple distinct candidates `(canonical_ssa_blake3,
    ///   artifact_blake3)` to match the same behavioral policy while NEVER minting `AdmittedEntry`
    ///   or `AdmittedOsImage`.
    pub fn matches_policy_identity(
        &self,
        claim: &ReplayedKernelClaim,
    ) -> Result<PolicyIdentityMatch, LoaderImageError> {
        let ProfileEntry {
            entry_symbol,
            entry_vaddr,
            expected_len,
            expected_spec_id,
            expected_contract_id,
            expected_abi_id,
            candidate_pin,
            required_source_observation_model,
            required_target_observation_model,
            required_composition_theorem,
            required_assumptions,
            connected_proof_available,
            missing_obligation_reason,
        } = self;

        if !*connected_proof_available {
            let detail = missing_obligation_reason
                .as_deref()
                .unwrap_or("connected source-to-bytes proof obligation is not yet discharged");
            return Err(LoaderImageError::new(
                E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                format!(
                    "policy entry `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B) lacks connected obligation: {detail}"
                ),
            ));
        }

        if claim.entry_symbol() != entry_symbol.as_str() {
            return Err(LoaderImageError::new(
                E_LOADER_ENTRY_SYMBOL_MISMATCH,
                format!(
                    "claim entry_symbol `{}` disagrees with required `{entry_symbol}`",
                    claim.entry_symbol()
                ),
            ));
        }

        match claim.slot_vaddr() {
            Some(claim_slot_va) if claim_slot_va == *entry_vaddr => {}
            Some(claim_slot_va) => {
                return Err(LoaderImageError::new(
                    E_LOADER_SLOT_VADDR_MISMATCH,
                    format!(
                        "claim bound to slot 0x{claim_slot_va:x} cannot match fixed slot 0x{entry_vaddr:x} (`{entry_symbol}`)"
                    ),
                ));
            }
            None => {
                return Err(LoaderImageError::new(
                    E_LOADER_SLOT_VADDR_MISMATCH,
                    format!(
                        "claim omits required fixed slot_vaddr for slot 0x{entry_vaddr:x} (`{entry_symbol}`)"
                    ),
                ));
            }
        }

        if claim.spec_id() != *expected_spec_id
            || claim.contract_id() != *expected_contract_id
            || claim.abi_id() != *expected_abi_id
        {
            return Err(LoaderImageError::new(
                E_LOADER_CLAIM_POLICY_MISMATCH,
                format!(
                    "ReplayedKernelClaim (spec_id/contract_id/abi_id) disagrees with ProfileEntry `{entry_symbol}`"
                ),
            ));
        }

        match candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3,
                expected_artifact_blake3,
            } => {
                if claim.canonical_ssa_blake3() != *expected_canonical_ssa_blake3 {
                    return Err(LoaderImageError::new(
                        E_LOADER_CLAIM_POLICY_MISMATCH,
                        format!(
                            "ReplayedKernelClaim canonical_ssa_blake3 disagrees with pinned ProfileEntry `{entry_symbol}`"
                        ),
                    ));
                }
                if claim.artifact_blake3() != *expected_artifact_blake3 {
                    return Err(LoaderImageError::new(
                        E_LOADER_PROOF_ARTIFACT_MISMATCH,
                        format!(
                            "ReplayedKernelClaim artifact_blake3 disagrees with pinned ProfileEntry `{entry_symbol}`"
                        ),
                    ));
                }
            }
            CandidatePinPolicy::BehavioralContractOnly => {
                if claim.canonical_ssa_blake3() == [0u8; 32] {
                    return Err(LoaderImageError::new(
                        E_LOADER_INVALID_REPLAYED_CLAIM,
                        "ReplayedKernelClaim canonical_ssa_blake3 must be non-zero",
                    ));
                }
            }
        }

        if claim.source_observation_model() != required_source_observation_model.as_str()
            || claim.target_observation_model() != required_target_observation_model.as_str()
        {
            return Err(LoaderImageError::new(
                E_LOADER_OBSERVATION_MODEL_MISMATCH,
                format!(
                    "ReplayedKernelClaim observation models (`{}` -> `{}`) disagree with required (`{required_source_observation_model}` -> `{required_target_observation_model}`)",
                    claim.source_observation_model(),
                    claim.target_observation_model()
                ),
            ));
        }

        if claim.composition_theorem_name().trim().is_empty()
            || required_composition_theorem.trim().is_empty()
            || claim.composition_theorem_name() != required_composition_theorem.as_str()
        {
            return Err(LoaderImageError::new(
                E_LOADER_COMPOSITION_THEOREM_MISMATCH,
                format!(
                    "ReplayedKernelClaim composition_theorem `{}` disagrees with required `{required_composition_theorem}`",
                    claim.composition_theorem_name()
                ),
            ));
        }

        if claim.assumptions() != required_assumptions.as_slice() {
            return Err(LoaderImageError::new(
                E_LOADER_ASSUMPTION_MISMATCH,
                format!(
                    "ReplayedKernelClaim assumptions disagree with ProfileEntry `{entry_symbol}`"
                ),
            ));
        }

        Ok(PolicyIdentityMatch {
            entry_symbol: entry_symbol.clone(),
            entry_vaddr: *entry_vaddr,
            spec_id: claim.spec_id(),
            contract_id: claim.contract_id(),
            abi_id: claim.abi_id(),
            candidate_canonical_ssa_blake3: claim.canonical_ssa_blake3(),
            candidate_artifact_blake3: claim.artifact_blake3(),
            composition_theorem_name: claim.composition_theorem_name().to_string(),
            candidate_pin: *candidate_pin,
        })
    }
}

/// Test-only binding fixture used strictly by `#[cfg(test)] ReplayedKernelClaim::for_unit_test`.
#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ReplayedClaimBinding {
    pub(crate) entry_symbol: String,
    pub(crate) slot_vaddr: Option<u64>,
    pub(crate) spec_id: [u8; 32],
    pub(crate) contract_id: [u8; 32],
    pub(crate) abi_id: [u8; 32],
    pub(crate) canonical_ssa_blake3: [u8; 32],
    pub(crate) source_observation_model: String,
    pub(crate) target_observation_model: String,
    pub(crate) composition_theorem_name: String,
    pub(crate) assumptions: Vec<String>,
}

/// Minimal caller identity binding for [`ReplayedKernelClaim::from_release_evidence`]:
/// intentionally omits `source_observation_model`, `target_observation_model`, and `assumptions`
/// so callers CANNOT pass profile-copied observation models or assumptions — all of them are
/// derived strictly from checked [`ReleaseEvidence`]!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConnectedEvidenceIdentity {
    pub entry_symbol: String,
    pub slot_vaddr: Option<u64>,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32],
    pub composition_theorem: String,
}

/// Sealed checker-replayed kernel claim binding a live [`ReleaseEvidence`] (or live
/// [`ReleaseReceipt`] minted strictly from `ReleaseEvidence`) to a concrete connected
/// 4-layer identity and checked composition theorem.
///
/// - Strictly PRIVATE fields
/// - NO `Deserialize`, NO `Default`
/// - Constructible ONLY inside `noble-pcc` from live checker evidence (`ReleaseEvidence` /
///   `ReleaseReceipt`). Offline/declarative JSON (`UntrustedReceipt`, `FormatValidatedUnreplayed`,
///   `ClaimRecord`) CANNOT construct a `ReplayedKernelClaim` at compile time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayedKernelClaim {
    entry_symbol: String,
    slot_vaddr: Option<u64>,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    canonical_ssa_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    source_observation_model: String,
    target_observation_model: String,
    composition_theorem_name: String,
    assumptions: Vec<String>,
    release_claim_id: [u8; 32],
    release_receipt_blake3: [u8; 32],
}

fn update_len_prefixed_str(hasher: &mut blake3::Hasher, s: &str) {
    hasher.update(&(s.len() as u64).to_le_bytes());
    hasher.update(s.as_bytes());
}

#[cfg(test)]
fn validate_replayed_binding(binding: &ReplayedClaimBinding) -> Result<(), LoaderImageError> {
    let ReplayedClaimBinding {
        entry_symbol,
        slot_vaddr: _,
        spec_id: _,
        contract_id: _,
        abi_id: _,
        canonical_ssa_blake3,
        source_observation_model,
        target_observation_model,
        composition_theorem_name,
        assumptions: _,
    } = binding;

    if entry_symbol.trim().is_empty() {
        return Err(LoaderImageError::new(
            E_LOADER_INVALID_REPLAYED_CLAIM,
            "ReplayedKernelClaim entry_symbol must be non-empty",
        ));
    }
    if *canonical_ssa_blake3 == [0u8; 32] {
        return Err(LoaderImageError::new(
            E_LOADER_INVALID_REPLAYED_CLAIM,
            "ReplayedKernelClaim canonical_ssa_blake3 must be non-zero",
        ));
    }
    if source_observation_model.trim().is_empty() || target_observation_model.trim().is_empty() {
        return Err(LoaderImageError::new(
            E_LOADER_INVALID_REPLAYED_CLAIM,
            "ReplayedKernelClaim source/target observation models must be non-empty",
        ));
    }
    if composition_theorem_name.trim().is_empty() {
        return Err(LoaderImageError::new(
            E_LOADER_INVALID_REPLAYED_CLAIM,
            "ReplayedKernelClaim composition_theorem_name must be non-empty",
        ));
    }
    Ok(())
}

fn validate_connected_identity(
    identity: &ConnectedEvidenceIdentity,
) -> Result<(), LoaderImageError> {
    let ConnectedEvidenceIdentity {
        entry_symbol,
        slot_vaddr: _,
        spec_id: _,
        contract_id: _,
        abi_id: _,
        canonical_ssa_blake3,
        composition_theorem,
    } = identity;

    if entry_symbol.trim().is_empty() {
        return Err(LoaderImageError::new(
            E_LOADER_INVALID_REPLAYED_CLAIM,
            "ReplayedKernelClaim entry_symbol must be non-empty",
        ));
    }
    if *canonical_ssa_blake3 == [0u8; 32] {
        return Err(LoaderImageError::new(
            E_LOADER_INVALID_REPLAYED_CLAIM,
            "ReplayedKernelClaim canonical_ssa_blake3 must be non-zero",
        ));
    }
    if composition_theorem.trim().is_empty() {
        return Err(LoaderImageError::new(
            E_LOADER_INVALID_REPLAYED_CLAIM,
            "ReplayedKernelClaim composition_theorem must be non-empty",
        ));
    }
    Ok(())
}

impl ReplayedKernelClaim {
    /// Construct a sealed [`ReplayedKernelClaim`] strictly from live, checker-issued connected
    /// [`ReleaseEvidence`] WITHOUT accepting observation models or assumptions from the caller.
    ///
    /// Fail-closed authority invariants (Astra Audit #4 Push-Blocker #1):
    /// 1. `binding.composition_theorem` MUST actually appear in `evidence.verified_theorem_names()`
    ///    AND match `evidence.connected_composition_theorem()` — generic byte-refinement evidence
    ///    (`Subject::StoreWorld`, `Leaf`, `Linked`, `StoreWorldRegalloc`) is ALWAYS DENIED with
    ///    [`E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE`].
    /// 2. `composition_theorem_name`, `artifact_blake3`, `canonical_ssa_blake3`, `entry_symbol`,
    ///    `source_observation_model`, `target_observation_model`, and `assumptions` are ALL derived
    ///    STRICTLY from the checked `ReleaseEvidence` (NEVER copied from profile requirements).
    pub fn from_release_evidence(
        evidence: &ReleaseEvidence,
        binding: ConnectedEvidenceIdentity,
    ) -> Result<Self, LoaderImageError> {
        validate_connected_identity(&binding)?;
        if evidence.trust_model() != RELEASE_TRUST_MODEL {
            return Err(LoaderImageError::new(
                E_LOADER_INVALID_REPLAYED_CLAIM,
                format!(
                    "ReleaseEvidence trust_model `{}` disagrees with required `{RELEASE_TRUST_MODEL}`",
                    evidence.trust_model()
                ),
            ));
        }
        if evidence.verified_theorem_names().is_empty() {
            return Err(LoaderImageError::new(
                E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                "ReleaseEvidence contains zero verified theorems",
            ));
        }

        // Fail closed unless `binding.composition_theorem` was ACTUALLY checked in `evidence`!
        let proved_in_list = evidence
            .verified_theorem_names()
            .iter()
            .any(|thm| thm.as_str() == binding.composition_theorem.as_str());
        if !proved_in_list {
            return Err(LoaderImageError::new(
                E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                format!(
                    "composition_theorem `{}` is NOT proved in ReleaseEvidence.verified_theorem_names() ({:?})",
                    binding.composition_theorem,
                    evidence.verified_theorem_names()
                ),
            ));
        }

        // Fail closed unless `evidence` itself certified a connected E2E obligation matching the
        // proved composition theorem (blocks generic byte-refinement evidence even for identical bytes!).
        let Some(ev_connected_theorem) = evidence.connected_composition_theorem() else {
            return Err(LoaderImageError::new(
                E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                format!(
                    "ReleaseEvidence subject `{}` has no connected composition theorem (generic byte-refinement evidence cannot mint connected authority)",
                    evidence.subject().kind_tag()
                ),
            ));
        };
        if ev_connected_theorem != binding.composition_theorem.as_str() {
            return Err(LoaderImageError::new(
                E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                format!(
                    "ReleaseEvidence connected composition theorem `{ev_connected_theorem}` disagrees with requested `{}`",
                    binding.composition_theorem
                ),
            ));
        }

        let (subject_fn, subject_ssa, subject_elf) = match evidence.subject() {
            Subject::StoreWorldConnectedNvme {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3: _,
                connected_theorem: _,
            }
            | Subject::GpuConnectedE2E {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3: _,
                connected_theorem: _,
            } => (fn_name.as_str(), *ssa_blake3, *elf_text_blake3),
            Subject::ComposedNvmeAuthE2E {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3: _,
                connected_theorem: _,
                callee_count: _,
            } => (fn_name.as_str(), *ssa_blake3, *elf_text_blake3),
            Subject::ComposedNvmeAuthParametric {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3: _,
                cand_nvme_ssa_blake3: _,
                cand_nvme_import_id: _,
                cand_nvme_bytes_blake3: _,
                cand_nvme_stack_bytes: _,
                root_peak_stack_bytes: _,
                connected_theorem: _,
                callee_count: _,
            } => (fn_name.as_str(), *ssa_blake3, *elf_text_blake3),
            Subject::Leaf { fn_name, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
            | Subject::Linked { fn_name, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ }
            | Subject::StoreWorld { fn_name, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
            | Subject::StoreWorldRegalloc { fn_name, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
            | Subject::StoreWorldSuperopt { fn_name, kernel: _, elf_text_blake3: _, stmt_blake3: _ } => {
                return Err(LoaderImageError::new(
                    E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                    format!(
                        "generic byte-refinement evidence for `{fn_name}` cannot mint a connected ReplayedKernelClaim"
                    ),
                ));
            }
            Subject::OptionBVerifiedExport {
                spec_id: _,
                contract_id: _,
                abi_id: _,
                candidate_ssa_blake3: _,
                artifact_blake3: _,
                theorem_name,
                target_theorem_ast_blake3: _,
            } => {
                return Err(LoaderImageError::new(
                    E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                    format!(
                        "Option B export evidence for `{theorem_name}` cannot mint a connected shipping PVH ReplayedKernelClaim directly"
                    ),
                ));
            }
            Subject::StoreWorldRegallocLinked {
                fn_name,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                callee_count: _,
            } => {
                return Err(LoaderImageError::new(
                    E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                    format!(
                        "component `.so` regalloc-linked evidence for `{fn_name}` is non-shipping-PVH and cannot mint a connected shipping PVH ReplayedKernelClaim"
                    ),
                ));
            }
            Subject::TransitionSpec {
                spec_name,
                spec_blake3: _,
                stmt_blake3: _,
            } => {
                return Err(LoaderImageError::new(
                    E_LOADER_INVALID_REPLAYED_CLAIM,
                    format!(
                        "TransitionSpec `{spec_name}` alone cannot mint an artifact-bound ReplayedKernelClaim"
                    ),
                ));
            }
        };

        let (Some(ev_src_obs), Some(ev_tgt_obs), Some(ev_assumptions)) = (
            evidence.source_observation_model(),
            evidence.target_observation_model(),
            evidence.derived_assumptions(),
        ) else {
            return Err(LoaderImageError::new(
                E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                "ReleaseEvidence does not establish connected source/target observation models and assumptions",
            ));
        };

        if binding.entry_symbol != subject_fn {
            return Err(LoaderImageError::new(
                E_LOADER_ENTRY_SYMBOL_MISMATCH,
                format!(
                    "binding entry_symbol `{}` disagrees with ReleaseEvidence subject `{subject_fn}`",
                    binding.entry_symbol
                ),
            ));
        }
        if subject_ssa == [0u8; 32] || binding.canonical_ssa_blake3 != subject_ssa {
            return Err(LoaderImageError::new(
                E_LOADER_CLAIM_POLICY_MISMATCH,
                "binding canonical_ssa_blake3 disagrees with ReleaseEvidence subject ssa_blake3",
            ));
        }
        if *evidence.artifact_blake3() != subject_elf {
            return Err(LoaderImageError::new(
                E_LOADER_PROOF_ARTIFACT_MISMATCH,
                "ReleaseEvidence artifact_blake3 disagrees with subject elf_text_blake3",
            ));
        }

        let receipt = ReleaseReceipt::from_evidence(evidence);
        let release_receipt_blake3 = decode_hex_32(receipt.receipt_blake3(), "receipt_blake3")
            .map_err(|e| LoaderImageError::new(E_LOADER_INVALID_REPLAYED_CLAIM, e.message))?;

        let ConnectedEvidenceIdentity {
            entry_symbol: _,
            slot_vaddr,
            spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3: _,
            composition_theorem: _,
        } = binding;

        // Derive entry_symbol, canonical_ssa_blake3, artifact_blake3, observation models,
        // composition_theorem_name, and assumptions STRICTLY from checked ReleaseEvidence!
        Ok(Self {
            entry_symbol: subject_fn.to_string(),
            slot_vaddr,
            spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3: subject_ssa,
            artifact_blake3: *evidence.artifact_blake3(),
            source_observation_model: ev_src_obs.to_string(),
            target_observation_model: ev_tgt_obs.to_string(),
            composition_theorem_name: ev_connected_theorem.to_string(),
            assumptions: ev_assumptions.iter().map(|s| (*s).to_string()).collect(),
            release_claim_id: *evidence.claim_id(),
            release_receipt_blake3,
        })
    }

    #[cfg(test)]
    pub(crate) fn for_unit_test(
        artifact_blake3: [u8; 32],
        release_claim_id: [u8; 32],
        release_receipt_blake3: [u8; 32],
        binding: ReplayedClaimBinding,
    ) -> Result<Self, LoaderImageError> {
        validate_replayed_binding(&binding)?;
        let ReplayedClaimBinding {
            entry_symbol,
            slot_vaddr,
            spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3,
            source_observation_model,
            target_observation_model,
            composition_theorem_name,
            assumptions,
        } = binding;
        Ok(Self {
            entry_symbol,
            slot_vaddr,
            spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3,
            artifact_blake3,
            source_observation_model,
            target_observation_model,
            composition_theorem_name,
            assumptions,
            release_claim_id,
            release_receipt_blake3,
        })
    }

    pub fn entry_symbol(&self) -> &str {
        &self.entry_symbol
    }

    pub fn slot_vaddr(&self) -> Option<u64> {
        self.slot_vaddr
    }

    pub fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub fn canonical_ssa_blake3(&self) -> [u8; 32] {
        self.canonical_ssa_blake3
    }

    pub fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    pub fn source_observation_model(&self) -> &str {
        &self.source_observation_model
    }

    pub fn target_observation_model(&self) -> &str {
        &self.target_observation_model
    }

    pub fn composition_theorem_name(&self) -> &str {
        &self.composition_theorem_name
    }

    pub fn assumptions(&self) -> &[String] {
        &self.assumptions
    }

    pub fn release_claim_id(&self) -> [u8; 32] {
        self.release_claim_id
    }

    pub fn release_receipt_blake3(&self) -> [u8; 32] {
        self.release_receipt_blake3
    }

    /// Deterministically hash EVERY field of [`ReplayedKernelClaim`] with ZERO `..` wildcards.
    pub fn impl_cert_blake3(&self) -> [u8; 32] {
        let Self {
            entry_symbol,
            slot_vaddr,
            spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3,
            artifact_blake3,
            source_observation_model,
            target_observation_model,
            composition_theorem_name,
            assumptions,
            release_claim_id,
            release_receipt_blake3,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(REPLAYED_CLAIM_CERT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        update_len_prefixed_str(&mut h, entry_symbol);
        match slot_vaddr {
            Some(v) => {
                h.update(&[1u8]);
                h.update(&v.to_le_bytes());
            }
            None => {
                h.update(&[0u8]);
            }
        }
        h.update(spec_id);
        h.update(contract_id);
        h.update(abi_id);
        h.update(canonical_ssa_blake3);
        h.update(artifact_blake3);
        update_len_prefixed_str(&mut h, source_observation_model);
        update_len_prefixed_str(&mut h, target_observation_model);
        update_len_prefixed_str(&mut h, composition_theorem_name);
        h.update(&(assumptions.len() as u64).to_le_bytes());
        for a in assumptions {
            update_len_prefixed_str(&mut h, a);
        }
        h.update(release_claim_id);
        h.update(release_receipt_blake3);
        *h.finalize().as_bytes()
    }
}

/// Private-constructor admitted entrypoint binding a policy-derived [`RxRange`] and live
/// [`ReplayedKernelClaim`] strictly to `(image_blake3, image_generation)`.
///
/// Intentionally has strictly PRIVATE fields and does NOT implement `Deserialize` or `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedEntry {
    image_blake3: [u8; 32],
    image_generation: u64,
    rx_range: RxRange,
    entry_vaddr: u64,
    proof_slot_vaddr: Option<u64>,
    entry_symbol: String,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    canonical_ssa_blake3: [u8; 32],
    impl_cert_blake3: [u8; 32],
    source_observation_model: String,
    target_observation_model: String,
    composition_theorem_name: String,
    assumptions: Vec<String>,
    release_receipt_blake3: [u8; 32],
}

impl AdmittedEntry {
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn rx_range(&self) -> &RxRange {
        &self.rx_range
    }

    pub fn entry_vaddr(&self) -> u64 {
        self.entry_vaddr
    }

    pub fn proof_slot_vaddr(&self) -> Option<u64> {
        self.proof_slot_vaddr
    }

    pub fn entry_symbol(&self) -> &str {
        &self.entry_symbol
    }

    pub fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub fn canonical_ssa_blake3(&self) -> [u8; 32] {
        self.canonical_ssa_blake3
    }

    pub fn impl_cert_blake3(&self) -> [u8; 32] {
        self.impl_cert_blake3
    }

    pub fn source_observation_model(&self) -> &str {
        &self.source_observation_model
    }

    pub fn target_observation_model(&self) -> &str {
        &self.target_observation_model
    }

    pub fn composition_theorem_name(&self) -> &str {
        &self.composition_theorem_name
    }

    pub fn assumptions(&self) -> &[String] {
        &self.assumptions
    }

    pub fn release_receipt_blake3(&self) -> [u8; 32] {
        self.release_receipt_blake3
    }
}

/// Exact loader-view RX byte coverage computed via Verus-verified `interval_math`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RxCoverageSummary {
    pub total_exec_rx_bytes: u64,
    pub admitted_rx_union_bytes: u64,
    pub unverified_rx_bytes: u64,
    pub merged_interval_count: usize,
}

/// Sealed release-admitted static PVH OS image combining:
/// 1. A Verus-verified [`VerifiedR5BootAudit`] bound to this exact image & generation,
/// 2. Live checker-replayed [`AdmittedEntry`]s discharging EVERY required [`ProfileEntry`],
/// 3. Exact loader-view uncovered RX byte accounting `<= max_unverified_rx_bytes`.
///
/// Strictly PRIVATE fields; NO `Deserialize`, NO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedOsImage {
    profile_name: String,
    image_blake3: [u8; 32],
    image_generation: u64,
    boot_audit: VerifiedR5BootAudit,
    admitted_entries: Vec<AdmittedEntry>,
    total_exec_rx_bytes: u64,
    admitted_rx_union_bytes: u64,
    unverified_rx_bytes: u64,
    max_unverified_rx_bytes: u64,
    admitted_image_digest: [u8; 32],
}

/// Policy header passed to [`AdmittedOsImage::admit_static_pvh`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StaticPvhProfileContract<'a> {
    pub profile_name: &'a str,
    pub expected_boot_entry_vaddr: u64,
    pub expected_pml4_vaddr: u64,
    pub expected_guard_vaddr: u64,
    pub max_unverified_rx_bytes: u64,
    pub required_entries: &'a [ProfileEntry],
}

impl AdmittedOsImage {
    /// Assemble a sealed [`AdmittedOsImage`] strictly from a validated [`LoaderImage<StaticPvh>`],
    /// a matching [`VerifiedR5BootAudit`], and live [`AdmittedEntry`]s covering EVERY required
    /// entry of `contract` with uncovered RX bytes within `contract.max_unverified_rx_bytes`.
    pub fn admit_static_pvh(
        image: &LoaderImage<StaticPvh>,
        contract: &StaticPvhProfileContract<'_>,
        boot_audit: VerifiedR5BootAudit,
        admitted_entries: Vec<AdmittedEntry>,
    ) -> Result<Self, LoaderImageError> {
        let StaticPvhProfileContract {
            profile_name,
            expected_boot_entry_vaddr,
            expected_pml4_vaddr,
            expected_guard_vaddr,
            max_unverified_rx_bytes,
            required_entries,
        } = *contract;

        if profile_name.trim().is_empty() || required_entries.is_empty() {
            return Err(LoaderImageError::new(
                E_PROFILE_EMPTY_SPEC,
                "release profile must specify a non-empty name and at least one required entry",
            ));
        }
        if boot_audit.image_blake3() != image.image_blake3()
            || boot_audit.image_generation() != image.image_generation()
        {
            return Err(LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                "VerifiedR5BootAudit does not belong to this LoaderImage instance/generation",
            ));
        }

        let facts = boot_audit.facts();
        if facts.boot_entry_vaddr != expected_boot_entry_vaddr
            || u64::from(facts.xen_phys32_entry) != expected_boot_entry_vaddr
            || facts.pml4_vaddr != expected_pml4_vaddr
            || facts.guard_vaddr != expected_guard_vaddr
            || !facts.initial_embedded_mappings_only
        {
            return Err(LoaderImageError::new(
                E_PROFILE_BOOT_POLICY_MISMATCH,
                format!(
                    "R5 boot audit facts (entry=0x{:x}, xen=0x{:x}, pml4=0x{:x}, guard=0x{:x}, initial_only={}) disagree with profile contract (entry=0x{:x}, pml4=0x{:x}, guard=0x{:x})",
                    facts.boot_entry_vaddr,
                    facts.xen_phys32_entry,
                    facts.pml4_vaddr,
                    facts.guard_vaddr,
                    facts.initial_embedded_mappings_only,
                    expected_boot_entry_vaddr,
                    expected_pml4_vaddr,
                    expected_guard_vaddr,
                ),
            ));
        }

        for entry in &admitted_entries {
            if entry.image_blake3() != image.image_blake3()
                || entry.image_generation() != image.image_generation()
                || entry.rx_range().image_blake3() != image.image_blake3()
                || entry.rx_range().image_generation() != image.image_generation()
            {
                return Err(LoaderImageError::new(
                    E_LOADER_IMAGE_MISMATCH,
                    format!(
                        "AdmittedEntry `{}` does not belong to this LoaderImage instance/generation",
                        entry.entry_symbol()
                    ),
                ));
            }
            if entry.proof_slot_vaddr() != Some(entry.entry_vaddr())
                || entry.rx_range().vaddr() != entry.entry_vaddr()
            {
                return Err(LoaderImageError::new(
                    E_LOADER_SLOT_VADDR_MISMATCH,
                    format!(
                        "AdmittedEntry `{}` proof_slot_vaddr ({:?}) disagrees with fixed slot 0x{:x}",
                        entry.entry_symbol(),
                        entry.proof_slot_vaddr(),
                        entry.entry_vaddr()
                    ),
                ));
            }
        }

        let mut matched_indices = vec![false; admitted_entries.len()];
        let mut ranges = Vec::with_capacity(required_entries.len());

        for req in required_entries {
            let ProfileEntry {
                entry_symbol,
                entry_vaddr,
                expected_len,
                expected_spec_id,
                expected_contract_id,
                expected_abi_id,
                candidate_pin,
                required_source_observation_model,
                required_target_observation_model,
                required_composition_theorem,
                required_assumptions,
                connected_proof_available,
                missing_obligation_reason,
            } = req;

            let (expected_canonical_ssa_blake3, expected_artifact_blake3) = match candidate_pin {
                CandidatePinPolicy::PinnedCandidate {
                    expected_canonical_ssa_blake3,
                    expected_artifact_blake3,
                } => (*expected_canonical_ssa_blake3, *expected_artifact_blake3),
                CandidatePinPolicy::BehavioralContractOnly => {
                    return Err(LoaderImageError::new(
                        E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                        format!(
                            "profile `{profile_name}` cannot admit `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B): CandidatePinPolicy::BehavioralContractOnly is unsupported until Step 3 candidate-parametric obligations land"
                        ),
                    ));
                }
            };

            if !*connected_proof_available {
                let detail = missing_obligation_reason.as_deref().unwrap_or(
                    "connected source-to-bytes proof obligation is not yet discharged",
                );
                return Err(LoaderImageError::new(
                    E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                    format!(
                        "profile `{profile_name}` missing connected obligation for `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B): {detail}"
                    ),
                ));
            }

            let found_idx = admitted_entries.iter().enumerate().position(|(idx, adm)| {
                !matched_indices[idx]
                    && adm.entry_symbol() == entry_symbol.as_str()
                    && adm.entry_vaddr() == *entry_vaddr
                    && adm.proof_slot_vaddr() == Some(*entry_vaddr)
                    && adm.rx_range().vaddr() == *entry_vaddr
                    && adm.rx_range().len() == *expected_len
                    && adm.spec_id() == *expected_spec_id
                    && adm.contract_id() == *expected_contract_id
                    && adm.abi_id() == *expected_abi_id
                    && adm.canonical_ssa_blake3() == expected_canonical_ssa_blake3
                    && adm.rx_range().range_blake3() == expected_artifact_blake3
                    && adm.source_observation_model() == required_source_observation_model.as_str()
                    && adm.target_observation_model() == required_target_observation_model.as_str()
                    && adm.composition_theorem_name() == required_composition_theorem.as_str()
                    && adm.assumptions() == required_assumptions.as_slice()
            });

            let Some(idx) = found_idx else {
                let wrong_slot_present = admitted_entries.iter().enumerate().any(|(idx, adm)| {
                    !matched_indices[idx]
                        && adm.entry_symbol() == entry_symbol.as_str()
                        && (adm.proof_slot_vaddr() != Some(*entry_vaddr)
                            || adm.entry_vaddr() != *entry_vaddr)
                });
                if wrong_slot_present {
                    return Err(LoaderImageError::new(
                        E_LOADER_SLOT_VADDR_MISMATCH,
                        format!(
                            "profile `{profile_name}` received AdmittedEntry for `{entry_symbol}` bound to a different slot than required 0x{entry_vaddr:x}"
                        ),
                    ));
                }
                return Err(LoaderImageError::new(
                    E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                    format!(
                        "profile `{profile_name}` missing admitted connected entry for `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B)"
                    ),
                ));
            };
            matched_indices[idx] = true;
            ranges.push(*admitted_entries[idx].rx_range());
        }

        if matched_indices.iter().any(|matched| !matched) {
            return Err(LoaderImageError::new(
                E_PROFILE_UNEXPECTED_ENTRY,
                format!(
                    "profile `{profile_name}` received unexpected extra AdmittedEntry not declared in policy"
                ),
            ));
        }

        let coverage = image.compute_rx_coverage(&ranges)?;
        if coverage.unverified_rx_bytes > max_unverified_rx_bytes {
            return Err(LoaderImageError::new(
                E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED,
                format!(
                    "profile `{profile_name}` uncovered RX bytes ({}) exceed frozen ceiling ({max_unverified_rx_bytes}); total_exec_rx_bytes={}, admitted_rx_union_bytes={}",
                    coverage.unverified_rx_bytes,
                    coverage.total_exec_rx_bytes,
                    coverage.admitted_rx_union_bytes
                ),
            ));
        }

        let mut h = blake3::Hasher::new();
        h.update(ADMITTED_OS_IMAGE_DOMAIN.as_bytes());
        h.update(&[0u8]);
        update_len_prefixed_str(&mut h, profile_name);
        h.update(&image.image_blake3());
        h.update(&image.image_generation().to_le_bytes());
        h.update(&facts.boot_entry_vaddr.to_le_bytes());
        h.update(&facts.xen_phys32_entry.to_le_bytes());
        h.update(&facts.pml4_vaddr.to_le_bytes());
        h.update(&facts.guard_vaddr.to_le_bytes());
        h.update(&coverage.total_exec_rx_bytes.to_le_bytes());
        h.update(&coverage.admitted_rx_union_bytes.to_le_bytes());
        h.update(&coverage.unverified_rx_bytes.to_le_bytes());
        h.update(&max_unverified_rx_bytes.to_le_bytes());
        h.update(&(admitted_entries.len() as u64).to_le_bytes());
        for entry in &admitted_entries {
            update_admitted_entry_digest(&mut h, entry);
        }
        let admitted_image_digest = *h.finalize().as_bytes();

        Ok(Self {
            profile_name: profile_name.to_string(),
            image_blake3: image.image_blake3(),
            image_generation: image.image_generation(),
            boot_audit,
            admitted_entries,
            total_exec_rx_bytes: coverage.total_exec_rx_bytes,
            admitted_rx_union_bytes: coverage.admitted_rx_union_bytes,
            unverified_rx_bytes: coverage.unverified_rx_bytes,
            max_unverified_rx_bytes,
            admitted_image_digest,
        })
    }

    pub fn profile_name(&self) -> &str {
        &self.profile_name
    }

    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn boot_audit(&self) -> &VerifiedR5BootAudit {
        &self.boot_audit
    }

    pub fn admitted_entries(&self) -> &[AdmittedEntry] {
        &self.admitted_entries
    }

    pub fn total_exec_rx_bytes(&self) -> u64 {
        self.total_exec_rx_bytes
    }

    pub fn admitted_rx_union_bytes(&self) -> u64 {
        self.admitted_rx_union_bytes
    }

    pub fn unverified_rx_bytes(&self) -> u64 {
        self.unverified_rx_bytes
    }

    pub fn max_unverified_rx_bytes(&self) -> u64 {
        self.max_unverified_rx_bytes
    }

    pub fn admitted_image_digest(&self) -> [u8; 32] {
        self.admitted_image_digest
    }
}

/// Extension trait attaching Option A R5 static-PVH admission methods to `LoaderImage<StaticPvh>`.
pub trait StaticPvhAdmissionExt {
    fn audit_r5_boot_bound(&self) -> Result<VerifiedR5BootAudit, LoaderImageError>;
    fn audit_static_pvh_boot_bound(
        &self,
        layout: &StaticPvhBootLayout,
    ) -> Result<VerifiedR5BootAudit, LoaderImageError>;
    fn resolve_rel32_call_target(
        &self,
        next_instr_vaddr: VirtAddr,
        rel32: i32,
    ) -> Result<(VirtAddr, FileOffset), LoaderImageError>;
    fn compute_rx_coverage(
        &self,
        ranges: &[RxRange],
    ) -> Result<RxCoverageSummary, LoaderImageError>;
    fn admit_entry(
        &self,
        requirement: &ProfileEntry,
        proof: &ReplayedKernelClaim,
    ) -> Result<AdmittedEntry, LoaderImageError>;
    fn admit_entry_parametric(
        &self,
        requirement: &ProfileEntry,
        proof: &ReplayedKernelClaim,
        evidence: &ReleaseEvidence,
        actual_linked_len: u64,
    ) -> Result<AdmittedEntry, LoaderImageError>;
}

impl StaticPvhAdmissionExt for LoaderImage<StaticPvh> {

    /// Execute [`Self::audit_r5_boot`] and bind the resulting [`R5BootFacts`] strictly to this
    /// immutable image's `(image_blake3, image_generation)` as a sealed [`VerifiedR5BootAudit`].
    fn audit_r5_boot_bound(&self) -> Result<VerifiedR5BootAudit, LoaderImageError> {
        let facts = self.audit_r5_boot()?;
        Ok(VerifiedR5BootAudit {
            image_blake3: self.image_blake3(),
            image_generation: self.image_generation(),
            facts,
        })
    }

    /// Execute [`Self::audit_static_pvh_boot`] and bind the resulting [`R5BootFacts`] strictly to
    /// this immutable image's `(image_blake3, image_generation)` as a sealed
    /// [`VerifiedR5BootAudit`].
    fn audit_static_pvh_boot_bound(
        &self,
        layout: &StaticPvhBootLayout,
    ) -> Result<VerifiedR5BootAudit, LoaderImageError> {
        let facts = self.audit_static_pvh_boot(layout)?;
        Ok(VerifiedR5BootAudit {
            image_blake3: self.image_blake3(),
            image_generation: self.image_generation(),
            facts,
        })
    }

    /// Resolve a `rel32` call/branch target strictly in instruction virtual-address space and
    /// translate it to a file offset through this exact immutable `LoaderImage<StaticPvh>`.
    fn resolve_rel32_call_target(
        &self,
        next_instr_vaddr: VirtAddr,
        rel32: i32,
    ) -> Result<(VirtAddr, FileOffset), LoaderImageError> {
        let target_u64 = next_instr_vaddr
            .0
            .checked_add_signed(i64::from(rel32))
            .ok_or_else(|| {
                LoaderImageError::new(
                    E_LOADER_REL32_OUT_OF_RANGE,
                    format!(
                        "rel32 target overflow from next_instr_vaddr=0x{:x} rel32={rel32}",
                        next_instr_vaddr.0
                    ),
                )
            })?;
        let target_rx = self.rx_range(target_u64, 1)?;
        Ok((target_rx.virt_addr(), target_rx.file_off()))
    }

    /// Compute the exact loader-view executable RX byte count and deduplicated set union of
    /// file-backed [`RxRange`]s belonging to this exact image and generation using Verus-verified
    /// `noble_pcc_core::interval_math`.
    fn compute_rx_coverage(
        &self,
        ranges: &[RxRange],
    ) -> Result<RxCoverageSummary, LoaderImageError> {
        let mut total_exec_rx_bytes = 0u64;
        for seg in self.pt_loads() {
            if (seg.p_flags & PF_X) != 0 {
                // Count full mapped executable span (`p_memsz >= p_filesz`) so any non-file-backed
                // executable BSS slack can never hide as "covered".
                total_exec_rx_bytes = total_exec_rx_bytes
                    .checked_add(seg.p_memsz)
                    .ok_or_else(|| {
                        LoaderImageError::new(
                            E_LOADER_PT_LOAD_GEOMETRY,
                            "total executable RX byte count overflowed u64",
                        )
                    })?;
            }
        }

        let mut intervals = Vec::with_capacity(ranges.len());
        for range in ranges {
            if range.image_blake3() != self.image_blake3()
                || range.image_generation() != self.image_generation()
            {
                return Err(LoaderImageError::new(
                    E_LOADER_IMAGE_MISMATCH,
                    "RxRange does not belong to this LoaderImage instance/generation",
                ));
            }
            let end = range.vaddr().checked_add(range.len()).ok_or_else(|| {
                LoaderImageError::new(
                    E_LOADER_ENTRY_OUT_OF_RANGE,
                    "RxRange vaddr + len overflowed u64",
                )
            })?;
            intervals.push(HalfOpenInterval {
                lo: range.vaddr(),
                hi: end,
            });
        }

        intervals.sort_by_key(|iv| (iv.lo, iv.hi));
        let merged_len = merge_sorted_intervals_in_place(&mut intervals).map_err(|e| {
            LoaderImageError::new(
                E_LOADER_ENTRY_OUT_OF_RANGE,
                format!("interval union failed: {e:?}"),
            )
        })?;
        intervals.truncate(merged_len);
        let admitted_rx_union_bytes = validate_canonical_intervals(&intervals).map_err(|e| {
            LoaderImageError::new(
                E_LOADER_ENTRY_OUT_OF_RANGE,
                format!("canonical interval validation failed: {e:?}"),
            )
        })?;
        let unverified_rx_bytes =
            compute_unverified_exec_bytes(total_exec_rx_bytes, admitted_rx_union_bytes).map_err(
                |e| {
                    LoaderImageError::new(
                        E_LOADER_ENTRY_OUT_OF_RANGE,
                        format!("unverified RX byte accounting failed: {e:?}"),
                    )
                },
            )?;

        Ok(RxCoverageSummary {
            total_exec_rx_bytes,
            admitted_rx_union_bytes,
            unverified_rx_bytes,
            merged_interval_count: intervals.len(),
        })
    }

    /// Policy-bound admission of one executable kernel slot:
    /// - Refuses [`CandidatePinPolicy::BehavioralContractOnly`] fail-closed with
    ///   [`E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED`] (Step 3 candidate-parametric obligations not
    ///   yet wired),
    /// - Derives the [`RxRange`] strictly from `requirement.(entry_vaddr, expected_len)` (NEVER
    ///   from a caller-chosen range),
    /// - Enforces strict fixed-slot proof binding (`proof.slot_vaddr() == Some(entry_vaddr)`,
    ///   rejecting `None` with [`E_LOADER_SLOT_VADDR_MISMATCH`]),
    /// - Verifies exact `entry_vaddr`, `len`, pinned `expected_artifact_blake3`,
    ///   `range_blake3 == proof.artifact_blake3()`, `entry_symbol == requirement.entry_symbol`,
    ///   `spec_id`, `contract_id`, `abi_id`, pinned `expected_canonical_ssa_blake3`, separated
    ///   source/target observation models, non-empty checked composition theorem, and assumptions,
    /// - Binds the returned [`AdmittedEntry`] to `(self.image_blake3(), self.image_generation())`.
    fn admit_entry(
        &self,
        requirement: &ProfileEntry,
        proof: &ReplayedKernelClaim,
    ) -> Result<AdmittedEntry, LoaderImageError> {
        admit_entry_inner(self, requirement, proof, None)
    }

    /// Step 3 candidate-parametric entry authenticator requiring sealed `ReplayedKernelClaim`
    /// and live triple-kernel `ReleaseEvidence`.
    fn admit_entry_parametric(
        &self,
        requirement: &ProfileEntry,
        proof: &ReplayedKernelClaim,
        evidence: &ReleaseEvidence,
        actual_linked_len: u64,
    ) -> Result<AdmittedEntry, LoaderImageError> {
        admit_entry_inner(self, requirement, proof, Some((evidence, actual_linked_len)))
    }


}

fn admit_entry_inner(
    img: &LoaderImage<StaticPvh>,
        requirement: &ProfileEntry,
        proof: &ReplayedKernelClaim,
        parametric: Option<(&ReleaseEvidence, u64)>,
    ) -> Result<AdmittedEntry, LoaderImageError> {
        let ProfileEntry {
            entry_symbol,
            entry_vaddr,
            expected_len,
            expected_spec_id,
            expected_contract_id,
            expected_abi_id,
            candidate_pin,
            required_source_observation_model,
            required_target_observation_model,
            required_composition_theorem,
            required_assumptions,
            connected_proof_available,
            missing_obligation_reason,
        } = requirement;

        let (rx_len, expected_canonical_ssa_blake3, ev_check) = if let Some((
            evidence,
            actual_linked_len,
        )) = parametric
        {
            if *candidate_pin != CandidatePinPolicy::BehavioralContractOnly {
                return Err(LoaderImageError::new(
                    E_LOADER_CLAIM_POLICY_MISMATCH,
                    format!(
                        "admit_entry_parametric requires CandidatePinPolicy::BehavioralContractOnly for `{entry_symbol}`"
                    ),
                ));
            }
            if !*connected_proof_available {
                let detail = missing_obligation_reason
                    .as_deref()
                    .unwrap_or("connected parametric source-to-bytes proof obligation is missing");
                return Err(LoaderImageError::new(
                    E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                    format!("cannot admit `{entry_symbol}` (0x{entry_vaddr:x}): {detail}"),
                ));
            }
            let (ev_fn_name, ev_ssa_blake3, ev_elf_blake3, _, _, _, _, ev_root_peak_stack, _, _) =
                extract_parametric_subject_fields(evidence)?;
            if evidence.trust_model() != RELEASE_TRUST_MODEL
                || evidence.connected_composition_theorem()
                    != Some(COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM)
                || evidence.certified_max_stack_bytes() != Some(ev_root_peak_stack)
                || ev_root_peak_stack > COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES as u64
            {
                return Err(LoaderImageError::new(
                    E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                    "admit_entry_parametric ReleaseEvidence lacks valid triple-kernel parametric authority",
                ));
            }
            let min_linked_len = (COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + 1) as u64;
            let max_linked_len = (COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET
                + COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES)
                as u64;
            if actual_linked_len < min_linked_len
                || actual_linked_len > max_linked_len
                || actual_linked_len > *expected_len
            {
                return Err(LoaderImageError::new(
                    E_LOADER_ENTRY_OUT_OF_RANGE,
                    format!(
                        "parametric entry `{entry_symbol}` length {actual_linked_len} B outside allowed range {min_linked_len}..={} B",
                        max_linked_len.min(*expected_len)
                    ),
                ));
            }
            (
                actual_linked_len,
                ev_ssa_blake3,
                Some((ev_fn_name, ev_elf_blake3, evidence)),
            )
        } else {
            let (exp_ssa, exp_art) = match candidate_pin {
                CandidatePinPolicy::PinnedCandidate {
                    expected_canonical_ssa_blake3,
                    expected_artifact_blake3,
                } => (*expected_canonical_ssa_blake3, *expected_artifact_blake3),
                CandidatePinPolicy::BehavioralContractOnly => {
                    return Err(LoaderImageError::new(
                        E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                        format!(
                            "cannot admit `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B): CandidatePinPolicy::BehavioralContractOnly is unsupported until Step 3 candidate-parametric obligations land"
                        ),
                    ));
                }
            };
            if !*connected_proof_available {
                let detail = missing_obligation_reason
                    .as_deref()
                    .unwrap_or("connected source-to-bytes proof obligation is not yet discharged");
                return Err(LoaderImageError::new(
                    E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                    format!(
                        "cannot admit `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B): {detail}"
                    ),
                ));
            }
            let rx_pre = img.rx_range(*entry_vaddr, *expected_len)?;
            if rx_pre.range_blake3() != exp_art {
                return Err(LoaderImageError::new(
                    E_LOADER_RANGE_BLAKE3_MISMATCH,
                    format!(
                        "slot `{entry_symbol}` [0x{entry_vaddr:x}..+0x{expected_len:x}) range BLAKE3 disagrees with profile expected_artifact_blake3"
                    ),
                ));
            }
            (*expected_len, exp_ssa, None)
        };

        let rx_range = img.rx_range(*entry_vaddr, rx_len)?;
        if rx_range.vaddr() != *entry_vaddr || rx_range.len() != rx_len {
            return Err(LoaderImageError::new(
                E_LOADER_ENTRY_OUT_OF_RANGE,
                "derived RxRange geometry disagrees with ProfileEntry",
            ));
        }

        if proof.entry_symbol() != entry_symbol.as_str()
            || ev_check.is_some_and(|(ev_fn, _, _)| proof.entry_symbol() != ev_fn)
        {
            return Err(LoaderImageError::new(
                E_LOADER_ENTRY_SYMBOL_MISMATCH,
                format!(
                    "proof entry_symbol `{}` disagrees with required `{entry_symbol}`",
                    proof.entry_symbol()
                ),
            ));
        }

        match proof.slot_vaddr() {
            Some(proof_slot_va) if proof_slot_va == *entry_vaddr => {}
            Some(proof_slot_va) => {
                return Err(LoaderImageError::new(
                    E_LOADER_SLOT_VADDR_MISMATCH,
                    format!(
                        "proof bound to slot 0x{proof_slot_va:x} cannot discharge required slot 0x{entry_vaddr:x} (`{entry_symbol}`)"
                    ),
                ));
            }
            None => {
                return Err(LoaderImageError::new(
                    E_LOADER_SLOT_VADDR_MISMATCH,
                    format!(
                        "proof omits required fixed slot_vaddr for slot 0x{entry_vaddr:x} (`{entry_symbol}`)"
                    ),
                ));
            }
        }

        if rx_range.range_blake3() != proof.artifact_blake3()
            || ev_check.is_some_and(|(_, ev_elf_b3, ev)| {
                rx_range.range_blake3() != *ev.artifact_blake3()
                    || rx_range.range_blake3() != ev_elf_b3
                    || proof.release_claim_id() != *ev.claim_id()
            })
        {
            return Err(LoaderImageError::new(
                E_LOADER_PROOF_ARTIFACT_MISMATCH,
                format!(
                    "slot `{entry_symbol}` [0x{entry_vaddr:x}..+0x{rx_len:x}) range BLAKE3 disagrees with ReplayedKernelClaim artifact_blake3"
                ),
            ));
        }

        if proof.spec_id() != *expected_spec_id
            || proof.contract_id() != *expected_contract_id
            || proof.abi_id() != *expected_abi_id
            || proof.canonical_ssa_blake3() != expected_canonical_ssa_blake3
        {
            return Err(LoaderImageError::new(
                E_LOADER_CLAIM_POLICY_MISMATCH,
                format!(
                    "ReplayedKernelClaim (spec_id/contract_id/abi_id/canonical_ssa_blake3) disagrees with ProfileEntry `{entry_symbol}`"
                ),
            ));
        }

        if proof.source_observation_model() != required_source_observation_model.as_str()
            || proof.target_observation_model() != required_target_observation_model.as_str()
        {
            return Err(LoaderImageError::new(
                E_LOADER_OBSERVATION_MODEL_MISMATCH,
                format!(
                    "ReplayedKernelClaim observation models (`{}` -> `{}`) disagree with required (`{required_source_observation_model}` -> `{required_target_observation_model}`)",
                    proof.source_observation_model(),
                    proof.target_observation_model()
                ),
            ));
        }

        if proof.composition_theorem_name().trim().is_empty()
            || required_composition_theorem.trim().is_empty()
            || proof.composition_theorem_name() != required_composition_theorem.as_str()
        {
            return Err(LoaderImageError::new(
                E_LOADER_COMPOSITION_THEOREM_MISMATCH,
                format!(
                    "ReplayedKernelClaim composition_theorem `{}` disagrees with required `{required_composition_theorem}`",
                    proof.composition_theorem_name()
                ),
            ));
        }

        if proof.assumptions() != required_assumptions.as_slice() {
            return Err(LoaderImageError::new(
                E_LOADER_ASSUMPTION_MISMATCH,
                format!(
                    "ReplayedKernelClaim assumptions disagree with ProfileEntry `{entry_symbol}`"
                ),
            ));
        }

        Ok(AdmittedEntry {
            image_blake3: img.image_blake3(),
            image_generation: img.image_generation(),
            rx_range,
            entry_vaddr: *entry_vaddr,
            proof_slot_vaddr: proof.slot_vaddr(),
            entry_symbol: entry_symbol.clone(),
            spec_id: proof.spec_id(),
            contract_id: proof.contract_id(),
            abi_id: proof.abi_id(),
            canonical_ssa_blake3: proof.canonical_ssa_blake3(),
            impl_cert_blake3: proof.impl_cert_blake3(),
            source_observation_model: proof.source_observation_model().to_string(),
            target_observation_model: proof.target_observation_model().to_string(),
            composition_theorem_name: proof.composition_theorem_name().to_string(),
            assumptions: proof.assumptions().to_vec(),
            release_receipt_blake3: proof.release_receipt_blake3(),
        })
    }

fn update_admitted_entry_digest(h: &mut blake3::Hasher, entry: &AdmittedEntry) {
    let AdmittedEntry {
        image_blake3,
        image_generation,
        rx_range,
        entry_vaddr,
        proof_slot_vaddr,
        entry_symbol,
        spec_id,
        contract_id,
        abi_id,
        canonical_ssa_blake3,
        impl_cert_blake3,
        source_observation_model,
        target_observation_model,
        composition_theorem_name,
        assumptions,
        release_receipt_blake3,
    } = entry;
    h.update(image_blake3);
    h.update(&image_generation.to_le_bytes());
    h.update(&rx_range.vaddr().to_le_bytes());
    h.update(&rx_range.file_offset().to_le_bytes());
    h.update(&rx_range.len().to_le_bytes());
    h.update(&rx_range.range_blake3());
    h.update(&entry_vaddr.to_le_bytes());
    match proof_slot_vaddr {
        Some(va) => {
            h.update(&[1u8]);
            h.update(&va.to_le_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    update_len_prefixed_str(h, entry_symbol);
    h.update(spec_id);
    h.update(contract_id);
    h.update(abi_id);
    h.update(canonical_ssa_blake3);
    h.update(impl_cert_blake3);
    update_len_prefixed_str(h, source_observation_model);
    update_len_prefixed_str(h, target_observation_model);
    update_len_prefixed_str(h, composition_theorem_name);
    h.update(&(assumptions.len() as u64).to_le_bytes());
    for a in assumptions {
        update_len_prefixed_str(h, a);
    }
    h.update(release_receipt_blake3);
}

type ParametricSubjectFields<'a> = (
    &'a str,
    [u8; 32],
    [u8; 32],
    [u8; 32],
    [u8; 32],
    [u8; 32],
    u64,
    u64,
    &'a str,
    usize,
);

fn extract_parametric_subject_fields(
    evidence: &ReleaseEvidence,
) -> Result<ParametricSubjectFields<'_>, LoaderImageError> {
    match evidence.subject() {
        Subject::ComposedNvmeAuthParametric {
            fn_name,
            ssa_blake3,
            elf_text_blake3,
            stmt_blake3: _,
            cand_nvme_ssa_blake3,
            cand_nvme_import_id,
            cand_nvme_bytes_blake3,
            cand_nvme_stack_bytes,
            root_peak_stack_bytes,
            connected_theorem,
            callee_count,
        } => Ok((
            fn_name.as_str(),
            *ssa_blake3,
            *elf_text_blake3,
            *cand_nvme_ssa_blake3,
            *cand_nvme_import_id,
            *cand_nvme_bytes_blake3,
            *cand_nvme_stack_bytes,
            *root_peak_stack_bytes,
            connected_theorem.as_str(),
            *callee_count,
        )),
        Subject::Leaf { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
        | Subject::Linked { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ }
        | Subject::StoreWorld { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
        | Subject::StoreWorldConnectedNvme { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _ }
        | Subject::GpuConnectedE2E { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _ }
        | Subject::StoreWorldRegalloc { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
        | Subject::StoreWorldRegallocLinked { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ }
        | Subject::ComposedNvmeAuthE2E { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _, callee_count: _ }
        | Subject::TransitionSpec { spec_name: _, spec_blake3: _, stmt_blake3: _ }
        | Subject::OptionBVerifiedExport { spec_id: _, contract_id: _, abi_id: _, candidate_ssa_blake3: _, artifact_blake3: _, theorem_name: _, target_theorem_ast_blake3: _ }
        | Subject::StoreWorldSuperopt { fn_name: _, kernel: _, elf_text_blake3: _, stmt_blake3: _ } => {
            Err(LoaderImageError::new(
                E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
                format!(
                    "parametric admission requires Subject::ComposedNvmeAuthParametric evidence, got `{}`",
                    evidence.subject().kind_tag()
                ),
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc_core::elf64_loader::{
        ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64,
        ET_EXEC, EV_CURRENT, PAGE_SIZE, PF_R, PF_W,
    };
    const PT_LOAD: u32 = 1;
    use noble_pcc_core::pvh_pt_audit::{
        PTE_NX, PTE_PRESENT, PTE_PS, PTE_WRITABLE, PT_NOTE, R5_BOOT_ENTRY, R5_GPU_LEN,
        R5_GPU_VADDR, R5_GUARD_VADDR, R5_NVME_LEN, R5_NVME_VADDR, R5_PML4_VADDR, R5_RX_PAGE_COUNT,
        XEN_ELFNOTE_PHYS32_ENTRY,
    };

    struct TestPhdr {
        p_type: u32,
        p_flags: u32,
        p_offset: u64,
        p_vaddr: u64,
        p_paddr: u64,
        p_filesz: u64,
        p_memsz: u64,
    }

    fn build_test_elf(e_type: u16, phdrs: &[TestPhdr], total_len: usize) -> Vec<u8> {
        let mut buf = vec![0u8; total_len];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&e_type.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        buf[24..32].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        buf[56..58].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());

        for (i, ph) in phdrs.iter().enumerate() {
            let off = ELF64_EHDR_SIZE + i * usize::from(ELF64_PHENTSIZE);
            buf[off..off + 4].copy_from_slice(&ph.p_type.to_le_bytes());
            buf[off + 4..off + 8].copy_from_slice(&ph.p_flags.to_le_bytes());
            buf[off + 8..off + 16].copy_from_slice(&ph.p_offset.to_le_bytes());
            buf[off + 16..off + 24].copy_from_slice(&ph.p_vaddr.to_le_bytes());
            buf[off + 24..off + 32].copy_from_slice(&ph.p_paddr.to_le_bytes());
            buf[off + 32..off + 40].copy_from_slice(&ph.p_filesz.to_le_bytes());
            buf[off + 40..off + 48].copy_from_slice(&ph.p_memsz.to_le_bytes());
            buf[off + 48..off + 56].copy_from_slice(&0x1000u64.to_le_bytes());
        }
        buf
    }

    fn build_valid_r5_pvh_fixture(nvme_code: &[u8], gpu_code: &[u8]) -> Vec<u8> {
        let rx_file_off = 0x1000usize;
        let rx_size = (R5_RX_PAGE_COUNT as usize) * (PAGE_SIZE as usize);
        let rw_vaddr = R5_PML4_VADDR;
        let rw_file_off = rx_file_off + rx_size;
        let rw_filesz = 6 * (PAGE_SIZE as usize);
        let rw_memsz = 38 * (PAGE_SIZE as usize);
        let total_len = rw_file_off + rw_filesz;
        let note_off_in_rx = 0x0f00usize;
        let note_file_off = rx_file_off + note_off_in_rx;
        let note_vaddr = R5_BOOT_ENTRY + note_off_in_rx as u64;
        let pdpt_vaddr = 0x0021_0000u64;
        let pd_vaddr = 0x0021_1000u64;
        let pt_vaddr = 0x0021_2000u64;

        let mut elf = vec![0u8; total_len];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        elf[24..32].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&3u16.to_le_bytes());

        // PHDR[0]: RX PT_LOAD
        let ph0 = 64usize;
        elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
        elf[ph0 + 8..ph0 + 16].copy_from_slice(&(rx_file_off as u64).to_le_bytes());
        elf[ph0 + 16..ph0 + 24].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[ph0 + 24..ph0 + 32].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[ph0 + 32..ph0 + 40].copy_from_slice(&(rx_size as u64).to_le_bytes());
        elf[ph0 + 40..ph0 + 48].copy_from_slice(&(rx_size as u64).to_le_bytes());
        elf[ph0 + 48..ph0 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        // PHDR[1]: RW PT_LOAD
        let ph1 = ph0 + 56;
        elf[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
        elf[ph1 + 8..ph1 + 16].copy_from_slice(&(rw_file_off as u64).to_le_bytes());
        elf[ph1 + 16..ph1 + 24].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 24..ph1 + 32].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 32..ph1 + 40].copy_from_slice(&(rw_filesz as u64).to_le_bytes());
        elf[ph1 + 40..ph1 + 48].copy_from_slice(&(rw_memsz as u64).to_le_bytes());
        elf[ph1 + 48..ph1 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        // PHDR[2]: PT_NOTE (Xen PHYS32_ENTRY)
        let ph2 = ph1 + 56;
        elf[ph2..ph2 + 4].copy_from_slice(&PT_NOTE.to_le_bytes());
        elf[ph2 + 4..ph2 + 8].copy_from_slice(&PF_R.to_le_bytes());
        elf[ph2 + 8..ph2 + 16].copy_from_slice(&(note_file_off as u64).to_le_bytes());
        elf[ph2 + 16..ph2 + 24].copy_from_slice(&note_vaddr.to_le_bytes());
        elf[ph2 + 24..ph2 + 32].copy_from_slice(&note_vaddr.to_le_bytes());
        elf[ph2 + 32..ph2 + 40].copy_from_slice(&20u64.to_le_bytes());
        elf[ph2 + 40..ph2 + 48].copy_from_slice(&20u64.to_le_bytes());
        elf[ph2 + 48..ph2 + 56].copy_from_slice(&4u64.to_le_bytes());

        // Xen note payload
        elf[note_file_off..note_file_off + 4].copy_from_slice(&4u32.to_le_bytes());
        elf[note_file_off + 4..note_file_off + 8].copy_from_slice(&4u32.to_le_bytes());
        elf[note_file_off + 8..note_file_off + 12]
            .copy_from_slice(&XEN_ELFNOTE_PHYS32_ENTRY.to_le_bytes());
        elf[note_file_off + 12..note_file_off + 16].copy_from_slice(b"Xen\0");
        elf[note_file_off + 16..note_file_off + 20]
            .copy_from_slice(&(R5_BOOT_ENTRY as u32).to_le_bytes());

        // Place NVMe & GPU code payloads
        let nvme_foff = rx_file_off + (R5_NVME_VADDR - R5_BOOT_ENTRY) as usize;
        elf[nvme_foff..nvme_foff + nvme_code.len()].copy_from_slice(nvme_code);
        let gpu_foff = rx_file_off + (R5_GPU_VADDR - R5_BOOT_ENTRY) as usize;
        elf[gpu_foff..gpu_foff + gpu_code.len()].copy_from_slice(gpu_code);

        // 4-level page tables
        elf[rw_file_off..rw_file_off + 8]
            .copy_from_slice(&(pdpt_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pdpt_foff = rw_file_off + PAGE_SIZE as usize;
        elf[pdpt_foff..pdpt_foff + 8]
            .copy_from_slice(&(pd_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pd_foff = rw_file_off + 2 * PAGE_SIZE as usize;
        elf[pd_foff..pd_foff + 8]
            .copy_from_slice(&(PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX).to_le_bytes());
        elf[pd_foff + 8..pd_foff + 16]
            .copy_from_slice(&(pt_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pt_foff = rw_file_off + 3 * PAGE_SIZE as usize;
        for i in 0..15usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT).to_le_bytes());
        }
        for i in 15..48usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
        }
        // PT[48] = 0 (unmapped guard page 0x0023_0000)
        for i in 49..53usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
        }
        elf
    }

    fn make_nvme_requirement(artifact_b3: [u8; 32]) -> ProfileEntry {
        ProfileEntry {
            entry_symbol: "os_nvme_queue_exec".to_string(),
            entry_vaddr: R5_NVME_VADDR,
            expected_len: R5_NVME_LEN,
            expected_spec_id: [0x11; 32],
            expected_contract_id: [0x22; 32],
            expected_abi_id: [0x33; 32],
            candidate_pin: CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3: [0x44; 32],
                expected_artifact_blake3: artifact_b3,
            },
            required_source_observation_model: "noble-storeworld-ssa".to_string(),
            required_target_observation_model: "x86_64-sysv-pvh".to_string(),
            required_composition_theorem: "consumer_sw_pcc_sound_connected_e2e".to_string(),
            required_assumptions: vec![
                "single-core-if=0".to_string(),
                "wx-4kib-pvh-loader".to_string(),
            ],
            connected_proof_available: true,
            missing_obligation_reason: None,
        }
    }

    fn pinned_ssa_from_req(req: &ProfileEntry) -> [u8; 32] {
        match req.candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3,
                expected_artifact_blake3: _,
            } => expected_canonical_ssa_blake3,
            CandidatePinPolicy::BehavioralContractOnly => [0x44; 32],
        }
    }

    fn make_test_replayed_claim(
        req: &ProfileEntry,
        artifact_b3: [u8; 32],
        slot_vaddr: Option<u64>,
    ) -> ReplayedKernelClaim {
        make_test_replayed_claim_with_ssa(req, pinned_ssa_from_req(req), artifact_b3, slot_vaddr)
    }

    fn make_test_replayed_claim_with_ssa(
        req: &ProfileEntry,
        canonical_ssa_blake3: [u8; 32],
        artifact_b3: [u8; 32],
        slot_vaddr: Option<u64>,
    ) -> ReplayedKernelClaim {
        ReplayedKernelClaim::for_unit_test(
            artifact_b3,
            [0x77; 32],
            [0x88; 32],
            ReplayedClaimBinding {
                entry_symbol: req.entry_symbol.clone(),
                slot_vaddr,
                spec_id: req.expected_spec_id,
                contract_id: req.expected_contract_id,
                abi_id: req.expected_abi_id,
                canonical_ssa_blake3,
                source_observation_model: req.required_source_observation_model.clone(),
                target_observation_model: req.required_target_observation_model.clone(),
                composition_theorem_name: req.required_composition_theorem.clone(),
                assumptions: req.required_assumptions.clone(),
            },
        )
        .expect("valid test replayed claim")
    }

    #[test]
    fn valid_r5_static_pvh_boot_audit_admit_entry_and_admitted_os_image() {
        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_valid_r5_pvh_fixture(&nvme_code, &gpu_code);
        let nvme_b3 = *blake3::hash(&nvme_code).as_bytes();

        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid StaticPvh");
        let facts = img.audit_r5_boot().expect("Verus R5 boot audit must pass");
        assert_eq!(facts.boot_entry_vaddr, R5_BOOT_ENTRY);
        assert_eq!(facts.pml4_vaddr, R5_PML4_VADDR);
        assert_eq!(facts.guard_vaddr, R5_GUARD_VADDR);
        assert!(facts.initial_embedded_mappings_only);

        let boot_audit = img
            .audit_r5_boot_bound()
            .expect("bound Verus R5 boot audit");
        let req = make_nvme_requirement(nvme_b3);
        let proof = make_test_replayed_claim(&req, nvme_b3, Some(R5_NVME_VADDR));
        let admitted = img
            .admit_entry(&req, &proof)
            .expect("policy-bound admit_entry must pass");
        assert_eq!(admitted.entry_vaddr(), R5_NVME_VADDR);
        assert_eq!(admitted.image_blake3(), img.image_blake3());
        assert_eq!(admitted.image_generation(), 1);
        assert_eq!(admitted.rx_range().range_blake3(), nvme_b3);

        let total_rx = R5_RX_PAGE_COUNT * PAGE_SIZE;
        let expected_uncovered = total_rx - R5_NVME_LEN;
        let os_img = AdmittedOsImage::admit_static_pvh(
            &img,
            &StaticPvhProfileContract {
                profile_name: "r5-hw-nvme-connected",
                expected_boot_entry_vaddr: R5_BOOT_ENTRY,
                expected_pml4_vaddr: R5_PML4_VADDR,
                expected_guard_vaddr: R5_GUARD_VADDR,
                max_unverified_rx_bytes: expected_uncovered,
                required_entries: std::slice::from_ref(&req),
            },
            boot_audit,
            vec![admitted],
        )
        .expect("AdmittedOsImage must pass at exact ceiling");
        assert_eq!(os_img.total_exec_rx_bytes(), total_rx);
        assert_eq!(os_img.admitted_rx_union_bytes(), R5_NVME_LEN);
        assert_eq!(os_img.unverified_rx_bytes(), expected_uncovered);

        // rel32 call target resolution in VA space -> exact file offset through same LoaderImage
        let (target_va, target_foff) = img
            .resolve_rel32_call_target(VirtAddr(R5_BOOT_ENTRY + 0x100), 0x0000_cf00)
            .expect("rel32 targeting NVMe entry must resolve");
        assert_eq!(target_va, VirtAddr(R5_NVME_VADDR));
        assert_eq!(target_foff, FileOffset(0x1000 + (R5_NVME_VADDR - R5_BOOT_ENTRY)));
    }

    #[test]
    fn kill_wrong_symbol_at_identical_bytes_denied() {
        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_valid_r5_pvh_fixture(&nvme_code, &gpu_code);
        let nvme_b3 = *blake3::hash(&nvme_code).as_bytes();
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap();

        let req = make_nvme_requirement(nvme_b3);
        let mut wrong_sym_req = req.clone();
        wrong_sym_req.entry_symbol = "os_evil_impostor_exec".to_string();
        let proof_wrong_sym = make_test_replayed_claim(&wrong_sym_req, nvme_b3, Some(R5_NVME_VADDR));

        let err = img
            .admit_entry(&req, &proof_wrong_sym)
            .expect_err("wrong symbol at identical bytes MUST fail closed");
        assert_eq!(err.code, E_LOADER_ENTRY_SYMBOL_MISMATCH);
    }

    #[test]
    fn kill_right_proof_for_wrong_slot_denied() {
        // Case A1: GPU slot pins its real bytes, but receives NVMe proof -> E_LOADER_PROOF_ARTIFACT_MISMATCH.
        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_valid_r5_pvh_fixture(&nvme_code, &gpu_code);
        let nvme_b3 = *blake3::hash(&nvme_code).as_bytes();
        let gpu_slice_b3 = *blake3::hash(&gpu_code[..R5_NVME_LEN as usize]).as_bytes();
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap();

        let mut gpu_slot_req = make_nvme_requirement(gpu_slice_b3);
        gpu_slot_req.entry_vaddr = R5_GPU_VADDR;
        let nvme_proof_at_gpu_va =
            make_test_replayed_claim(&make_nvme_requirement(nvme_b3), nvme_b3, Some(R5_GPU_VADDR));

        let err_bytes = img
            .admit_entry(&gpu_slot_req, &nvme_proof_at_gpu_va)
            .expect_err("right proof for wrong slot (different bytes) MUST fail closed");
        assert_eq!(err_bytes.code, E_LOADER_PROOF_ARTIFACT_MISMATCH);

        // Case A2 (Astra Req #2): Fixed-slot ProfileEntry MUST reject `slot_vaddr: None` with
        // `E_LOADER_SLOT_VADDR_MISMATCH`, even on exact matching bytes and identities!
        let nvme_req = make_nvme_requirement(nvme_b3);
        let unpinned_slot_proof = make_test_replayed_claim(&nvme_req, nvme_b3, None);
        let err_none_slot = img
            .admit_entry(&nvme_req, &unpinned_slot_proof)
            .expect_err("fixed-slot ProfileEntry MUST reject slot_vaddr: None");
        assert_eq!(err_none_slot.code, E_LOADER_SLOT_VADDR_MISMATCH);

        // Case B: even if BOTH slots contain identical bytes, a proof bound to slot 0x0020d000
        // MUST be denied when applied to slot 0x0020e000!
        let identical = vec![0x90u8; R5_GPU_LEN as usize];
        let elf_dup = build_valid_r5_pvh_fixture(&identical[..R5_NVME_LEN as usize], &identical);
        let dup_b3 = *blake3::hash(&identical[..R5_NVME_LEN as usize]).as_bytes();
        let img_dup = LoaderImage::<StaticPvh>::from_bytes(elf_dup, 1).unwrap();
        let boot_dup = img_dup.audit_r5_boot_bound().unwrap();

        let mut dup_gpu_slot_req = make_nvme_requirement(dup_b3);
        dup_gpu_slot_req.entry_vaddr = R5_GPU_VADDR;

        let slot_bound_proof =
            make_test_replayed_claim(&make_nvme_requirement(dup_b3), dup_b3, Some(R5_NVME_VADDR));
        let err_slot = img_dup
            .admit_entry(&dup_gpu_slot_req, &slot_bound_proof)
            .expect_err("slot-bound proof for another slot MUST fail closed even on identical bytes");
        assert_eq!(err_slot.code, E_LOADER_SLOT_VADDR_MISMATCH);

        // Case C (Astra Req #2): Even an already-admitted entry for 0x0020d000 MUST be denied at
        // `AdmittedOsImage::admit_static_pvh` when the contract requires slot 0x0020e000!
        let nvme_dup_req = make_nvme_requirement(dup_b3);
        let admitted_at_nvme_slot = img_dup
            .admit_entry(&nvme_dup_req, &slot_bound_proof)
            .expect("valid admission at NVMe slot");
        assert_eq!(admitted_at_nvme_slot.proof_slot_vaddr(), Some(R5_NVME_VADDR));
        let err_os_wrong_slot = AdmittedOsImage::admit_static_pvh(
            &img_dup,
            &StaticPvhProfileContract {
                profile_name: "r5-wrong-slot-check",
                expected_boot_entry_vaddr: R5_BOOT_ENTRY,
                expected_pml4_vaddr: R5_PML4_VADDR,
                expected_guard_vaddr: R5_GUARD_VADDR,
                max_unverified_rx_bytes: R5_RX_PAGE_COUNT * PAGE_SIZE,
                required_entries: std::slice::from_ref(&dup_gpu_slot_req),
            },
            boot_dup,
            vec![admitted_at_nvme_slot],
        )
        .expect_err("AdmittedOsImage::admit_static_pvh MUST reject AdmittedEntry from wrong slot");
        assert_eq!(err_os_wrong_slot.code, E_LOADER_SLOT_VADDR_MISMATCH);
    }

    #[test]
    fn kill_wrong_image_or_generation_denied() {
        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_valid_r5_pvh_fixture(&nvme_code, &gpu_code);
        let nvme_b3 = *blake3::hash(&nvme_code).as_bytes();

        let img_gen1 = LoaderImage::<StaticPvh>::from_bytes(elf.clone(), 1).unwrap();
        let img_gen2 = LoaderImage::<StaticPvh>::from_bytes(elf, 2).unwrap();

        let boot_gen1 = img_gen1.audit_r5_boot_bound().unwrap();
        let boot_gen2 = img_gen2.audit_r5_boot_bound().unwrap();
        let req = make_nvme_requirement(nvme_b3);
        let proof = make_test_replayed_claim(&req, nvme_b3, Some(R5_NVME_VADDR));
        let entry_gen1 = img_gen1.admit_entry(&req, &proof).unwrap();
        let entry_gen2 = img_gen2.admit_entry(&req, &proof).unwrap();

        let contract = StaticPvhProfileContract {
            profile_name: "r5-hw-nvme-connected",
            expected_boot_entry_vaddr: R5_BOOT_ENTRY,
            expected_pml4_vaddr: R5_PML4_VADDR,
            expected_guard_vaddr: R5_GUARD_VADDR,
            max_unverified_rx_bytes: R5_RX_PAGE_COUNT * PAGE_SIZE - R5_NVME_LEN,
            required_entries: std::slice::from_ref(&req),
        };

        // Cross-generation boot_audit -> E_LOADER_IMAGE_MISMATCH
        let err_boot = AdmittedOsImage::admit_static_pvh(&img_gen2, &contract, boot_gen1, vec![entry_gen2])
            .expect_err("wrong generation boot audit MUST fail closed");
        assert_eq!(err_boot.code, E_LOADER_IMAGE_MISMATCH);

        // Cross-generation AdmittedEntry -> E_LOADER_IMAGE_MISMATCH
        let err_entry = AdmittedOsImage::admit_static_pvh(&img_gen2, &contract, boot_gen2, vec![entry_gen1])
            .expect_err("wrong generation AdmittedEntry MUST fail closed");
        assert_eq!(err_entry.code, E_LOADER_IMAGE_MISMATCH);

        // Distinct image bytes at SAME generation -> E_LOADER_IMAGE_MISMATCH
        let mut alt_nvme = nvme_code;
        alt_nvme[0] ^= 0xFF;
        let alt_elf = build_valid_r5_pvh_fixture(&alt_nvme, &gpu_code);
        let alt_img = LoaderImage::<StaticPvh>::from_bytes(alt_elf, 1).unwrap();
        let alt_boot = alt_img.audit_r5_boot_bound().unwrap();
        let err_cross_img =
            AdmittedOsImage::admit_static_pvh(&alt_img, &contract, alt_boot, vec![img_gen1.admit_entry(&req, &proof).unwrap()])
                .expect_err("AdmittedEntry from distinct image bytes MUST fail closed");
        assert_eq!(err_cross_img.code, E_LOADER_IMAGE_MISMATCH);
    }

    #[test]
    fn kill_declarative_and_receipt_only_cannot_construct_replayed_claim() {
        // 1. Empty composition theorem, empty observation model, or zero SSA hash MUST fail closed.
        let base_req = make_nvme_requirement([0x55; 32]);
        let bad_empty_thm = ReplayedKernelClaim::for_unit_test(
            [0x55; 32],
            [0x77; 32],
            [0x88; 32],
            ReplayedClaimBinding {
                entry_symbol: base_req.entry_symbol.clone(),
                slot_vaddr: Some(R5_NVME_VADDR),
                spec_id: base_req.expected_spec_id,
                contract_id: base_req.expected_contract_id,
                abi_id: base_req.expected_abi_id,
                canonical_ssa_blake3: pinned_ssa_from_req(&base_req),
                source_observation_model: "noble-storeworld-ssa".to_string(),
                target_observation_model: "x86_64-sysv-pvh".to_string(),
                composition_theorem_name: "   ".to_string(),
                assumptions: base_req.required_assumptions.clone(),
            },
        )
        .expect_err("empty composition_theorem_name MUST fail closed");
        assert_eq!(bad_empty_thm.code, E_LOADER_INVALID_REPLAYED_CLAIM);

        let bad_zero_ssa = ReplayedKernelClaim::for_unit_test(
            [0x55; 32],
            [0x77; 32],
            [0x88; 32],
            ReplayedClaimBinding {
                entry_symbol: base_req.entry_symbol.clone(),
                slot_vaddr: Some(R5_NVME_VADDR),
                spec_id: base_req.expected_spec_id,
                contract_id: base_req.expected_contract_id,
                abi_id: base_req.expected_abi_id,
                canonical_ssa_blake3: [0u8; 32],
                source_observation_model: "noble-storeworld-ssa".to_string(),
                target_observation_model: "x86_64-sysv-pvh".to_string(),
                composition_theorem_name: "consumer_sw_pcc_sound_connected_e2e".to_string(),
                assumptions: base_req.required_assumptions.clone(),
            },
        )
        .expect_err("zero canonical_ssa_blake3 MUST fail closed");
        assert_eq!(bad_zero_ssa.code, E_LOADER_INVALID_REPLAYED_CLAIM);

        // 2. Verify none of the sealed TCB types derive serde::Deserialize in source.
        let src = include_str!("r5_loader_admission.rs");
        for line in src.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("#[derive(") {
                assert!(
                    !trimmed.contains("Deserialize"),
                    "loader_image.rs MUST NEVER derive Deserialize on sealed TCB types: {trimmed}"
                );
            }
        }
    }

    #[test]
    fn kill_excess_uncovered_rx_bytes_and_missing_required_kernel_denied() {
        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_valid_r5_pvh_fixture(&nvme_code, &gpu_code);
        let nvme_b3 = *blake3::hash(&nvme_code).as_bytes();
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap();
        let boot_audit = img.audit_r5_boot_bound().unwrap();
        let req = make_nvme_requirement(nvme_b3);
        let proof = make_test_replayed_claim(&req, nvme_b3, Some(R5_NVME_VADDR));
        let admitted = img.admit_entry(&req, &proof).unwrap();

        // Ceiling tightened by 1 byte -> E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED
        let too_tight = R5_RX_PAGE_COUNT * PAGE_SIZE - R5_NVME_LEN - 1;
        let err_ceil = AdmittedOsImage::admit_static_pvh(
            &img,
            &StaticPvhProfileContract {
                profile_name: "r5-hw-nvme-connected",
                expected_boot_entry_vaddr: R5_BOOT_ENTRY,
                expected_pml4_vaddr: R5_PML4_VADDR,
                expected_guard_vaddr: R5_GUARD_VADDR,
                max_unverified_rx_bytes: too_tight,
                required_entries: std::slice::from_ref(&req),
            },
            boot_audit,
            vec![admitted.clone()],
        )
        .expect_err("excess uncovered RX bytes MUST fail closed");
        assert_eq!(err_ceil.code, E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED);

        // Missing required kernel -> E_PROFILE_MISSING_CONNECTED_OBLIGATION
        let mut gpu_req = req.clone();
        gpu_req.entry_symbol = "os_gpu_compositor_exec".to_string();
        gpu_req.entry_vaddr = R5_GPU_VADDR;
        gpu_req.expected_len = R5_GPU_LEN;
        gpu_req.connected_proof_available = false;
        gpu_req.missing_obligation_reason = Some("missing GPU connected proof".to_string());
        let both = [req, gpu_req];
        let err_missing = AdmittedOsImage::admit_static_pvh(
            &img,
            &StaticPvhProfileContract {
                profile_name: "r5-hw-full",
                expected_boot_entry_vaddr: R5_BOOT_ENTRY,
                expected_pml4_vaddr: R5_PML4_VADDR,
                expected_guard_vaddr: R5_GUARD_VADDR,
                max_unverified_rx_bytes: R5_RX_PAGE_COUNT * PAGE_SIZE,
                required_entries: &both,
            },
            boot_audit,
            vec![admitted],
        )
        .expect_err("missing required GPU connected obligation MUST fail closed");
        assert_eq!(err_missing.code, E_PROFILE_MISSING_CONNECTED_OBLIGATION);
    }

    #[test]
    fn kill_tampered_r5_guard_page_rejected_by_verus_boot_audit() {
        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let mut elf = build_valid_r5_pvh_fixture(&nvme_code, &gpu_code);
        // Map guard page PT[48] -> Verus audit_r5_boot_image MUST reject!
        let rw_file_off = 0x1000 + (R5_RX_PAGE_COUNT as usize) * (PAGE_SIZE as usize);
        let pt_foff = rw_file_off + 3 * (PAGE_SIZE as usize);
        let guard_pte = R5_GUARD_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX;
        elf[pt_foff + 48 * 8..pt_foff + 48 * 8 + 8].copy_from_slice(&guard_pte.to_le_bytes());

        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap();
        let err = img
            .audit_r5_boot()
            .expect_err("mapped guard page MUST fail Verus boot audit");
        assert_eq!(err.code, E_LOADER_R5_BOOT_AUDIT);
        assert!(err.message.contains("GuardPageMapped"));
    }


    #[test]
    fn kill_generic_store_world_evidence_denied_on_identical_nvme_bytes() {
        use crate::release::check::{CONNECTED_NVME_E2E_ASSUMPTIONS, CONNECTED_NVME_E2E_THEOREM};

        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_valid_r5_pvh_fixture(&nvme_code, &gpu_code);
        let nvme_b3 = *blake3::hash(&nvme_code).as_bytes();
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid StaticPvh");

        let mut req = make_nvme_requirement(nvme_b3);
        req.required_assumptions = CONNECTED_NVME_E2E_ASSUMPTIONS
            .iter()
            .map(|s| (*s).to_string())
            .collect();

        let req_ssa = pinned_ssa_from_req(&req);
        let mk_binding = |thm: &str| ConnectedEvidenceIdentity {
            entry_symbol: req.entry_symbol.clone(),
            slot_vaddr: Some(R5_NVME_VADDR),
            spec_id: req.expected_spec_id,
            contract_id: req.expected_contract_id,
            abi_id: req.expected_abi_id,
            canonical_ssa_blake3: req_ssa,
            composition_theorem: thm.to_string(),
        };

        // 1. Generic `Subject::StoreWorld` evidence for the IDENTICAL 3,433 bytes:
        let generic_evidence = ReleaseEvidence::for_unit_test_with_subject(
            Subject::StoreWorld {
                fn_name: req.entry_symbol.clone(),
                ssa_blake3: req_ssa,
                elf_text_blake3: nvme_b3,
                stmt_blake3: [0x99; 32],
            },
            vec![
                "sw_store_world_pcc_sound".to_string(),
                "sw_inclusive_resource_sound".to_string(),
                "sw_entry_pre_nonvacuous".to_string(),
            ],
        );

        // 1A: Requesting connected theorem against generic evidence -> DENIED!
        let err_generic_conn = ReplayedKernelClaim::from_release_evidence(
            &generic_evidence,
            mk_binding(CONNECTED_NVME_E2E_THEOREM),
        )
        .expect_err("generic StoreWorld evidence MUST NOT mint connected claim");
        assert_eq!(err_generic_conn.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        // 1B: Even requesting `"sw_store_world_pcc_sound"` against generic evidence -> DENIED!
        let err_generic_self = ReplayedKernelClaim::from_release_evidence(
            &generic_evidence,
            mk_binding("sw_store_world_pcc_sound"),
        )
        .expect_err("generic byte-refinement theorem MUST NOT mint connected ReplayedKernelClaim");
        assert_eq!(err_generic_self.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        // 1C: Component `.so` `Subject::StoreWorldRegallocLinked` evidence -> DENIED as non-shipping-PVH!
        let regalloc_linked_evidence = ReleaseEvidence::for_unit_test_with_subject(
            Subject::StoreWorldRegallocLinked {
                fn_name: req.entry_symbol.clone(),
                ssa_blake3: req_ssa,
                alloc_map_blake3: [0x77; 32],
                elf_text_blake3: nvme_b3,
                stmt_blake3: [0x88; 32],
                callee_count: 1,
            },
            vec!["NoblePccRegAllocLinked_test.consumer_ra_linked_pcc_sound".to_string()],
        );
        let err_ra_linked = ReplayedKernelClaim::from_release_evidence(
            &regalloc_linked_evidence,
            mk_binding(CONNECTED_NVME_E2E_THEOREM),
        )
        .expect_err("component .so StoreWorldRegallocLinked evidence MUST NOT mint shipping PVH claim");
        assert_eq!(err_ra_linked.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        // 2. Connected subject whose `verified_theorem_names()` OMITS the connected theorem -> DENIED!
        let incomplete_connected_evidence = ReleaseEvidence::for_unit_test_with_subject(
            Subject::StoreWorldConnectedNvme {
                fn_name: req.entry_symbol.clone(),
                ssa_blake3: req_ssa,
                elf_text_blake3: nvme_b3,
                stmt_blake3: [0x99; 32],
                connected_theorem: CONNECTED_NVME_E2E_THEOREM.to_string(),
            },
            vec!["sw_store_world_pcc_sound".to_string()],
        );
        let err_incomplete = ReplayedKernelClaim::from_release_evidence(
            &incomplete_connected_evidence,
            mk_binding(CONNECTED_NVME_E2E_THEOREM),
        )
        .expect_err("evidence omitting connected theorem from verified_theorem_names MUST fail");
        assert_eq!(err_incomplete.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        // 3. Genuine connected `Subject::StoreWorldConnectedNvme` evidence containing
        //    `consumer_sw_pcc_sound_connected_e2e` -> SUCCEEDS and admits on the EXACT SAME ELF!
        let connected_evidence = ReleaseEvidence::for_unit_test_with_subject(
            Subject::StoreWorldConnectedNvme {
                fn_name: req.entry_symbol.clone(),
                ssa_blake3: req_ssa,
                elf_text_blake3: nvme_b3,
                stmt_blake3: [0xAA; 32],
                connected_theorem: CONNECTED_NVME_E2E_THEOREM.to_string(),
            },
            vec![
                "sw_store_world_pcc_sound".to_string(),
                "sw_inclusive_resource_sound".to_string(),
                "sw_entry_pre_nonvacuous".to_string(),
                "consumer_swParsedProg_eq".to_string(),
                "consumer_swParsedEntryPre_eq".to_string(),
                "consumer_swLinkedImageChunks_eq".to_string(),
                "consumer_swCallerChunks_eq".to_string(),
                CONNECTED_NVME_E2E_THEOREM.to_string(),
            ],
        );
        let claim = ReplayedKernelClaim::from_release_evidence(
            &connected_evidence,
            mk_binding(CONNECTED_NVME_E2E_THEOREM),
        )
        .expect("genuine connected evidence MUST mint ReplayedKernelClaim");
        assert_eq!(claim.composition_theorem_name(), CONNECTED_NVME_E2E_THEOREM);
        assert_eq!(claim.source_observation_model(), "noble-storeworld-ssa");
        assert_eq!(claim.target_observation_model(), "x86_64-sysv-pvh");
        assert_eq!(claim.artifact_blake3(), nvme_b3);

        let admitted = img
            .admit_entry(&req, &claim)
            .expect("genuine connected ReplayedKernelClaim MUST admit the NVMe slot");
        assert_eq!(admitted.composition_theorem_name(), CONNECTED_NVME_E2E_THEOREM);
        assert_eq!(admitted.rx_range().range_blake3(), nvme_b3);
    }

    /// Astra Amendment #1: `CandidatePinPolicy::BehavioralContractOnly` MUST be unconditionally
    /// refused with `E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED` at BOTH public authority constructors
    /// (`LoaderImage::<StaticPvh>::admit_entry` AND `AdmittedOsImage::admit_static_pvh`) — NEVER
    /// minting `AdmittedEntry` or `AdmittedOsImage` even in unit tests.
    #[test]
    fn kill_behavioral_contract_only_denied_at_both_admission_authorities() {
        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_valid_r5_pvh_fixture(&nvme_code, &gpu_code);
        let nvme_b3 = *blake3::hash(&nvme_code).as_bytes();
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid StaticPvh");
        let boot_audit = img.audit_r5_boot_bound().expect("bound boot audit");

        let pinned_req = make_nvme_requirement(nvme_b3);
        let proof = make_test_replayed_claim(&pinned_req, nvme_b3, Some(R5_NVME_VADDR));
        let pinned_admitted = img
            .admit_entry(&pinned_req, &proof)
            .expect("pinned admission succeeds");

        let mut behavioral_req = pinned_req;
        behavioral_req.candidate_pin = CandidatePinPolicy::BehavioralContractOnly;

        // 1. Denied at `LoaderImage::<StaticPvh>::admit_entry`
        let err_admit_entry = img
            .admit_entry(&behavioral_req, &proof)
            .expect_err("BehavioralContractOnly MUST be denied at admit_entry");
        assert_eq!(err_admit_entry.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);

        // 2. Denied at `AdmittedOsImage::admit_static_pvh` (both with empty entries and with a
        //    valid pinned AdmittedEntry supplied)
        let contract = StaticPvhProfileContract {
            profile_name: "r5-behavioral-only-forbidden",
            expected_boot_entry_vaddr: R5_BOOT_ENTRY,
            expected_pml4_vaddr: R5_PML4_VADDR,
            expected_guard_vaddr: R5_GUARD_VADDR,
            max_unverified_rx_bytes: R5_RX_PAGE_COUNT * PAGE_SIZE - R5_NVME_LEN,
            required_entries: std::slice::from_ref(&behavioral_req),
        };
        let err_os_empty =
            AdmittedOsImage::admit_static_pvh(&img, &contract, boot_audit, Vec::new())
                .expect_err("BehavioralContractOnly MUST be denied at admit_static_pvh (empty)");
        assert_eq!(err_os_empty.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);

        let err_os_with_entry =
            AdmittedOsImage::admit_static_pvh(&img, &contract, boot_audit, vec![pinned_admitted])
                .expect_err("BehavioralContractOnly MUST be denied at admit_static_pvh (populated)");
        assert_eq!(err_os_with_entry.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);
    }

    /// Pure non-admission `PolicyIdentityMatch` accepts distinct Candidates A & B sharing the exact
    /// same behavioral `(spec_id, contract_id, abi_id)` while rejecting wrong `slot_vaddr`
    /// (including `None`), wrong `spec_id`/`contract_id`/`abi_id`, wrong `entry_symbol`, wrong
    /// `composition_theorem`, wrong observation models, and wrong assumptions.
    #[test]
    fn policy_identity_match_multi_candidate_ab_and_negative_controls() {
        let ssa_a = [0xA1u8; 32];
        let art_a = [0xA2u8; 32];
        let ssa_b = [0xB1u8; 32];
        let art_b = [0xB2u8; 32];

        let mut pinned_a_req = make_nvme_requirement(art_a);
        pinned_a_req.candidate_pin = CandidatePinPolicy::PinnedCandidate {
            expected_canonical_ssa_blake3: ssa_a,
            expected_artifact_blake3: art_a,
        };
        let mut behavioral_req = pinned_a_req.clone();
        behavioral_req.candidate_pin = CandidatePinPolicy::BehavioralContractOnly;

        let claim_a =
            make_test_replayed_claim_with_ssa(&behavioral_req, ssa_a, art_a, Some(R5_NVME_VADDR));
        let claim_b =
            make_test_replayed_claim_with_ssa(&behavioral_req, ssa_b, art_b, Some(R5_NVME_VADDR));

        // 1. BehavioralContractOnly matcher accepts BOTH Candidate A and Candidate B under the
        //    exact same `(spec_id, contract_id, abi_id)`!
        let match_a = behavioral_req
            .matches_policy_identity(&claim_a)
            .expect("Candidate A must match behavioral policy identity");
        let match_b = behavioral_req
            .matches_policy_identity(&claim_b)
            .expect("Candidate B must match behavioral policy identity");
        assert_eq!(match_a.entry_symbol(), "os_nvme_queue_exec");
        assert_eq!(match_a.entry_vaddr(), R5_NVME_VADDR);
        assert_eq!(match_a.spec_id(), match_b.spec_id());
        assert_eq!(match_a.contract_id(), match_b.contract_id());
        assert_eq!(match_a.abi_id(), match_b.abi_id());
        assert_eq!(match_a.candidate_canonical_ssa_blake3(), ssa_a);
        assert_eq!(match_a.candidate_artifact_blake3(), art_a);
        assert_eq!(match_b.candidate_canonical_ssa_blake3(), ssa_b);
        assert_eq!(match_b.candidate_artifact_blake3(), art_b);
        assert_ne!(
            match_a.candidate_canonical_ssa_blake3(),
            match_b.candidate_canonical_ssa_blake3()
        );
        assert_ne!(
            match_a.candidate_artifact_blake3(),
            match_b.candidate_artifact_blake3()
        );
        assert_eq!(
            match_a.candidate_pin(),
            CandidatePinPolicy::BehavioralContractOnly
        );
        assert_eq!(
            match_a.composition_theorem_name(),
            "consumer_sw_pcc_sound_connected_e2e"
        );

        // 2. PinnedCandidate accepts Candidate A, rejects Candidate B (wrong SSA / wrong artifact).
        assert!(pinned_a_req.matches_policy_identity(&claim_a).is_ok());
        assert_eq!(
            pinned_a_req
                .matches_policy_identity(&claim_b)
                .unwrap_err()
                .code,
            E_LOADER_CLAIM_POLICY_MISMATCH
        );
        let claim_a_wrong_art =
            make_test_replayed_claim_with_ssa(&behavioral_req, ssa_a, art_b, Some(R5_NVME_VADDR));
        assert_eq!(
            pinned_a_req
                .matches_policy_identity(&claim_a_wrong_art)
                .unwrap_err()
                .code,
            E_LOADER_PROOF_ARTIFACT_MISMATCH
        );

        // 3. Rejects `slot_vaddr: None` and wrong `slot_vaddr: Some(R5_GPU_VADDR)`.
        let claim_none_slot = make_test_replayed_claim_with_ssa(&behavioral_req, ssa_a, art_a, None);
        assert_eq!(
            behavioral_req
                .matches_policy_identity(&claim_none_slot)
                .unwrap_err()
                .code,
            E_LOADER_SLOT_VADDR_MISMATCH
        );
        let claim_wrong_slot =
            make_test_replayed_claim_with_ssa(&behavioral_req, ssa_a, art_a, Some(R5_GPU_VADDR));
        assert_eq!(
            behavioral_req
                .matches_policy_identity(&claim_wrong_slot)
                .unwrap_err()
                .code,
            E_LOADER_SLOT_VADDR_MISMATCH
        );

        // 4. Rejects wrong `contract_id`, wrong `abi_id`, wrong `spec_id`.
        let mut bad_contract_req = behavioral_req.clone();
        bad_contract_req.expected_contract_id = [0x99; 32];
        assert_eq!(
            bad_contract_req
                .matches_policy_identity(&claim_a)
                .unwrap_err()
                .code,
            E_LOADER_CLAIM_POLICY_MISMATCH
        );
        let mut bad_abi_req = behavioral_req.clone();
        bad_abi_req.expected_abi_id = [0x98; 32];
        assert_eq!(
            bad_abi_req
                .matches_policy_identity(&claim_a)
                .unwrap_err()
                .code,
            E_LOADER_CLAIM_POLICY_MISMATCH
        );
        let mut bad_spec_req = behavioral_req.clone();
        bad_spec_req.expected_spec_id = [0x97; 32];
        assert_eq!(
            bad_spec_req
                .matches_policy_identity(&claim_a)
                .unwrap_err()
                .code,
            E_LOADER_CLAIM_POLICY_MISMATCH
        );

        // 5. Rejects wrong `composition_theorem`, wrong `entry_symbol`, wrong observation model,
        //    wrong assumptions, and missing connected obligation.
        let mut bad_thm_req = behavioral_req.clone();
        bad_thm_req.required_composition_theorem = "sw_store_world_pcc_sound".to_string();
        assert_eq!(
            bad_thm_req
                .matches_policy_identity(&claim_a)
                .unwrap_err()
                .code,
            E_LOADER_COMPOSITION_THEOREM_MISMATCH
        );

        let mut bad_sym_req = behavioral_req.clone();
        bad_sym_req.entry_symbol = "os_other_exec".to_string();
        assert_eq!(
            bad_sym_req
                .matches_policy_identity(&claim_a)
                .unwrap_err()
                .code,
            E_LOADER_ENTRY_SYMBOL_MISMATCH
        );

        let mut bad_obs_req = behavioral_req.clone();
        bad_obs_req.required_target_observation_model = "aarch64-pvh".to_string();
        assert_eq!(
            bad_obs_req
                .matches_policy_identity(&claim_a)
                .unwrap_err()
                .code,
            E_LOADER_OBSERVATION_MODEL_MISMATCH
        );

        let mut bad_assump_req = behavioral_req.clone();
        bad_assump_req.required_assumptions = vec!["single-core-if=0".to_string()];
        assert_eq!(
            bad_assump_req
                .matches_policy_identity(&claim_a)
                .unwrap_err()
                .code,
            E_LOADER_ASSUMPTION_MISMATCH
        );

        let mut unavail_req = behavioral_req;
        unavail_req.connected_proof_available = false;
        assert_eq!(
            unavail_req
                .matches_policy_identity(&claim_a)
                .unwrap_err()
                .code,
            E_PROFILE_MISSING_CONNECTED_OBLIGATION
        );
    }

    /// Blocker #9 unit test: detached human approval record over frozen Step 2 dossier MUST pass
    /// verbatim and fail closed with `E_PROFILE_DOSSIER_APPROVAL_INVALID` on any missing/tampered byte.
    #[test]
    fn step2_detached_dossier_approval_positive_and_tamper_negative_controls() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let approval_path = repo_root.join(STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH);
        let verified = VerifiedDossierApproval::verify_step2_composed_nvme_approval_path(
            &approval_path,
        )
        .expect("committed Step 2 detached approval record MUST pass verification");
        assert_eq!(verified.approved_by(), "Britton");
        assert_eq!(verified.approved_at_utc(), "2026-12-06T19:04:06Z");
        assert_eq!(
            verified.signature_kind(),
            STEP2_COMPOSED_AUTH_NVME_APPROVAL_SIGNATURE_KIND
        );
        assert_eq!(
            blake3::Hash::from_bytes(verified.dossier_blake3())
                .to_hex()
                .as_str(),
            PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3
        );
        assert_eq!(
            blake3::Hash::from_bytes(verified.approval_blake3())
                .to_hex()
                .as_str(),
            PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3
        );

        // Missing file MUST fail closed.
        let missing_err = VerifiedDossierApproval::verify_step2_composed_nvme_approval_path(
            &repo_root.join("tools/noble-spec-dossier/dossiers/nonexistent.approval.json"),
        )
        .expect_err("missing detached approval record MUST fail closed");
        assert_eq!(missing_err.code, E_PROFILE_DOSSIER_APPROVAL_INVALID);

        // Single-byte tamper in approved_by, dossier_blake3, or flush_requires_write MUST fail closed.
        let raw = fs::read_to_string(&approval_path).expect("read approval JSON");
        for (label, from, to) in [
            ("tamper approved_by", "\"Britton\"", "\"Agent\""),
            (
                "tamper dossier_blake3",
                PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3,
                "0000000000000000000000000000000000000000000000000000000000000001",
            ),
            (
                "tamper flush_requires_write",
                "\"flush_requires_write\": true",
                "\"flush_requires_write\": false",
            ),
            ("add unknown field", "}\n", ", \"extra\": 1}\n"),
        ] {
            let tampered = raw.replacen(from, to, 1);
            assert_ne!(tampered, raw, "tamper `{label}` must modify JSON");
            let err = VerifiedDossierApproval::verify_step2_composed_nvme_approval_bytes(
                tampered.as_bytes(),
            )
            .expect_err(&format!("tamper `{label}` MUST fail closed"));
            assert_eq!(
                err.code, E_PROFILE_DOSSIER_APPROVAL_INVALID,
                "tamper `{label}` returned unexpected error {err}"
            );
        }
    }



    #[test]
    fn generic_non_connected_gpu_evidence_and_legacy_behavioral_only_fail_closed() {
        use crate::release::check::CONNECTED_GPU_E2E_THEOREM;
        let gpu_ssa_b3 = *blake3::hash(b"test-gpu-ssa").as_bytes();
        let gpu_art_b3 = *blake3::hash(b"test-gpu-bytes").as_bytes();
        let generic_gpu_ev = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            Subject::StoreWorld {
                fn_name: "os_gpu_compositor_exec".to_string(),
                ssa_blake3: gpu_ssa_b3,
                elf_text_blake3: gpu_art_b3,
                stmt_blake3: [0x11u8; 32],
            },
            vec![
                "sw_store_world_pcc_sound".to_string(),
                "sw_inclusive_resource_sound".to_string(),
                "sw_entry_pre_nonvacuous".to_string(),
            ],
            [0x22u8; 32],
            Some(872),
        );
        let err_generic_gpu = ReplayedKernelClaim::from_release_evidence(
            &generic_gpu_ev,
            ConnectedEvidenceIdentity {
                entry_symbol: "os_gpu_compositor_exec".to_string(),
                slot_vaddr: Some(R5_GPU_VADDR),
                spec_id: [0x33u8; 32],
                contract_id: [0x44u8; 32],
                abi_id: [0x55u8; 32],
                canonical_ssa_blake3: gpu_ssa_b3,
                composition_theorem: CONNECTED_GPU_E2E_THEOREM.to_string(),
            },
        )
        .expect_err("generic non-connected GPU evidence MUST fail closed");
        assert_eq!(err_generic_gpu.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        let elf = build_test_elf(
            ET_EXEC,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x10_0000,
                p_filesz: 0x40,
                p_memsz: 0x40,
            }],
            0x2000,
        );
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid synthetic PVH ELF");
        let behavioral_entry = ProfileEntry {
            entry_symbol: "os_nvme_queue_exec".to_string(),
            entry_vaddr: 0x10_0000,
            expected_len: 2,
            expected_spec_id: [0x33u8; 32],
            expected_contract_id: [0x44u8; 32],
            expected_abi_id: [0x55u8; 32],
            candidate_pin: CandidatePinPolicy::BehavioralContractOnly,
            required_source_observation_model: "noble-storeworld-ssa".to_string(),
            required_target_observation_model: "x86_64-sysv-pvh".to_string(),
            required_composition_theorem: "consumer_sw_pcc_sound_connected_e2e".to_string(),
            required_assumptions: vec!["single-core-if=0".to_string()],
            connected_proof_available: true,
            missing_obligation_reason: None,
        };
        let dummy_claim = ReplayedKernelClaim::for_unit_test(
            [0x11; 32],
            [0x22; 32],
            [0x33; 32],
            ReplayedClaimBinding {
                entry_symbol: behavioral_entry.entry_symbol.clone(),
                slot_vaddr: Some(behavioral_entry.entry_vaddr),
                spec_id: behavioral_entry.expected_spec_id,
                contract_id: behavioral_entry.expected_contract_id,
                abi_id: behavioral_entry.expected_abi_id,
                canonical_ssa_blake3: [0x44; 32],
                source_observation_model: behavioral_entry.required_source_observation_model.clone(),
                target_observation_model: behavioral_entry.required_target_observation_model.clone(),
                composition_theorem_name: behavioral_entry.required_composition_theorem.clone(),
                assumptions: behavioral_entry.required_assumptions.clone(),
            },
        )
        .expect("build test claim");
        let err = img
            .admit_entry(&behavioral_entry, &dummy_claim)
            .expect_err("admit_entry MUST refuse BehavioralContractOnly");
        assert_eq!(err.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);
    }
}
