#![forbid(unsafe_code)]
//! Autonomous Proof-Carrying RSI Kernel Foundry (`noble-workflow-tools::rsi_foundry`).
//!
//! Hexagonal, deterministic pure core for zero-trust candidate search, 4-layer semantic
//! early cutoff, strictly-tighter `ProvenBound` monotonicity, fail-closed `.npkg` hot-swap
//! compatibility verification, and Mantle `castore` staging.
//!
//! ## Security & Trust Boundary (Noble Never-Regress #1, #13, #15, #16)
//! - Strictly **OUT OF THE TCB** (`foundry_trust_role: "untrusted_search_orchestrator"`).
//! - NEVER synthesizes `independent_kernel_verified: true` or `execution_admitted: true`.
//! - `execution_admitted` is ALWAYS `false` unless backed by a sealed, private-constructor,
//!   zero-`Deserialize` consumer witness minted solely by `ConsumerAdmissionPolicy::authorize`
//!   ([`AdmissionCapability`]) or `NoStdLeanKernel::verify_option_b_export`
//!   ([`CheckedExportReceipt`]).
//! - Frozen `spec_id` immutability is enforced fail-closed against BOTH candidate metadata
//!   AND the cryptographically verified `.npkg` binary header (`E_FOUNDRY_SPEC_ID_MUTATED`).
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digest,
//!   binding, or gate functions, ZERO `Deserialize` on witness/verdict/incumbent/ledger types.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::PathBuf;

use noble_verify_core::evidence::AdmissionCapability;
use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat,
    NpkgContainerView, NpkgCoreAuth, NpkgCoreError, NpkgCoreErrorKind, NpkgCoreIsaProfile,
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION_V2,
};
use noble_verify_core::npkg_recipe::{
    diff_npkg_provenance, evaluate_npkg_upgrade_gate, NpkgCompactWitnessKind,
    NpkgCompactWitnessTrustRole, NpkgCompactWitnessV1, NpkgRecipeError, NpkgRecipeProvenanceV1,
    NpkgSemanticDiff, NpkgSliceRecipeEntry, NpkgUpgradeDecision, E_NPKG_RECIPE_MISSING_FIELD,
    E_NPKG_RECIPE_SLICE_MISMATCH, E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
    MANTLE_CASTORE_ROOT_PREFIX,
};
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_core::ports::{CheckedExportReceipt, NOSTD_LEAN_KERNEL_ID};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::{
    validate_blake3_hex64, NobleRecipeV1, NobleRecipeV1Params, RecipeTransformKind,
};
use noble_verify_core::resource_bound::{
    compare_bounds, BoundOrder, ProvenBound, ResourceUnit,
};
use serde::Serialize;

/// Canonical schema tag for RSI Foundry reports and ledgers.
pub const FOUNDRY_SCHEMA_V1: &str = "noble-rsi-foundry/v1";
/// Domain separator for hash-chained [`FoundryLedgerEntry`] digests.
pub const FOUNDRY_LEDGER_ENTRY_DOMAIN_V1: &str = "noble-rsi-foundry-ledger-entry/v1";
/// Honest trust role stamped on EVERY verdict and ledger entry produced by this orchestrator.
pub const FOUNDRY_TRUST_ROLE: &str = "untrusted_search_orchestrator";
/// Domain-separated label for the Lean-proved peephole rewrite rule used in compact traces.
pub const FOUNDRY_PROVED_REWRITE_RULE_LABEL: &[u8] =
    b"noble-rewrite-rule/v1:NobleRewriteTrace.ruleShiftByOneCompact";
/// Hard upper bound on entries retained in a single [`FoundryLedger`].
pub const MAX_FOUNDRY_LEDGER_ENTRIES: usize = 4096;
/// Hard upper bound on distinct [`ProvenBound`] measures tracked per incumbent/candidate.
pub const MAX_FOUNDRY_BOUNDS: usize = 8;

/// Denial code: candidate attempted to mutate frozen `spec_id` (declared or `.npkg` header).
pub const E_FOUNDRY_SPEC_ID_MUTATED: &str = "E_FOUNDRY_SPEC_ID_MUTATED";
/// Denial code: candidate failed constant-time verification gate (`ct_checked == false`).
pub const E_FOUNDRY_CT_GATE_FAILED: &str = "E_FOUNDRY_CT_GATE_FAILED";
/// Denial code: candidate executable byte length exceeded policy budget or was zero.
pub const E_FOUNDRY_BUDGET_EXCEEDED: &str = "E_FOUNDRY_BUDGET_EXCEEDED";
/// Denial code: declared `exec_byte_len` disagrees with verified `.npkg` `exec_text` length.
pub const E_FOUNDRY_EXEC_LEN_MISMATCH: &str = "E_FOUNDRY_EXEC_LEN_MISMATCH";
/// Denial code: `.npkg` bytes failed BLAKE3 self-digest or structural integrity verification.
pub const E_FOUNDRY_ARTIFACT_TAMPERED: &str = "E_FOUNDRY_ARTIFACT_TAMPERED";
/// Denial code: candidate bounds cannot be compared with incumbent bounds.
pub const E_FOUNDRY_BOUND_INCOMPATIBLE: &str = "E_FOUNDRY_BOUND_INCOMPATIBLE";
/// Denial code: incumbent or candidate supplied zero `ProvenBound` measures.
pub const E_FOUNDRY_EMPTY_BOUNDS: &str = "E_FOUNDRY_EMPTY_BOUNDS";
/// Denial code: duplicate `ResourceUnit` in `bounds` list.
pub const E_FOUNDRY_DUPLICATE_BOUND_UNIT: &str = "E_FOUNDRY_DUPLICATE_BOUND_UNIT";
/// Denial code: Mantle `castore` staging failed closed.
pub const E_FOUNDRY_CASTORE_STAGE_FAILED: &str = "E_FOUNDRY_CASTORE_STAGE_FAILED";
/// Denial code: [`FoundryLedger`] reached [`MAX_FOUNDRY_LEDGER_ENTRIES`].
pub const E_FOUNDRY_LEDGER_CAPACITY: &str = "E_FOUNDRY_LEDGER_CAPACITY";
/// Denial code: hash-chain verification detected tampering in [`FoundryLedger`].
pub const E_FOUNDRY_LEDGER_TAMPERED: &str = "E_FOUNDRY_LEDGER_TAMPERED";
/// Denial code: malformed foundry input parameter.
pub const E_FOUNDRY_INVALID_INPUT: &str = "E_FOUNDRY_INVALID_INPUT";

/// Fail-closed error returned by RSI Foundry constructors, staging adapters, and ledger verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundryError {
    pub code: &'static str,
    pub message: String,
}

impl FoundryError {
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for FoundryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for FoundryError {}

fn hash_len_prefixed_str(h: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(s.as_bytes());
    h.update(&[0u8]);
}

// ============================================================================
// 1. Honest Trust-Boundary Accounting (Never-Regress #1 & #15)
// ============================================================================

/// Sealed consumer verification witness attached to a candidate.
///
/// Only genuine private-constructor types from `noble-verify-core` (`AdmissionCapability`
/// minted by `ConsumerAdmissionPolicy::authorize`, or `CheckedExportReceipt` minted by
/// `NoStdLeanKernel::verify_option_b_export`) are representable; raw booleans or untrusted
/// strings can NEVER flip `execution_admitted`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundryConsumerWitness {
    /// Optional sealed `AdmissionCapability` minted by `ConsumerAdmissionPolicy::authorize`.
    pub admission_capability: Option<Box<AdmissionCapability>>,
    /// Optional sealed `CheckedExportReceipt` minted by `NoStdLeanKernel::verify_option_b_export`.
    pub nostd_kernel_receipt: Option<Box<CheckedExportReceipt>>,
}

impl FoundryConsumerWitness {
    /// Default witness for untrusted search orchestration (`execution_admitted: false`).
    #[must_use]
    pub const fn none() -> Self {
        Self {
            admission_capability: None,
            nostd_kernel_receipt: None,
        }
    }
}

/// Structured audit record explaining whether execution admission has been granted.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum FoundryExecutionAdmission {
    /// Search orchestrator output only — execution is NOT admitted.
    NotAdmitted,
    /// Backed by a consumer-authorized `AdmissionCapability`.
    ConsumerAdmissionCapability {
        capability_digest_hex: String,
        profile: String,
    },
    /// Backed by a `NoStdLeanKernel` CIC typecheck + C1 AST/DAG audit receipt.
    NoStdLeanKernelReceipt {
        kernel_id: &'static str,
        theorem_name: String,
        export_blake3_hex: String,
    },
}

/// Honest trust-boundary accounting attached to every foundry incumbent, verdict, and ledger entry.
///
/// Explicitly records `foundry_trust_role: "untrusted_search_orchestrator"` and
/// `execution_admitted: false` unless backed by a sealed consumer-verified
/// `AdmissionCapability` or `NoStdLeanKernel` `CheckedExportReceipt`.
/// ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FoundryTrustAccounting {
    pub foundry_trust_role: &'static str,
    pub execution_admitted: bool,
    pub admission_basis: FoundryExecutionAdmission,
}

impl FoundryTrustAccounting {
    /// Default accounting for untrusted search orchestration (`execution_admitted: false`).
    #[must_use]
    pub const fn untrusted_search_only() -> Self {
        Self {
            foundry_trust_role: FOUNDRY_TRUST_ROLE,
            execution_admitted: false,
            admission_basis: FoundryExecutionAdmission::NotAdmitted,
        }
    }

    /// Derive trust accounting strictly from a sealed [`FoundryConsumerWitness`].
    #[must_use]
    pub fn from_consumer_witness(witness: &FoundryConsumerWitness) -> Self {
        let FoundryConsumerWitness {
            admission_capability,
            nostd_kernel_receipt,
        } = witness;
        if let Some(cap) = admission_capability {
            let basis = FoundryExecutionAdmission::ConsumerAdmissionCapability {
                capability_digest_hex: encode_hex(&cap.capability_blake3()),
                profile: cap.profile().as_str().to_string(),
            };
            let admitted = !matches!(basis, FoundryExecutionAdmission::NotAdmitted);
            return Self {
                foundry_trust_role: FOUNDRY_TRUST_ROLE,
                execution_admitted: admitted,
                admission_basis: basis,
            };
        }
        if let Some(receipt) = nostd_kernel_receipt {
            if receipt.kernel_id() != NOSTD_LEAN_KERNEL_ID {
                return Self::untrusted_search_only();
            }
            let basis = FoundryExecutionAdmission::NoStdLeanKernelReceipt {
                kernel_id: receipt.kernel_id(),
                theorem_name: receipt.theorem_name().to_string(),
                export_blake3_hex: encode_hex(&receipt.export_blake3()),
            };
            let admitted = !matches!(basis, FoundryExecutionAdmission::NotAdmitted);
            return Self {
                foundry_trust_role: FOUNDRY_TRUST_ROLE,
                execution_admitted: admitted,
                admission_basis: basis,
            };
        }
        Self::untrusted_search_only()
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            foundry_trust_role,
            execution_admitted,
            admission_basis,
        } = self;
        hash_len_prefixed_str(h, foundry_trust_role);
        h.update(&[u8::from(*execution_admitted)]);
        match admission_basis {
            FoundryExecutionAdmission::NotAdmitted => {
                hash_len_prefixed_str(h, "not_admitted");
            }
            FoundryExecutionAdmission::ConsumerAdmissionCapability {
                capability_digest_hex,
                profile,
            } => {
                hash_len_prefixed_str(h, "consumer_admission_capability");
                hash_len_prefixed_str(h, capability_digest_hex);
                hash_len_prefixed_str(h, profile);
            }
            FoundryExecutionAdmission::NoStdLeanKernelReceipt {
                kernel_id,
                theorem_name,
                export_blake3_hex,
            } => {
                hash_len_prefixed_str(h, "nostd_lean_kernel_receipt");
                hash_len_prefixed_str(h, kernel_id);
                hash_len_prefixed_str(h, theorem_name);
                hash_len_prefixed_str(h, export_blake3_hex);
            }
        }
    }
}

// ============================================================================
// 2. Fail-Closed `.npkg` Verification & Hot-Swap Compatibility Gate
// ============================================================================

/// Result of fail-closed `.npkg` provenance + semantic upgrade verification.
///
/// Mirrors `noble-embed::npkg::NpkgUpgradeCheckReport` using pure `noble-verify-core`
/// primitives. Strictly ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgUpgradeCheckReport {
    pub diff: NpkgSemanticDiff,
    pub decision: NpkgUpgradeDecision,
    pub old_provenance_blake3: String,
    pub new_provenance_blake3: String,
}

fn map_npkg_core_err(err: NpkgCoreError, label: &str) -> NpkgRecipeError {
    let code = match err.kind {
        NpkgCoreErrorKind::SliceHashMismatch
        | NpkgCoreErrorKind::SectionHashMismatch
        | NpkgCoreErrorKind::HeaderHashMismatch
        | NpkgCoreErrorKind::ArtifactHashMismatch
        | NpkgCoreErrorKind::ExecTextHashMismatch => E_NPKG_RECIPE_SLICE_MISMATCH,
        NpkgCoreErrorKind::TooShort
        | NpkgCoreErrorKind::TooLarge
        | NpkgCoreErrorKind::BadMagic
        | NpkgCoreErrorKind::BadVersion
        | NpkgCoreErrorKind::UnknownFlags
        | NpkgCoreErrorKind::NonZeroReserved
        | NpkgCoreErrorKind::FlagMismatch
        | NpkgCoreErrorKind::LengthMismatch
        | NpkgCoreErrorKind::BadSymtab
        | NpkgCoreErrorKind::SectionOob
        | NpkgCoreErrorKind::Unaligned
        | NpkgCoreErrorKind::Overlap
        | NpkgCoreErrorKind::PaddingTamper
        | NpkgCoreErrorKind::BadSymbol
        | NpkgCoreErrorKind::SymbolForged
        | NpkgCoreErrorKind::DuplicateSymbol
        | NpkgCoreErrorKind::UnknownIsa
        | NpkgCoreErrorKind::InvalidFat
        | NpkgCoreErrorKind::DuplicateIsaProfile
        | NpkgCoreErrorKind::SpecIdMismatch
        | NpkgCoreErrorKind::LmsSignatureInvalid => err.code,
    };
    NpkgRecipeError::new(code, format!("{label} [{}]: {}", err.code, err.message))
}

fn verify_npkg_container_provenance_and_witness<'a>(
    raw_npkg: &'a [u8],
    label: &str,
) -> Result<(NpkgContainerView<'a>, NpkgRecipeProvenanceV1, Option<NpkgCompactWitnessV1>), NpkgRecipeError>
{
    let structural =
        verify_npkg_structural_bytes(raw_npkg).map_err(|err| map_npkg_core_err(err, label))?;
    let view = verify_npkg_container_bytes(
        raw_npkg,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: *structural.spec_id(),
            expected_exec_text_blake3: *structural.exec_text_blake3(),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        },
    )
    .map_err(|err| map_npkg_core_err(err, label))?;

    let prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(view.metadata_slice())?
        .ok_or_else(|| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_MISSING_FIELD,
                format!("{label} lacks required embedded `recipe_provenance` in .npkg metadata"),
            )
        })?;
    prov.verify_against_npkg_view(&view, raw_npkg)?;

    let header_contract_hex = encode_hex(view.contract_id());
    if header_contract_hex != prov.package_recipe.expected_contract_id {
        return Err(NpkgRecipeError::new(
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
            format!(
                "{label} container header contract_id `{header_contract_hex}` disagrees with provenance `{}`",
                prov.package_recipe.expected_contract_id
            ),
        ));
    }
    let header_abi_hex = encode_hex(view.abi_id());
    if header_abi_hex != prov.package_recipe.expected_abi_id {
        return Err(NpkgRecipeError::new(
            E_NPKG_RECIPE_SLICE_MISMATCH,
            format!(
                "{label} container header abi_id `{header_abi_hex}` disagrees with provenance `{}`",
                prov.package_recipe.expected_abi_id
            ),
        ));
    }

    let mut slice_hex_digests: Vec<String> = Vec::new();
    match view.format() {
        NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => {
            for slice in view.fat_slices() {
                slice_hex_digests.push(encode_hex(slice.artifact_blake3()));
            }
        }
        NpkgContainerFormat::SingleIsaV1 => {
            slice_hex_digests.push(encode_hex(view.exec_text_blake3()));
        }
    }

    let witness_slice = view.witness_slice();
    let compact_witness = if witness_slice.is_empty() {
        None
    } else {
        let cw = NpkgCompactWitnessV1::from_json_bytes(witness_slice)?;
        match &cw.witness_kind {
            NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
                full_proof_blake3: _,
                manifest_castore_root: _,
                chunk_count: _,
                total_logical_bytes: _,
                shared_base_chunks: _,
            } => {}
            NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
                base_slice_blake3: _,
                optimized_slice_blake3: _,
                base_receipt_blake3: _,
                rule_hashes: _,
                rule_offsets: _,
                ct_checked_final_program: _,
                step_bound_non_increasing: _,
                byte_len_before: _,
                byte_len_after: _,
            } => {
                let matched = slice_hex_digests
                    .iter()
                    .any(|d| cw.verify_against_slice_digest(d).is_ok());
                if !matched {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_RECIPE_SLICE_MISMATCH,
                        format!(
                            "{label} compact rewrite trace optimized_slice_blake3 matches no verified .npkg slice"
                        ),
                    ));
                }
            }
        }
        Some(cw)
    };

    Ok((view, prov, compact_witness))
}

/// Fail-closed hot-swap compatibility gate matching `noble-embed::npkg::require_hotswap_compatible_npkg_upgrade`.
///
/// 1. Structurally & cryptographically verifies BOTH `old_npkg` and `new_npkg` via
///    `noble-verify-core::npkg_core`.
/// 2. Extracts and verifies embedded [`NpkgRecipeProvenanceV1`] and optional
///    [`NpkgCompactWitnessV1`] against each container view and raw bytes.
/// 3. Computes [`diff_npkg_provenance`] and [`evaluate_npkg_upgrade_gate`] against
///    `required_caller_contract_id`.
/// 4. Admits ONLY [`NpkgUpgradeDecision::ReuseCachedNoReprove`] or
///    [`NpkgUpgradeDecision::HotSwapCallersUnaffected`]; fails closed with
///    [`E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE`] on ABI breaks, contract breaks, split-brain
///    slice contracts, or missing provenance.
pub fn require_hotswap_compatible_npkg_upgrade(
    old_npkg: &[u8],
    new_npkg: &[u8],
    required_caller_contract_id: &str,
) -> Result<NpkgUpgradeCheckReport, NpkgRecipeError> {
    let (_old_view, old_prov, _old_cw) =
        verify_npkg_container_provenance_and_witness(old_npkg, "old_npkg")?;
    let (_new_view, new_prov, _new_cw) =
        verify_npkg_container_provenance_and_witness(new_npkg, "new_npkg")?;
    let diff = diff_npkg_provenance(&old_prov, &new_prov)?;
    let decision = evaluate_npkg_upgrade_gate(required_caller_contract_id, &old_prov, &new_prov)?;
    match &decision {
        NpkgUpgradeDecision::ReuseCachedNoReprove {
            canonical_ssa_blake3: _,
        }
        | NpkgUpgradeDecision::HotSwapCallersUnaffected {
            contract_id: _,
            abi_id: _,
        } => Ok(NpkgUpgradeCheckReport {
            diff,
            decision,
            old_provenance_blake3: old_prov.provenance_blake3,
            new_provenance_blake3: new_prov.provenance_blake3,
        }),
        NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id,
            old_abi_id,
            new_abi_id,
        } => Err(NpkgRecipeError::new(
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
            format!(
                "hot-swap rejected: target ABI or ISA slice coverage changed (`{old_abi_id}` -> `{new_abi_id}`, removed_isa_profiles={:?}) under contract `{contract_id}`",
                diff.removed_isa_profiles
            ),
        )),
    }
}

// ============================================================================
// 3. Mantle `castore` Hexagonal Staging Port & Deterministic Adapter
// ============================================================================

/// Summary of an `.npkg` realization staged into Mantle `castore` (mirrors
/// `MantleNpkgRealizationSummary`). Strictly a reproducible artifact cache record —
/// NEVER grants execution admission!
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StagedNpkgRealization {
    pub recipe_blake3: String,
    pub npkg_blake3: String,
    pub provenance_blake3: String,
    pub npkg_castore_root: String,
    pub slice_isa_profiles: Vec<String>,
    pub slice_castore_roots: BTreeMap<String, String>,
    pub has_compact_witness: bool,
    pub total_npkg_bytes: u64,
    pub reused_existing: bool,
}

/// Hexagonal storage port for staging verified `.npkg` realizations into Mantle `castore`
/// (`MantleFsStore::put_npkg_recipe_realization` compatible contract).
pub trait MantleCastoreStagePort {
    fn stage_npkg_realization(
        &mut self,
        recipe: &NobleRecipeV1,
        npkg_bytes: &[u8],
    ) -> Result<StagedNpkgRealization, FoundryError>;
}

#[derive(Clone, Debug)]
enum StagingBacking {
    InMemory {
        castore_blobs: BTreeMap<String, Vec<u8>>,
        slice_manifests: BTreeMap<String, Vec<u8>>,
    },
    OnDisk {
        state_dir: PathBuf,
    },
}

/// Deterministic Mantle-compatible `castore` staging adapter supporting both in-memory
/// pure execution and real on-disk `mantle/castore/<64-hex>/{content,node.json}` +
/// `mantle/npkg-slices/<recipe_blake3>.json` persistence with BLAKE3 self-verification.
#[derive(Clone, Debug)]
pub struct MantleCastoreStagingAdapter {
    backing: StagingBacking,
}

impl MantleCastoreStagingAdapter {
    #[must_use]
    pub fn in_memory() -> Self {
        Self {
            backing: StagingBacking::InMemory {
                castore_blobs: BTreeMap::new(),
                slice_manifests: BTreeMap::new(),
            },
        }
    }

    pub fn on_disk(state_dir: PathBuf) -> Result<Self, FoundryError> {
        let castore_dir = state_dir.join("mantle").join("castore");
        let slices_dir = state_dir.join("mantle").join("npkg-slices");
        fs::create_dir_all(&castore_dir).map_err(|err| {
            FoundryError::new(
                E_FOUNDRY_CASTORE_STAGE_FAILED,
                format!("create castore dir `{}`: {err}", castore_dir.display()),
            )
        })?;
        fs::create_dir_all(&slices_dir).map_err(|err| {
            FoundryError::new(
                E_FOUNDRY_CASTORE_STAGE_FAILED,
                format!("create npkg-slices dir `{}`: {err}", slices_dir.display()),
            )
        })?;
        Ok(Self {
            backing: StagingBacking::OnDisk { state_dir },
        })
    }

    /// Fetch a staged blob by its `mantle/castore/<64-hex>` root and verify BLAKE3 on read.
    pub fn get_castore_blob(&self, castore_root: &str) -> Result<Option<Vec<u8>>, FoundryError> {
        let Some(hex_digest) = castore_root.strip_prefix(MANTLE_CASTORE_ROOT_PREFIX) else {
            return Err(FoundryError::new(
                E_FOUNDRY_CASTORE_STAGE_FAILED,
                format!("invalid castore root `{castore_root}`"),
            ));
        };
        validate_blake3_hex64(hex_digest, "castore_root").map_err(|err| {
            FoundryError::new(E_FOUNDRY_CASTORE_STAGE_FAILED, err.to_string())
        })?;

        match &self.backing {
            StagingBacking::InMemory {
                castore_blobs,
                slice_manifests: _,
            } => match castore_blobs.get(castore_root) {
                None => Ok(None),
                Some(bytes) => {
                    let actual = blake3::hash(bytes).to_hex().to_string();
                    if actual != hex_digest {
                        return Err(FoundryError::new(
                            E_FOUNDRY_CASTORE_STAGE_FAILED,
                            format!(
                                "in-memory castore corruption for `{castore_root}`: actual `{actual}`"
                            ),
                        ));
                    }
                    Ok(Some(bytes.clone()))
                }
            },
            StagingBacking::OnDisk { state_dir } => {
                let content_path = state_dir
                    .join("mantle")
                    .join("castore")
                    .join(hex_digest)
                    .join("content");
                match fs::read(&content_path) {
                    Ok(bytes) => {
                        let actual = blake3::hash(&bytes).to_hex().to_string();
                        if actual != hex_digest {
                            return Err(FoundryError::new(
                                E_FOUNDRY_CASTORE_STAGE_FAILED,
                                format!(
                                    "on-disk castore corruption at `{}`: actual `{actual}`",
                                    content_path.display()
                                ),
                            ));
                        }
                        Ok(Some(bytes))
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
                    Err(err) => Err(FoundryError::new(
                        E_FOUNDRY_CASTORE_STAGE_FAILED,
                        format!("read `{}`: {err}", content_path.display()),
                    )),
                }
            }
        }
    }

    fn put_castore_blob(
        &mut self,
        bytes: &[u8],
        kind_label: &str,
        executable: bool,
    ) -> Result<(String, bool), FoundryError> {
        let hex_digest = blake3::hash(bytes).to_hex().to_string();
        let root = format!("{MANTLE_CASTORE_ROOT_PREFIX}{hex_digest}");
        match &mut self.backing {
            StagingBacking::InMemory {
                castore_blobs,
                slice_manifests: _,
            } => {
                if let Some(existing) = castore_blobs.get(&root) {
                    if existing.as_slice() != bytes {
                        return Err(FoundryError::new(
                            E_FOUNDRY_CASTORE_STAGE_FAILED,
                            format!("castore root conflict for `{root}`"),
                        ));
                    }
                    return Ok((root, true));
                }
                castore_blobs.insert(root.clone(), bytes.to_vec());
                Ok((root, false))
            }
            StagingBacking::OnDisk { state_dir } => {
                let env_dir = state_dir.join("mantle").join("castore").join(&hex_digest);
                let content_path = env_dir.join("content");
                let node_path = env_dir.join("node.json");
                if content_path.exists() {
                    let existing = fs::read(&content_path).map_err(|err| {
                        FoundryError::new(
                            E_FOUNDRY_CASTORE_STAGE_FAILED,
                            format!("read existing `{}`: {err}", content_path.display()),
                        )
                    })?;
                    if existing.as_slice() != bytes {
                        return Err(FoundryError::new(
                            E_FOUNDRY_CASTORE_STAGE_FAILED,
                            format!("on-disk castore conflict at `{}`", content_path.display()),
                        ));
                    }
                    return Ok((root, true));
                }
                fs::create_dir_all(&env_dir).map_err(|err| {
                    FoundryError::new(
                        E_FOUNDRY_CASTORE_STAGE_FAILED,
                        format!("create envelope dir `{}`: {err}", env_dir.display()),
                    )
                })?;
                fs::write(&content_path, bytes).map_err(|err| {
                    FoundryError::new(
                        E_FOUNDRY_CASTORE_STAGE_FAILED,
                        format!("write `{}`: {err}", content_path.display()),
                    )
                })?;
                let node_json = format!(
                    "{{\"schema\":\"noble-foundry-castore-node/v1\",\"payload_blake3\":\"{hex_digest}\",\"size\":{},\"executable\":{executable},\"kind\":\"{kind_label}\"}}",
                    bytes.len()
                );
                fs::write(&node_path, node_json.as_bytes()).map_err(|err| {
                    FoundryError::new(
                        E_FOUNDRY_CASTORE_STAGE_FAILED,
                        format!("write `{}`: {err}", node_path.display()),
                    )
                })?;
                Ok((root, false))
            }
        }
    }

    fn put_slice_manifest(
        &mut self,
        recipe_blake3: &str,
        manifest_bytes: &[u8],
    ) -> Result<(), FoundryError> {
        match &mut self.backing {
            StagingBacking::InMemory {
                castore_blobs: _,
                slice_manifests,
            } => {
                if let Some(existing) = slice_manifests.get(recipe_blake3) {
                    if existing.as_slice() != manifest_bytes {
                        return Err(FoundryError::new(
                            E_FOUNDRY_CASTORE_STAGE_FAILED,
                            format!("npkg slice manifest conflict for `{recipe_blake3}`"),
                        ));
                    }
                    return Ok(());
                }
                slice_manifests.insert(recipe_blake3.to_string(), manifest_bytes.to_vec());
                Ok(())
            }
            StagingBacking::OnDisk { state_dir } => {
                let path = state_dir
                    .join("mantle")
                    .join("npkg-slices")
                    .join(format!("{recipe_blake3}.json"));
                if path.exists() {
                    let existing = fs::read(&path).map_err(|err| {
                        FoundryError::new(
                            E_FOUNDRY_CASTORE_STAGE_FAILED,
                            format!("read `{}`: {err}", path.display()),
                        )
                    })?;
                    if existing.as_slice() != manifest_bytes {
                        return Err(FoundryError::new(
                            E_FOUNDRY_CASTORE_STAGE_FAILED,
                            format!("on-disk slice manifest conflict at `{}`", path.display()),
                        ));
                    }
                    return Ok(());
                }
                fs::write(&path, manifest_bytes).map_err(|err| {
                    FoundryError::new(
                        E_FOUNDRY_CASTORE_STAGE_FAILED,
                        format!("write `{}`: {err}", path.display()),
                    )
                })?;
                Ok(())
            }
        }
    }
}

impl MantleCastoreStagePort for MantleCastoreStagingAdapter {
    fn stage_npkg_realization(
        &mut self,
        recipe: &NobleRecipeV1,
        npkg_bytes: &[u8],
    ) -> Result<StagedNpkgRealization, FoundryError> {
        recipe.validate().map_err(|err| {
            FoundryError::new(
                E_FOUNDRY_CASTORE_STAGE_FAILED,
                format!("recipe validation failed before staging: {err}"),
            )
        })?;
        let (view, prov, compact_witness) =
            verify_npkg_container_provenance_and_witness(npkg_bytes, "stage_npkg")
                .map_err(|err| FoundryError::new(E_FOUNDRY_CASTORE_STAGE_FAILED, err.to_string()))?;

        if prov.package_recipe.recipe_blake3 != recipe.recipe_blake3 {
            return Err(FoundryError::new(
                E_FOUNDRY_CASTORE_STAGE_FAILED,
                format!(
                    "staging recipe_blake3 `{}` disagrees with container embedded provenance `{}`",
                    recipe.recipe_blake3, prov.package_recipe.recipe_blake3
                ),
            ));
        }

        let npkg_blake3 = blake3::hash(npkg_bytes).to_hex().to_string();
        let (npkg_castore_root, reused_existing) =
            self.put_castore_blob(npkg_bytes, "npkg_container", false)?;

        let mut slice_isa_profiles: Vec<String> = Vec::new();
        let mut slice_castore_roots: BTreeMap<String, String> = BTreeMap::new();
        match view.format() {
            NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => {
                for slice in view.fat_slices() {
                    let isa = slice.isa_profile().as_str().to_string();
                    let abs_off = view
                        .payload_off()
                        .checked_add(slice.payload_offset())
                        .ok_or_else(|| {
                            FoundryError::new(
                                E_FOUNDRY_CASTORE_STAGE_FAILED,
                                format!("NFAT slice `{isa}` offset overflow"),
                            )
                        })?;
                    let start = usize::try_from(abs_off).map_err(|_| {
                        FoundryError::new(E_FOUNDRY_CASTORE_STAGE_FAILED, "slice offset usize overflow")
                    })?;
                    let len = usize::try_from(slice.payload_size_bytes()).map_err(|_| {
                        FoundryError::new(E_FOUNDRY_CASTORE_STAGE_FAILED, "slice len usize overflow")
                    })?;
                    let end = start.checked_add(len).ok_or_else(|| {
                        FoundryError::new(E_FOUNDRY_CASTORE_STAGE_FAILED, "slice end overflow")
                    })?;
                    let raw_slice = npkg_bytes.get(start..end).ok_or_else(|| {
                        FoundryError::new(E_FOUNDRY_CASTORE_STAGE_FAILED, "slice range out of bounds")
                    })?;
                    let (slice_root, _) = self.put_castore_blob(raw_slice, "artifact_bytes", true)?;
                    slice_isa_profiles.push(isa.clone());
                    slice_castore_roots.insert(isa, slice_root);
                }
            }
            NpkgContainerFormat::SingleIsaV1 => {
                let isa = prov
                    .slice_recipes
                    .first()
                    .map(|e| e.isa_profile.clone())
                    .ok_or_else(|| {
                        FoundryError::new(
                            E_FOUNDRY_CASTORE_STAGE_FAILED,
                            "single-ISA container missing slice_recipes entry",
                        )
                    })?;
                let (slice_root, _) =
                    self.put_castore_blob(view.exec_text_slice(), "artifact_bytes", true)?;
                slice_isa_profiles.push(isa.clone());
                slice_castore_roots.insert(isa, slice_root);
            }
        }

        if compact_witness.is_some() {
            let _ = self.put_castore_blob(view.witness_slice(), "proof_manifest", false)?;
        }

        let total_npkg_bytes = u64::try_from(npkg_bytes.len()).map_err(|_| {
            FoundryError::new(E_FOUNDRY_CASTORE_STAGE_FAILED, "npkg_bytes len overflow")
        })?;
        let summary = StagedNpkgRealization {
            recipe_blake3: recipe.recipe_blake3.clone(),
            npkg_blake3,
            provenance_blake3: prov.provenance_blake3,
            npkg_castore_root,
            slice_isa_profiles,
            slice_castore_roots,
            has_compact_witness: compact_witness.is_some(),
            total_npkg_bytes,
            reused_existing,
        };
        let manifest_bytes = serde_json::to_vec(&summary).map_err(|err| {
            FoundryError::new(
                E_FOUNDRY_CASTORE_STAGE_FAILED,
                format!("serialize staged manifest: {err}"),
            )
        })?;
        self.put_slice_manifest(&recipe.recipe_blake3, &manifest_bytes)?;
        Ok(summary)
    }
}

// ============================================================================
// 4. Foundry Policy, Incumbent, Candidate, Verdict & Hash-Chained Ledger
// ============================================================================

/// Closed constant-time gate policy (disabling CT verification is statically unrepresentable).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CtGatePolicy {
    RequireConstantTime,
}

/// Deterministic admission/promotion policy governing the Autonomous RSI Kernel Foundry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundryPolicy {
    pub max_exec_budget_bytes: u64,
    pub ct_policy: CtGatePolicy,
    pub domain_sample_points: Vec<BTreeMap<String, u64>>,
}

impl FoundryPolicy {
    pub fn new(
        max_exec_budget_bytes: u64,
        domain_sample_points: Vec<BTreeMap<String, u64>>,
    ) -> Result<Self, FoundryError> {
        if max_exec_budget_bytes == 0 {
            return Err(FoundryError::new(
                E_FOUNDRY_INVALID_INPUT,
                "max_exec_budget_bytes must be > 0",
            ));
        }
        if domain_sample_points.is_empty() {
            return Err(FoundryError::new(
                E_FOUNDRY_INVALID_INPUT,
                "domain_sample_points must contain at least one evaluation point",
            ));
        }
        Ok(Self {
            max_exec_budget_bytes,
            ct_policy: CtGatePolicy::RequireConstantTime,
            domain_sample_points,
        })
    }
}

fn validate_bounds_list(bounds: &[ProvenBound], role: &str) -> Result<(), FoundryError> {
    if bounds.is_empty() {
        return Err(FoundryError::new(
            E_FOUNDRY_EMPTY_BOUNDS,
            format!("{role} requires at least one ProvenBound measure"),
        ));
    }
    if bounds.len() > MAX_FOUNDRY_BOUNDS {
        return Err(FoundryError::new(
            E_FOUNDRY_BOUND_INCOMPATIBLE,
            format!(
                "{role} bound count {} exceeds maximum {MAX_FOUNDRY_BOUNDS}",
                bounds.len()
            ),
        ));
    }
    let mut seen_units: BTreeSet<ResourceUnit> = BTreeSet::new();
    for bound in bounds {
        if !seen_units.insert(bound.unit()) {
            return Err(FoundryError::new(
                E_FOUNDRY_DUPLICATE_BOUND_UNIT,
                format!(
                    "{role} contains duplicate ProvenBound unit `{}`",
                    bound.unit().as_str()
                ),
            ));
        }
    }
    Ok(())
}

/// Active verified incumbent tracked by the RSI Kernel Foundry.
///
/// Private fields, validated constructor, ZERO `Deserialize`, ZERO `Default`.
/// Pins the frozen `spec_id` and `contract_id` that NO candidate implementation may mutate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundryIncumbent {
    id: String,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    canonical_ssa_blake3: String,
    npkg_bytes: Vec<u8>,
    npkg_blake3: String,
    provenance: NpkgRecipeProvenanceV1,
    exec_byte_len: u64,
    bounds: Vec<ProvenBound>,
    ct_checked: bool,
    staged_castore_root: Option<String>,
    trust_accounting: FoundryTrustAccounting,
}

impl FoundryIncumbent {
    /// Validate and construct a baseline incumbent from a verified `.npkg` container, frozen
    /// `spec_id`, `ProvenBound` vector, and policy.
    pub fn new(
        id: impl Into<String>,
        frozen_spec_id: [u8; 32],
        npkg_bytes: Vec<u8>,
        exec_byte_len: u64,
        bounds: Vec<ProvenBound>,
        ct_checked: bool,
        consumer_witness: &FoundryConsumerWitness,
        policy: &FoundryPolicy,
    ) -> Result<Self, FoundryError> {
        let id = id.into();
        if id.is_empty() {
            return Err(FoundryError::new(
                E_FOUNDRY_INVALID_INPUT,
                "incumbent id must be non-empty",
            ));
        }
        match policy.ct_policy {
            CtGatePolicy::RequireConstantTime => {
                if !ct_checked {
                    return Err(FoundryError::new(
                        E_FOUNDRY_CT_GATE_FAILED,
                        "incumbent failed constant-time gate (ct_checked == false)",
                    ));
                }
            }
        }
        validate_bounds_list(&bounds, "incumbent")?;

        let (view, prov, _cw) =
            verify_npkg_container_provenance_and_witness(&npkg_bytes, "incumbent_npkg")
                .map_err(|err| FoundryError::new(err.code, err.message))?;

        let actual_exec_len = u64::try_from(view.exec_text_slice().len()).unwrap_or(u64::MAX);
        if exec_byte_len != actual_exec_len || actual_exec_len != view.exec_text_len() {
            return Err(FoundryError::new(
                E_FOUNDRY_EXEC_LEN_MISMATCH,
                format!(
                    "incumbent declared exec_byte_len {exec_byte_len} disagrees with verified .npkg exec_text length {actual_exec_len}"
                ),
            ));
        }
        if exec_byte_len == 0 || exec_byte_len > policy.max_exec_budget_bytes {
            return Err(FoundryError::new(
                E_FOUNDRY_BUDGET_EXCEEDED,
                format!(
                    "incumbent exec_byte_len {exec_byte_len} outside 1..={}",
                    policy.max_exec_budget_bytes
                ),
            ));
        }

        if *view.spec_id() != frozen_spec_id {
            return Err(FoundryError::new(
                E_FOUNDRY_SPEC_ID_MUTATED,
                format!(
                    "incumbent .npkg spec_id `{}` disagrees with frozen spec_id `{}`",
                    encode_hex(view.spec_id()),
                    encode_hex(&frozen_spec_id)
                ),
            ));
        }
        let contract_id = *view.contract_id();
        let abi_id = *view.abi_id();
        let npkg_blake3 = blake3::hash(&npkg_bytes).to_hex().to_string();
        let canonical_ssa_blake3 = prov.package_recipe.expected_canonical_ssa_blake3.clone();
        let trust_accounting = FoundryTrustAccounting::from_consumer_witness(consumer_witness);

        Ok(Self {
            id,
            spec_id: frozen_spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3,
            npkg_bytes,
            npkg_blake3,
            provenance: prov,
            exec_byte_len,
            bounds,
            ct_checked,
            staged_castore_root: None,
            trust_accounting,
        })
    }

    #[must_use]
    pub fn id(&self) -> &str {
        &self.id
    }

    #[must_use]
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    #[must_use]
    pub fn spec_id_hex(&self) -> String {
        encode_hex(&self.spec_id)
    }

    #[must_use]
    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    #[must_use]
    pub fn contract_id_hex(&self) -> String {
        encode_hex(&self.contract_id)
    }

    #[must_use]
    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    #[must_use]
    pub fn abi_id_hex(&self) -> String {
        encode_hex(&self.abi_id)
    }

    #[must_use]
    pub fn canonical_ssa_blake3(&self) -> &str {
        &self.canonical_ssa_blake3
    }

    #[must_use]
    pub fn npkg_bytes(&self) -> &[u8] {
        &self.npkg_bytes
    }

    #[must_use]
    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }

    #[must_use]
    pub fn provenance(&self) -> &NpkgRecipeProvenanceV1 {
        &self.provenance
    }

    #[must_use]
    pub const fn exec_byte_len(&self) -> u64 {
        self.exec_byte_len
    }

    #[must_use]
    pub fn bounds(&self) -> &[ProvenBound] {
        &self.bounds
    }

    #[must_use]
    pub const fn ct_checked(&self) -> bool {
        self.ct_checked
    }

    #[must_use]
    pub fn staged_castore_root(&self) -> Option<&str> {
        self.staged_castore_root.as_deref()
    }

    pub fn record_staged_castore_root(&mut self, root: String) {
        self.staged_castore_root = Some(root);
    }

    #[must_use]
    pub fn trust_accounting(&self) -> &FoundryTrustAccounting {
        &self.trust_accounting
    }
}

/// Candidate kernel artifact proposed by an untrusted RSI search agent.
///
/// Strictly ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundryCandidate {
    pub candidate_id: String,
    pub declared_spec_id: [u8; 32],
    pub expected_npkg_blake3: String,
    pub npkg_bytes: Vec<u8>,
    pub exec_byte_len: u64,
    pub bounds: Vec<ProvenBound>,
    pub ct_checked: bool,
    pub consumer_witness: FoundryConsumerWitness,
}

/// Per-measure resource-bound comparison summary recorded on promotion or retention verdicts.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundComparisonSummary {
    pub unit: String,
    pub order_label: &'static str,
    pub incumbent_bound_digest_hex: String,
    pub candidate_bound_digest_hex: String,
}

fn bound_order_label(order: &BoundOrder) -> &'static str {
    match order {
        BoundOrder::EqualOnDomain => "equal_on_domain",
        BoundOrder::LhsStrictlyTighter => "candidate_strictly_tighter",
        BoundOrder::RhsStrictlyTighter => "incumbent_strictly_tighter_regressed",
        BoundOrder::IncomparableCrossing {
            lhs_smaller_at: _,
            rhs_smaller_at: _,
            lhs_at_first: _,
            rhs_at_first: _,
            lhs_at_second: _,
            rhs_at_second: _,
        } => "incomparable_crossing",
    }
}

fn upgrade_decision_label(decision: &NpkgUpgradeDecision) -> &'static str {
    match decision {
        NpkgUpgradeDecision::ReuseCachedNoReprove {
            canonical_ssa_blake3: _,
        } => "reuse_cached_no_reprove",
        NpkgUpgradeDecision::HotSwapCallersUnaffected {
            contract_id: _,
            abi_id: _,
        } => "hotswap_callers_unaffected",
        NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id: _,
            old_abi_id: _,
            new_abi_id: _,
        } => "reverify_target_abi_only",
    }
}

/// Closed verdict emitted by [`evaluate_candidate_promotion`].
///
/// Strictly ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum FoundryVerdict {
    /// 4-layer semantic early cutoff hit: alpha-identical SSA & bytes, 0 re-proving required!
    ReuseCachedNoReprove {
        candidate_id: String,
        canonical_ssa_blake3: String,
        incumbent_id: String,
        incumbent_npkg_blake3: String,
        upgrade_decision_label: &'static str,
        trust_accounting: FoundryTrustAccounting,
    },
    /// Candidate passed frozen `spec_id`, hot-swap compatibility, CT, budget, strictly-tighter
    /// `ProvenBound` dominance across ALL measures, and Mantle `castore` staging.
    Promoted {
        candidate_id: String,
        previous_incumbent_id: String,
        new_incumbent_npkg_blake3: String,
        provenance_blake3: String,
        upgrade_decision_label: &'static str,
        bound_comparisons: Vec<BoundComparisonSummary>,
        staged_realization: StagedNpkgRealization,
        trust_accounting: FoundryTrustAccounting,
    },
    /// Candidate was well-formed & compatible, but did NOT strictly dominate incumbent on all
    /// evaluated `ProvenBound` measures (regressed, equal, or incomparable crossing).
    RetainedIncumbent {
        candidate_id: String,
        incumbent_id: String,
        reason: String,
        bound_comparisons: Vec<BoundComparisonSummary>,
        trust_accounting: FoundryTrustAccounting,
    },
    /// Candidate violated a hard fail-closed security or integrity invariant; incumbent untouched.
    Rejected {
        candidate_id: String,
        incumbent_id: String,
        denial_code: &'static str,
        reason: String,
        trust_accounting: FoundryTrustAccounting,
    },
}

impl FoundryVerdict {
    #[must_use]
    pub const fn verdict_tag(&self) -> &'static str {
        match self {
            Self::ReuseCachedNoReprove {
                candidate_id: _,
                canonical_ssa_blake3: _,
                incumbent_id: _,
                incumbent_npkg_blake3: _,
                upgrade_decision_label: _,
                trust_accounting: _,
            } => "reuse_cached_no_reprove",
            Self::Promoted {
                candidate_id: _,
                previous_incumbent_id: _,
                new_incumbent_npkg_blake3: _,
                provenance_blake3: _,
                upgrade_decision_label: _,
                bound_comparisons: _,
                staged_realization: _,
                trust_accounting: _,
            } => "promoted",
            Self::RetainedIncumbent {
                candidate_id: _,
                incumbent_id: _,
                reason: _,
                bound_comparisons: _,
                trust_accounting: _,
            } => "retained_incumbent",
            Self::Rejected {
                candidate_id: _,
                incumbent_id: _,
                denial_code: _,
                reason: _,
                trust_accounting: _,
            } => "rejected",
        }
    }

    #[must_use]
    pub fn candidate_id(&self) -> &str {
        match self {
            Self::ReuseCachedNoReprove {
                candidate_id,
                canonical_ssa_blake3: _,
                incumbent_id: _,
                incumbent_npkg_blake3: _,
                upgrade_decision_label: _,
                trust_accounting: _,
            }
            | Self::Promoted {
                candidate_id,
                previous_incumbent_id: _,
                new_incumbent_npkg_blake3: _,
                provenance_blake3: _,
                upgrade_decision_label: _,
                bound_comparisons: _,
                staged_realization: _,
                trust_accounting: _,
            }
            | Self::RetainedIncumbent {
                candidate_id,
                incumbent_id: _,
                reason: _,
                bound_comparisons: _,
                trust_accounting: _,
            }
            | Self::Rejected {
                candidate_id,
                incumbent_id: _,
                denial_code: _,
                reason: _,
                trust_accounting: _,
            } => candidate_id,
        }
    }

    #[must_use]
    pub fn trust_accounting(&self) -> &FoundryTrustAccounting {
        match self {
            Self::ReuseCachedNoReprove {
                candidate_id: _,
                canonical_ssa_blake3: _,
                incumbent_id: _,
                incumbent_npkg_blake3: _,
                upgrade_decision_label: _,
                trust_accounting,
            }
            | Self::Promoted {
                candidate_id: _,
                previous_incumbent_id: _,
                new_incumbent_npkg_blake3: _,
                provenance_blake3: _,
                upgrade_decision_label: _,
                bound_comparisons: _,
                staged_realization: _,
                trust_accounting,
            }
            | Self::RetainedIncumbent {
                candidate_id: _,
                incumbent_id: _,
                reason: _,
                bound_comparisons: _,
                trust_accounting,
            }
            | Self::Rejected {
                candidate_id: _,
                incumbent_id: _,
                denial_code: _,
                reason: _,
                trust_accounting,
            } => trust_accounting,
        }
    }

    #[must_use]
    pub fn denial_code(&self) -> Option<&'static str> {
        match self {
            Self::Rejected {
                candidate_id: _,
                incumbent_id: _,
                denial_code,
                reason: _,
                trust_accounting: _,
            } => Some(denial_code),
            Self::ReuseCachedNoReprove {
                candidate_id: _,
                canonical_ssa_blake3: _,
                incumbent_id: _,
                incumbent_npkg_blake3: _,
                upgrade_decision_label: _,
                trust_accounting: _,
            }
            | Self::Promoted {
                candidate_id: _,
                previous_incumbent_id: _,
                new_incumbent_npkg_blake3: _,
                provenance_blake3: _,
                upgrade_decision_label: _,
                bound_comparisons: _,
                staged_realization: _,
                trust_accounting: _,
            }
            | Self::RetainedIncumbent {
                candidate_id: _,
                incumbent_id: _,
                reason: _,
                bound_comparisons: _,
                trust_accounting: _,
            } => None,
        }
    }
}

/// One BLAKE3 hash-chained audit entry inside [`FoundryLedger`].
///
/// Strictly ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FoundryLedgerEntry {
    pub schema: &'static str,
    pub seq: u64,
    pub prev_entry_blake3: String,
    pub spec_id_hex: String,
    pub candidate_id: String,
    pub active_incumbent_id_after: String,
    pub active_incumbent_npkg_blake3_after: String,
    pub verdict_tag: &'static str,
    pub denial_code: Option<&'static str>,
    pub detail: String,
    pub trust_accounting: FoundryTrustAccounting,
    pub entry_blake3: String,
}

impl FoundryLedgerEntry {
    /// Recompute the domain-separated BLAKE3 digest over EVERY field (ZERO `..` wildcards).
    #[must_use]
    pub fn recompute_entry_blake3(&self) -> String {
        let Self {
            schema,
            seq,
            prev_entry_blake3,
            spec_id_hex,
            candidate_id,
            active_incumbent_id_after,
            active_incumbent_npkg_blake3_after,
            verdict_tag,
            denial_code,
            detail,
            trust_accounting,
            entry_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(FOUNDRY_LEDGER_ENTRY_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        hash_len_prefixed_str(&mut h, schema);
        h.update(&seq.to_le_bytes());
        hash_len_prefixed_str(&mut h, prev_entry_blake3);
        hash_len_prefixed_str(&mut h, spec_id_hex);
        hash_len_prefixed_str(&mut h, candidate_id);
        hash_len_prefixed_str(&mut h, active_incumbent_id_after);
        hash_len_prefixed_str(&mut h, active_incumbent_npkg_blake3_after);
        hash_len_prefixed_str(&mut h, verdict_tag);
        match denial_code {
            None => {
                h.update(&[0u8]);
            }
            Some(code) => {
                h.update(&[1u8]);
                hash_len_prefixed_str(&mut h, code);
            }
        }
        hash_len_prefixed_str(&mut h, detail);
        trust_accounting.hash_into(&mut h);
        h.finalize().to_hex().to_string()
    }
}

/// Bounded, append-only, BLAKE3 hash-chained ledger of every RSI Foundry evaluation decision.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FoundryLedger {
    schema: &'static str,
    entries: Vec<FoundryLedgerEntry>,
}

impl FoundryLedger {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            schema: FOUNDRY_SCHEMA_V1,
            entries: Vec::new(),
        }
    }

    #[must_use]
    pub fn entries(&self) -> &[FoundryLedgerEntry] {
        &self.entries
    }

    #[must_use]
    pub fn head_blake3(&self) -> String {
        match self.entries.last() {
            Some(last) => last.entry_blake3.clone(),
            None => encode_hex(&[0u8; 32]),
        }
    }

    pub fn append_verdict(
        &mut self,
        incumbent: &FoundryIncumbent,
        verdict: &FoundryVerdict,
        detail: String,
    ) -> Result<&FoundryLedgerEntry, FoundryError> {
        if self.entries.len() >= MAX_FOUNDRY_LEDGER_ENTRIES {
            return Err(FoundryError::new(
                E_FOUNDRY_LEDGER_CAPACITY,
                format!("foundry ledger exceeded max entries {MAX_FOUNDRY_LEDGER_ENTRIES}"),
            ));
        }
        let seq = u64::try_from(self.entries.len()).unwrap_or(u64::MAX);
        let prev_entry_blake3 = self.head_blake3();
        let mut entry = FoundryLedgerEntry {
            schema: FOUNDRY_SCHEMA_V1,
            seq,
            prev_entry_blake3,
            spec_id_hex: incumbent.spec_id_hex(),
            candidate_id: verdict.candidate_id().to_string(),
            active_incumbent_id_after: incumbent.id().to_string(),
            active_incumbent_npkg_blake3_after: incumbent.npkg_blake3().to_string(),
            verdict_tag: verdict.verdict_tag(),
            denial_code: verdict.denial_code(),
            detail,
            trust_accounting: verdict.trust_accounting().clone(),
            entry_blake3: String::new(),
        };
        entry.entry_blake3 = entry.recompute_entry_blake3();
        self.entries.push(entry);
        self.entries.last().ok_or_else(|| {
            FoundryError::new(
                E_FOUNDRY_LEDGER_TAMPERED,
                "pushed ledger entry unexpectedly absent",
            )
        })
    }

    /// Re-verify every hash-chain link and every entry's canonical BLAKE3 digest fail-closed.
    pub fn verify_chain(&self) -> Result<(), FoundryError> {
        let mut expected_prev = encode_hex(&[0u8; 32]);
        for (idx, entry) in self.entries.iter().enumerate() {
            let expected_seq = u64::try_from(idx).unwrap_or(u64::MAX);
            if entry.seq != expected_seq {
                return Err(FoundryError::new(
                    E_FOUNDRY_LEDGER_TAMPERED,
                    format!(
                        "ledger entry {idx} has seq {} (expected {expected_seq})",
                        entry.seq
                    ),
                ));
            }
            if entry.prev_entry_blake3 != expected_prev {
                return Err(FoundryError::new(
                    E_FOUNDRY_LEDGER_TAMPERED,
                    format!(
                        "ledger entry {idx} prev_entry_blake3 `{}` disagrees with `{expected_prev}`",
                        entry.prev_entry_blake3
                    ),
                ));
            }
            let recomputed = entry.recompute_entry_blake3();
            if recomputed != entry.entry_blake3 {
                return Err(FoundryError::new(
                    E_FOUNDRY_LEDGER_TAMPERED,
                    format!(
                        "ledger entry {idx} entry_blake3 `{}` disagrees with recomputed `{recomputed}`",
                        entry.entry_blake3
                    ),
                ));
            }
            expected_prev = entry.entry_blake3.clone();
        }
        Ok(())
    }
}

// ============================================================================
// 5. Core Promotion Gate (`evaluate_candidate_promotion`)
// ============================================================================

fn compare_all_bounds(
    incumbent_bounds: &[ProvenBound],
    candidate_bounds: &[ProvenBound],
    domain_sample_points: &[BTreeMap<String, u64>],
) -> Result<(bool, Vec<BoundComparisonSummary>, String), FoundryError> {
    validate_bounds_list(incumbent_bounds, "incumbent")?;
    validate_bounds_list(candidate_bounds, "candidate")?;

    if incumbent_bounds.len() != candidate_bounds.len() {
        return Err(FoundryError::new(
            E_FOUNDRY_BOUND_INCOMPATIBLE,
            format!(
                "candidate supplies {} ProvenBound measures vs incumbent {}",
                candidate_bounds.len(),
                incumbent_bounds.len()
            ),
        ));
    }

    let mut cand_by_unit: BTreeMap<ResourceUnit, &ProvenBound> = BTreeMap::new();
    for b in candidate_bounds {
        cand_by_unit.insert(b.unit(), b);
    }

    let mut summaries = Vec::with_capacity(incumbent_bounds.len());
    let mut all_strictly_tighter = true;
    let mut non_dominant_reasons: Vec<String> = Vec::new();

    for inc_b in incumbent_bounds {
        let Some(cand_b) = cand_by_unit.get(&inc_b.unit()).copied() else {
            return Err(FoundryError::new(
                E_FOUNDRY_BOUND_INCOMPATIBLE,
                format!(
                    "candidate missing required ProvenBound unit `{}`",
                    inc_b.unit().as_str()
                ),
            ));
        };
        let order = compare_bounds(cand_b, inc_b, domain_sample_points)
            .map_err(|err| FoundryError::new(err.code, err.message))?;
        let label = bound_order_label(&order);
        match &order {
            BoundOrder::LhsStrictlyTighter => {}
            BoundOrder::EqualOnDomain => {
                all_strictly_tighter = false;
                non_dominant_reasons.push(format!(
                    "unit `{}` equal on domain (not strictly tighter)",
                    inc_b.unit().as_str()
                ));
            }
            BoundOrder::RhsStrictlyTighter => {
                all_strictly_tighter = false;
                non_dominant_reasons.push(format!(
                    "unit `{}` regressed (incumbent strictly tighter)",
                    inc_b.unit().as_str()
                ));
            }
            BoundOrder::IncomparableCrossing {
                lhs_smaller_at: _,
                rhs_smaller_at: _,
                lhs_at_first,
                rhs_at_first,
                lhs_at_second,
                rhs_at_second,
            } => {
                all_strictly_tighter = false;
                non_dominant_reasons.push(format!(
                    "unit `{}` incomparable crossing ({lhs_at_first}<{rhs_at_first} vs {lhs_at_second}>{rhs_at_second})",
                    inc_b.unit().as_str()
                ));
            }
        }
        summaries.push(BoundComparisonSummary {
            unit: inc_b.unit().as_str().to_string(),
            order_label: label,
            incumbent_bound_digest_hex: encode_hex(&inc_b.digest_blake3()),
            candidate_bound_digest_hex: encode_hex(&cand_b.digest_blake3()),
        });
    }

    Ok((
        all_strictly_tighter,
        summaries,
        non_dominant_reasons.join("; "),
    ))
}

/// Evaluate one RSI candidate against the active [`FoundryIncumbent`] under [`FoundryPolicy`].
///
/// Guarantees:
/// - **Zero incumbent disturbance on any rejection, retention, or cache-reuse outcome.**
/// - **Frozen `spec_id` immutability** (`E_FOUNDRY_SPEC_ID_MUTATED`).
/// - **Cryptographic `.npkg` self-digest & structural verification** (`E_FOUNDRY_ARTIFACT_TAMPERED`).
/// - **Fail-closed hot-swap compatibility** ([`require_hotswap_compatible_npkg_upgrade`]).
/// - **Constant-time gate** (`E_FOUNDRY_CT_GATE_FAILED`) and **code-size budget**
///   (`E_FOUNDRY_BUDGET_EXCEEDED`).
/// - **4-layer Semantic Early Cutoff** (`ReuseCachedNoReprove` -> 0 re-proving needed!).
/// - **Strictly-tighter `ProvenBound` dominance across ALL evaluated measures** before
///   staging into Mantle `castore` via `castore_stage.stage_npkg_realization(...)` and
///   atomically updating `*incumbent`.
pub fn evaluate_candidate_promotion<S: MantleCastoreStagePort>(
    incumbent: &mut FoundryIncumbent,
    candidate: FoundryCandidate,
    policy: &FoundryPolicy,
    castore_stage: &mut S,
    ledger: &mut FoundryLedger,
) -> Result<FoundryVerdict, FoundryError> {
    let FoundryCandidate {
        candidate_id,
        declared_spec_id,
        expected_npkg_blake3,
        npkg_bytes,
        exec_byte_len,
        bounds,
        ct_checked,
        consumer_witness,
    } = candidate;

    let trust_accounting = FoundryTrustAccounting::from_consumer_witness(&consumer_witness);
    let incumbent_id = incumbent.id().to_string();

    let mut record_rejected = |denial_code: &'static str,
                               reason: String|
     -> Result<FoundryVerdict, FoundryError> {
        let verdict = FoundryVerdict::Rejected {
            candidate_id: candidate_id.clone(),
            incumbent_id: incumbent_id.clone(),
            denial_code,
            reason: reason.clone(),
            trust_accounting: trust_accounting.clone(),
        };
        let _ = ledger.append_verdict(incumbent, &verdict, reason)?;
        Ok(verdict)
    };

    if candidate_id.is_empty() {
        return record_rejected(
            E_FOUNDRY_INVALID_INPUT,
            "candidate_id must be non-empty".to_string(),
        );
    }

    // 1. Frozen spec_id immutability check (candidate declaration).
    if declared_spec_id != *incumbent.spec_id() {
        return record_rejected(
            E_FOUNDRY_SPEC_ID_MUTATED,
            format!(
                "candidate `{candidate_id}` mutated frozen spec_id: declared `{}`, frozen `{}`",
                encode_hex(&declared_spec_id),
                incumbent.spec_id_hex()
            ),
        );
    }

    // 2. Cryptographic BLAKE3 self-digest verification on candidate `.npkg` bytes.
    if let Err(err) = validate_blake3_hex64(&expected_npkg_blake3, "expected_npkg_blake3") {
        return record_rejected(E_FOUNDRY_ARTIFACT_TAMPERED, err.to_string());
    }
    let actual_npkg_blake3 = blake3::hash(&npkg_bytes).to_hex().to_string();
    if actual_npkg_blake3 != expected_npkg_blake3 {
        return record_rejected(
            E_FOUNDRY_ARTIFACT_TAMPERED,
            format!(
                "candidate `{candidate_id}` .npkg BLAKE3 mismatch: expected `{expected_npkg_blake3}`, actual `{actual_npkg_blake3}`"
            ),
        );
    }

    // 3. Structural `.npkg` verification + frozen spec_id immutability check on binary header.
    let cand_structural = match verify_npkg_structural_bytes(&npkg_bytes) {
        Ok(s) => s,
        Err(err) => {
            return record_rejected(
                E_FOUNDRY_ARTIFACT_TAMPERED,
                format!(
                    "candidate `{candidate_id}` failed .npkg structural verification [{}]: {}",
                    err.code, err.message
                ),
            );
        }
    };
    if *cand_structural.spec_id() != *incumbent.spec_id() {
        return record_rejected(
            E_FOUNDRY_SPEC_ID_MUTATED,
            format!(
                "candidate `{candidate_id}` .npkg header spec_id `{}` mutated frozen spec_id `{}`",
                encode_hex(cand_structural.spec_id()),
                incumbent.spec_id_hex()
            ),
        );
    }

    // 4. Fail-closed hot-swap compatibility & provenance/slice/compact-witness verification.
    let upgrade_report = match require_hotswap_compatible_npkg_upgrade(
        incumbent.npkg_bytes(),
        &npkg_bytes,
        &incumbent.contract_id_hex(),
    ) {
        Ok(rep) => rep,
        Err(err) => {
            return record_rejected(
                err.code,
                format!(
                    "candidate `{candidate_id}` failed hot-swap compatibility gate: {}",
                    err.message
                ),
            );
        }
    };

    // 5. Constant-time verification gate (statically required).
    match policy.ct_policy {
        CtGatePolicy::RequireConstantTime => {
            if !ct_checked {
                return record_rejected(
                    E_FOUNDRY_CT_GATE_FAILED,
                    format!(
                        "candidate `{candidate_id}` failed constant-time gate (ct_checked == false)"
                    ),
                );
            }
        }
    }

    // 6. Executable byte-length cross-check against verified `.npkg` container BEFORE budget gate.
    let actual_exec_len =
        u64::try_from(cand_structural.exec_text_slice().len()).unwrap_or(u64::MAX);
    if exec_byte_len != actual_exec_len || actual_exec_len != cand_structural.exec_text_len() {
        return record_rejected(
            E_FOUNDRY_EXEC_LEN_MISMATCH,
            format!(
                "candidate `{candidate_id}` declared exec_byte_len {exec_byte_len} disagrees with verified .npkg exec_text length {actual_exec_len}"
            ),
        );
    }
    if exec_byte_len == 0 || exec_byte_len > policy.max_exec_budget_bytes {
        return record_rejected(
            E_FOUNDRY_BUDGET_EXCEEDED,
            format!(
                "candidate `{candidate_id}` exec_byte_len {exec_byte_len} exceeds budget 1..={}",
                policy.max_exec_budget_bytes
            ),
        );
    }

    // 7. 4-layer semantic early cutoff evaluation.
    let decision_label = upgrade_decision_label(&upgrade_report.decision);
    match &upgrade_report.decision {
        NpkgUpgradeDecision::ReuseCachedNoReprove {
            canonical_ssa_blake3,
        } => {
            let verdict = FoundryVerdict::ReuseCachedNoReprove {
                candidate_id: candidate_id.clone(),
                canonical_ssa_blake3: canonical_ssa_blake3.clone(),
                incumbent_id: incumbent_id.clone(),
                incumbent_npkg_blake3: incumbent.npkg_blake3().to_string(),
                upgrade_decision_label: decision_label,
                trust_accounting,
            };
            let _ = ledger.append_verdict(
                incumbent,
                &verdict,
                format!(
                    "4-layer early cutoff hit (`ReuseCachedNoReprove`): canonical_ssa_blake3={canonical_ssa_blake3}; 0 re-proving required"
                ),
            )?;
            return Ok(verdict);
        }
        NpkgUpgradeDecision::HotSwapCallersUnaffected {
            contract_id: _,
            abi_id: _,
        } => {}
        NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id,
            old_abi_id,
            new_abi_id,
        } => {
            return record_rejected(
                E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
                format!(
                    "target ABI changed (`{old_abi_id}` -> `{new_abi_id}`) under contract `{contract_id}`"
                ),
            );
        }
    }

    // 8. Strictly-tighter ProvenBound monotonicity across ALL evaluated measures.
    let (all_strictly_tighter, bound_comparisons, non_dominant_reason) =
        match compare_all_bounds(incumbent.bounds(), &bounds, &policy.domain_sample_points) {
            Ok(res) => res,
            Err(err) => {
                return record_rejected(err.code, err.message);
            }
        };

    if !all_strictly_tighter {
        let verdict = FoundryVerdict::RetainedIncumbent {
            candidate_id: candidate_id.clone(),
            incumbent_id: incumbent_id.clone(),
            reason: non_dominant_reason.clone(),
            bound_comparisons,
            trust_accounting,
        };
        let _ = ledger.append_verdict(incumbent, &verdict, non_dominant_reason)?;
        return Ok(verdict);
    }

    // 9. Extract verified candidate provenance & stage into Mantle `castore`.
    let (cand_view, cand_prov, _cand_cw) =
        match verify_npkg_container_provenance_and_witness(&npkg_bytes, "candidate_stage") {
            Ok(v) => v,
            Err(err) => {
                return record_rejected(err.code, err.message);
            }
        };
    let cand_contract_id = *cand_view.contract_id();
    let cand_abi_id = *cand_view.abi_id();

    let staged_realization =
        match castore_stage.stage_npkg_realization(&cand_prov.package_recipe, &npkg_bytes) {
            Ok(rep) => rep,
            Err(err) => {
                return record_rejected(err.code, err.message);
            }
        };

    // 10. Atomic incumbent promotion.
    let previous_incumbent_id = incumbent.id().to_string();
    let new_prov_blake3 = cand_prov.provenance_blake3.clone();
    let new_canon_ssa = cand_prov.package_recipe.expected_canonical_ssa_blake3.clone();
    *incumbent = FoundryIncumbent {
        id: candidate_id.clone(),
        spec_id: *incumbent.spec_id(),
        contract_id: cand_contract_id,
        abi_id: cand_abi_id,
        canonical_ssa_blake3: new_canon_ssa,
        npkg_bytes,
        npkg_blake3: actual_npkg_blake3.clone(),
        provenance: cand_prov,
        exec_byte_len,
        bounds,
        ct_checked,
        staged_castore_root: Some(staged_realization.npkg_castore_root.clone()),
        trust_accounting: trust_accounting.clone(),
    };

    let verdict = FoundryVerdict::Promoted {
        candidate_id: candidate_id.clone(),
        previous_incumbent_id: previous_incumbent_id.clone(),
        new_incumbent_npkg_blake3: actual_npkg_blake3,
        provenance_blake3: new_prov_blake3,
        upgrade_decision_label: decision_label,
        bound_comparisons,
        staged_realization,
        trust_accounting,
    };
    let _ = ledger.append_verdict(
        incumbent,
        &verdict,
        format!("promoted `{candidate_id}` over `{previous_incumbent_id}` with strictly tighter ProvenBounds"),
    )?;
    Ok(verdict)
}

// ============================================================================
// 6. Pure Deterministic Fat `.npkg` v2 Container Builder (for Foundry Campaigns)
// ============================================================================

/// Parameters for deterministically packing a self-verified multi-ISA fat `.npkg` v2
/// container (`x86_64-baseline` + `aarch64-neon`) with embedded [`NpkgRecipeProvenanceV1`]
/// and compact [`NpkgCompactWitnessV1::ProvedRewriteTraceWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundryFatNpkgSpec<'a> {
    pub symbol: &'a str,
    pub spec_id_hex: &'a str,
    pub contract_id_hex: &'a str,
    pub abi_id_hex: &'a str,
    pub canonical_ssa_blake3: &'a str,
    pub pinned_toolchain_blake3: &'a str,
    pub x86_exec_bytes: &'a [u8],
    pub aarch64_exec_bytes: &'a [u8],
    pub x86_stack_bound_bytes: u32,
    pub aarch64_stack_bound_bytes: u32,
    pub ct_checked_final_program: bool,
    pub aarch64_override_contract_id_hex: Option<&'a str>,
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v.saturating_add(align.saturating_sub(rem))
    }
}

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    let nb = name.as_bytes();
    let ib = isa.as_bytes();
    e[..nb.len()].copy_from_slice(nb);
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + ib.len()].copy_from_slice(ib);
    e
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        let b3 = *blake3::hash(bytes).as_bytes();
        out[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    out
}

fn derive_slice_abi_id(package_abi_id_hex: &str, isa_profile: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-fat-slice-abi/v1\0");
    h.update(isa_profile.as_bytes());
    h.update(&[0u8]);
    h.update(package_abi_id_hex.as_bytes());
    h.finalize().to_hex().to_string()
}

/// Extract the verified executable text byte length (`exec_text_slice().len()`) from an `.npkg`
/// container after structural integrity verification.
pub fn verified_npkg_exec_text_len(npkg_bytes: &[u8]) -> Result<u64, FoundryError> {
    let structural = verify_npkg_structural_bytes(npkg_bytes).map_err(|err| {
        FoundryError::new(
            E_FOUNDRY_ARTIFACT_TAMPERED,
            format!("failed .npkg structural check [{}]: {}", err.code, err.message),
        )
    })?;
    let actual_len = u64::try_from(structural.exec_text_slice().len()).unwrap_or(u64::MAX);
    if actual_len != structural.exec_text_len() {
        return Err(FoundryError::new(
            E_FOUNDRY_EXEC_LEN_MISMATCH,
            format!(
                ".npkg exec_text slice len {actual_len} disagrees with header exec_text_len {}",
                structural.exec_text_len()
            ),
        ));
    }
    Ok(actual_len)
}

/// Deterministically pack a fat multi-ISA v2 `.npkg` container (`x86_64-baseline` +
/// `aarch64-neon`) with embedded [`NpkgRecipeProvenanceV1`] and compact
/// [`NpkgCompactWitnessV1::ProvedRewriteTraceWitness`].
///
/// When `aarch64_override_contract_id_hex` is `None`, self-verifies the container via
/// `noble-verify-core` before returning. When `Some(...)` is supplied (for adversarial
/// split-brain negative controls), constructs the raw container with the mismatched slice
/// provenance so the foundry gate can prove fail-closed rejection!
pub fn pack_foundry_fat_npkg_v2(spec: &FoundryFatNpkgSpec<'_>) -> Result<Vec<u8>, FoundryError> {
    let FoundryFatNpkgSpec {
        symbol,
        spec_id_hex,
        contract_id_hex,
        abi_id_hex,
        canonical_ssa_blake3,
        pinned_toolchain_blake3,
        x86_exec_bytes,
        aarch64_exec_bytes,
        x86_stack_bound_bytes,
        aarch64_stack_bound_bytes,
        ct_checked_final_program,
        aarch64_override_contract_id_hex,
    } = *spec;

    if symbol.is_empty() || symbol.len() > 64 || !symbol.is_ascii() {
        return Err(FoundryError::new(
            E_FOUNDRY_INVALID_INPUT,
            format!("invalid symbol `{symbol}`"),
        ));
    }
    if x86_exec_bytes.is_empty() || aarch64_exec_bytes.is_empty() {
        return Err(FoundryError::new(
            E_FOUNDRY_INVALID_INPUT,
            "x86_exec_bytes and aarch64_exec_bytes must be non-empty",
        ));
    }
    let spec_id = decode_hex32_strict(spec_id_hex)
        .map_err(|err| FoundryError::new(E_FOUNDRY_INVALID_INPUT, format!("spec_id: {err}")))?;
    let contract_id = decode_hex32_strict(contract_id_hex)
        .map_err(|err| FoundryError::new(E_FOUNDRY_INVALID_INPUT, format!("contract_id: {err}")))?;
    let abi_id = decode_hex32_strict(abi_id_hex)
        .map_err(|err| FoundryError::new(E_FOUNDRY_INVALID_INPUT, format!("abi_id: {err}")))?;

    let mut x86_slice = Vec::with_capacity(16 + x86_exec_bytes.len());
    x86_slice.extend_from_slice(b"\x7fELF-NOBLE-X86");
    x86_slice.extend_from_slice(x86_exec_bytes);

    let mut a64_slice = Vec::with_capacity(16 + aarch64_exec_bytes.len());
    a64_slice.extend_from_slice(b"\x7fELF-NOBLE-A64");
    a64_slice.extend_from_slice(aarch64_exec_bytes);

    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_slice),
    ]);

    let x86_slice_b3 = blake3::hash(&x86_slice).to_hex().to_string();
    let a64_slice_b3 = blake3::hash(&a64_slice).to_hex().to_string();
    let nfat_b3 = blake3::hash(&nfat).to_hex().to_string();

    let proved_rule_hash = blake3::hash(FOUNDRY_PROVED_REWRITE_RULE_LABEL)
        .to_hex()
        .to_string();
    let x86_abi_id = derive_slice_abi_id(abi_id_hex, NpkgCoreIsaProfile::X86_64Baseline.as_str());
    let a64_abi_id = derive_slice_abi_id(abi_id_hex, NpkgCoreIsaProfile::Aarch64Neon.as_str());
    let a64_contract = aarch64_override_contract_id_hex.unwrap_or(contract_id_hex);

    let x86_slice_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_id_hex.to_string(),
        parent_abi_id: x86_abi_id.clone(),
        pinned_toolchain_blake3: pinned_toolchain_blake3.to_string(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        rule_hashes: vec![proved_rule_hash.clone()],
        params_canonical_json: format!(r#"{{"isa":"x86_64-baseline","symbol":"{symbol}"}}"#),
        expected_output_blake3: x86_slice_b3.clone(),
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_id_hex.to_string(),
        expected_abi_id: x86_abi_id,
    })
    .map_err(|err| FoundryError::new(err.code, err.message))?;

    let a64_slice_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: a64_contract.to_string(),
        parent_abi_id: a64_abi_id.clone(),
        pinned_toolchain_blake3: pinned_toolchain_blake3.to_string(),
        transform: RecipeTransformKind::LowerAarch64Lap,
        rule_hashes: Vec::new(),
        params_canonical_json: format!(r#"{{"isa":"aarch64-neon","symbol":"{symbol}"}}"#),
        expected_output_blake3: a64_slice_b3.clone(),
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: a64_contract.to_string(),
        expected_abi_id: a64_abi_id,
    })
    .map_err(|err| FoundryError::new(err.code, err.message))?;

    let package_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_id_hex.to_string(),
        parent_abi_id: abi_id_hex.to_string(),
        pinned_toolchain_blake3: pinned_toolchain_blake3.to_string(),
        transform: RecipeTransformKind::PackFatNpkgV2,
        rule_hashes: vec![proved_rule_hash.clone()],
        params_canonical_json: format!(
            r#"{{"symbol":"{symbol}","spec_id":"{spec_id_hex}","contract_id":"{contract_id_hex}","abi_id":"{abi_id_hex}"}}"#
        ),
        expected_output_blake3: nfat_b3,
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_id_hex.to_string(),
        expected_abi_id: abi_id_hex.to_string(),
    })
    .map_err(|err| FoundryError::new(err.code, err.message))?;

    let x86_entry = NpkgSliceRecipeEntry::new(
        NpkgCoreIsaProfile::X86_64Baseline.as_str(),
        x86_slice_b3.clone(),
        u64::try_from(x86_slice.len()).unwrap_or(u64::MAX),
        x86_slice_recipe.clone(),
    )
    .map_err(|err| FoundryError::new(err.code, err.message))?;
    let a64_entry = NpkgSliceRecipeEntry::new(
        NpkgCoreIsaProfile::Aarch64Neon.as_str(),
        a64_slice_b3,
        u64::try_from(a64_slice.len()).unwrap_or(u64::MAX),
        a64_slice_recipe,
    )
    .map_err(|err| FoundryError::new(err.code, err.message))?;

    // Build canonical provenance JSON; when testing split-brain contracts, serialize with
    // recomputed provenance_blake3 so the tamper is specifically the split-brain slice contract.
    let provenance_json = if aarch64_override_contract_id_hex.is_none() {
        let prov = NpkgRecipeProvenanceV1::build(package_recipe, vec![x86_entry, a64_entry])
            .map_err(|err| FoundryError::new(err.code, err.message))?;
        prov.to_canonical_json()
    } else {
        let mut raw_prov = NpkgRecipeProvenanceV1 {
            schema: noble_verify_core::npkg_recipe::NPKG_RECIPE_PROVENANCE_SCHEMA_V1.to_string(),
            package_recipe,
            slice_recipes: vec![x86_entry, a64_entry],
            provenance_blake3: String::new(),
        };
        raw_prov.provenance_blake3 = raw_prov.recompute_provenance_blake3();
        raw_prov.to_canonical_json()
    };

    let x86_slice_len_u32 = u32::try_from(x86_slice.len())
        .map_err(|_| FoundryError::new(E_FOUNDRY_INVALID_INPUT, "x86 slice len u32 overflow"))?;
    let mut base_hasher = blake3::Hasher::new();
    base_hasher.update(b"noble-foundry-rewrite-base/v1\0");
    base_hasher.update(&x86_slice);
    let base_slice_blake3 = base_hasher.finalize().to_hex().to_string();

    let witness_json = if ct_checked_final_program {
        let cw = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3,
            optimized_slice_blake3: x86_slice_b3.clone(),
            base_receipt_blake3: x86_slice_recipe.recipe_blake3,
            rule_hashes: vec![proved_rule_hash],
            rule_offsets: vec![0u32],
            ct_checked_final_program: true,
            step_bound_non_increasing: true,
            byte_len_before: x86_slice_len_u32,
            byte_len_after: x86_slice_len_u32,
        })
        .map_err(|err| FoundryError::new(err.code, err.message))?;
        if cw.trust_role() != NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly {
            return Err(FoundryError::new(
                E_FOUNDRY_INVALID_INPUT,
                "compact witness trust role invariant violated",
            ));
        }
        cw.verify_against_slice_digest(&x86_slice_b3)
            .map_err(|err| FoundryError::new(err.code, err.message))?;
        cw.to_canonical_json()
    } else {
        // Adversarial negative control: compact witness with ct_checked_final_program=false.
        let mut raw_cw = NpkgCompactWitnessV1 {
            schema: noble_verify_core::npkg_recipe::NPKG_COMPACT_WITNESS_SCHEMA_V1.to_string(),
            witness_kind: NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
                base_slice_blake3,
                optimized_slice_blake3: x86_slice_b3,
                base_receipt_blake3: x86_slice_recipe.recipe_blake3,
                rule_hashes: vec![proved_rule_hash],
                rule_offsets: vec![0u32],
                ct_checked_final_program: false,
                step_bound_non_increasing: true,
                byte_len_before: x86_slice_len_u32,
                byte_len_after: x86_slice_len_u32,
            },
            witness_blake3: String::new(),
        };
        raw_cw.witness_blake3 = raw_cw.recompute_witness_blake3();
        raw_cw.to_canonical_json()
    };
    let witness_bytes = witness_json.as_bytes();

    let a64_exec_off = align_up(x86_exec_bytes.len().max(1), NPKG_PAGE_SIZE as usize);
    let mut exec_text = vec![0u8; a64_exec_off + aarch64_exec_bytes.len()];
    exec_text[..x86_exec_bytes.len()].copy_from_slice(x86_exec_bytes);
    exec_text[a64_exec_off..a64_exec_off + aarch64_exec_bytes.len()]
        .copy_from_slice(aarch64_exec_bytes);

    let x86_len_u32 = u32::try_from(x86_exec_bytes.len())
        .map_err(|_| FoundryError::new(E_FOUNDRY_INVALID_INPUT, "x86 exec len overflow"))?;
    let a64_off_u32 = u32::try_from(a64_exec_off)
        .map_err(|_| FoundryError::new(E_FOUNDRY_INVALID_INPUT, "a64 exec off overflow"))?;
    let a64_len_u32 = u32::try_from(aarch64_exec_bytes.len())
        .map_err(|_| FoundryError::new(E_FOUNDRY_INVALID_INPUT, "a64 exec len overflow"))?;

    let mut symtab = Vec::with_capacity(NPKG_SYMTAB_ENTRY_SIZE * 2);
    symtab.extend_from_slice(&make_symtab_entry(
        symbol,
        0,
        x86_len_u32,
        x86_stack_bound_bytes,
        NpkgCoreIsaProfile::X86_64Baseline.as_str(),
    ));
    symtab.extend_from_slice(&make_symtab_entry(
        symbol,
        a64_off_u32,
        a64_len_u32,
        aarch64_stack_bound_bytes,
        NpkgCoreIsaProfile::Aarch64Neon.as_str(),
    ));

    let metadata_str = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"symbol\":\"{symbol}\",\"recipe_provenance\":{provenance_json}}}"
    );
    let meta = metadata_str.as_bytes();

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(meta);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(&exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(&nfat);
    let witness_off = align_up(out.len(), 8);
    out.resize(witness_off, 0);
    out.extend_from_slice(witness_bytes);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT
        | NPKG_FLAG_HAS_WITNESS
        | NPKG_FLAG_ELF_DYN
        | NPKG_FLAG_FAT_MULTI_ISA;
    let payload_b3 = *blake3::hash(&nfat).as_bytes();
    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(meta).as_bytes();
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let witness_b3 = *blake3::hash(witness_bytes).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    out[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&2u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(meta.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(nfat.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&(witness_off as u64).to_le_bytes());
    out[216..224].copy_from_slice(&(witness_bytes.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);

    if aarch64_override_contract_id_hex.is_none() && ct_checked_final_program {
        let _ = verify_npkg_container_provenance_and_witness(&out, "packed_foundry_npkg")
            .map_err(|err| FoundryError::new(err.code, err.message))?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_verify_core::evidence::ExecutionModel;
    use noble_verify_core::npkg_recipe::E_NPKG_WITNESS_CT_REQUIRED;
    use noble_verify_core::recipe::{alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3};
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, InputParamRange,
    };

    const SAMPLE_NSSA_V1: &str = r#"
@pre writable_const 0 64
fn lms_ct_root_eq_exec(buf.u8 %roots, buf.u8 %out, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %tc0 = buf.load.u64 %roots, %c0
  %ex0 = buf.load.u64 %roots, %c0
  %diff = i64.xor %tc0, %ex0
  ret %diff
}
"#;

    const SAMPLE_NSSA_V3_OPT: &str = r#"
@pre writable_const 0 64
fn lms_ct_root_eq_exec(buf.u8 %roots, buf.u8 %out, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %tc0 = buf.load.u64 %roots, %c0
  %ex0 = buf.load.u64 %roots, %c0
  %x0 = i64.xor %tc0, %ex0
  %norm = i64.or %x0, %c0
  ret %norm
}
"#;

    fn test_domain() -> InputDomain {
        let mut params = BTreeMap::new();
        params.insert(
            "n".to_string(),
            InputParamRange {
                min: 1,
                max: Some(1024),
            },
        );
        InputDomain::new("root_words", params).expect("valid domain")
    }

    fn mk_bounds(insn_coeff: u64, insn_off: u64, stack_bytes: u64, tag: &str) -> Vec<ProvenBound> {
        let insns = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            test_domain(),
            BoundExpr::Linear {
                coeff: insn_coeff,
                var: "n".to_string(),
                offset: insn_off,
            },
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            format!("Noble.Foundry.{tag}_insns"),
        )
        .expect("insn bound");
        let stack = ProvenBound::new(
            ResourceUnit::StackBytes,
            test_domain(),
            BoundExpr::Const(stack_bytes),
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::StaticPeakStackBytes,
            format!("Noble.Foundry.{tag}_stack"),
        )
        .expect("stack bound");
        vec![insns, stack]
    }

    fn test_policy() -> FoundryPolicy {
        FoundryPolicy::new(
            16_384,
            vec![
                BTreeMap::from([("n".to_string(), 1u64)]),
                BTreeMap::from([("n".to_string(), 64u64)]),
                BTreeMap::from([("n".to_string(), 1024u64)]),
            ],
        )
        .expect("policy")
    }

    #[test]
    fn foundry_e2e_cutoff_promotion_and_five_adversarial_rejections() {
        let spec_id = *blake3::hash(b"noble-spec/v1:lms_ct_root_eq").as_bytes();
        let spec_id_hex = encode_hex(&spec_id);
        let contract_id_hex = blake3::hash(b"noble-contract/v1:lms_ct_root_eq")
            .to_hex()
            .to_string();
        let abi_id_hex = blake3::hash(b"noble-abi/v1:sysv-x86_64-aarch64")
            .to_hex()
            .to_string();
        let toolchain_hex = blake3::hash(b"noble-toolchain-lean-4.35.0")
            .to_hex()
            .to_string();

        let ssa_v1 = compute_alpha_canonical_ssa_blake3(SAMPLE_NSSA_V1);
        let nssa_v2_alpha =
            alpha_rename_nssa_ident(SAMPLE_NSSA_V1, "%diff", "%acc_diff").expect("alpha rename");
        let ssa_v2 = compute_alpha_canonical_ssa_blake3(&nssa_v2_alpha);
        assert_eq!(ssa_v1, ssa_v2);
        let ssa_v3 = compute_alpha_canonical_ssa_blake3(SAMPLE_NSSA_V3_OPT);
        assert_ne!(ssa_v1, ssa_v3);

        let x86_v1: [u8; 8] = [0x48, 0x31, 0xc0, 0x48, 0x31, 0xf7, 0x90, 0xc3];
        let a64_v1: [u8; 8] = [0x00, 0x00, 0x01, 0xca, 0xc0, 0x03, 0x5f, 0xd6];
        let x86_v3: [u8; 4] = [0x48, 0x31, 0xf7, 0xc3];
        let a64_v3: [u8; 8] = [0x00, 0x00, 0x01, 0xca, 0xc0, 0x03, 0x5f, 0xd6];

        let npkg_v1 = pack_foundry_fat_npkg_v2(&FoundryFatNpkgSpec {
            symbol: "lms_ct_root_eq_exec",
            spec_id_hex: &spec_id_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            canonical_ssa_blake3: &ssa_v1,
            pinned_toolchain_blake3: &toolchain_hex,
            x86_exec_bytes: &x86_v1,
            aarch64_exec_bytes: &a64_v1,
            x86_stack_bound_bytes: 64,
            aarch64_stack_bound_bytes: 64,
            ct_checked_final_program: true,
            aarch64_override_contract_id_hex: None,
        })
        .expect("pack v1");

        let v1_exec_len = verified_npkg_exec_text_len(&npkg_v1).expect("v1 exec len");
        let policy = test_policy();
        let mut stage = MantleCastoreStagingAdapter::in_memory();
        let mut ledger = FoundryLedger::new();

        // Incumbent lying about exec_byte_len must also fail closed!
        let bad_inc_err = FoundryIncumbent::new(
            "bad_incumbent_lying_len",
            spec_id,
            npkg_v1.clone(),
            1,
            mk_bounds(4, 48, 64, "v1"),
            true,
            &FoundryConsumerWitness::none(),
            &policy,
        )
        .expect_err("incumbent lying about exec_byte_len must fail closed");
        assert_eq!(bad_inc_err.code, E_FOUNDRY_EXEC_LEN_MISMATCH);

        let mut incumbent = FoundryIncumbent::new(
            "lms_ct_root_eq_v1",
            spec_id,
            npkg_v1.clone(),
            v1_exec_len,
            mk_bounds(4, 48, 64, "v1"),
            true,
            &FoundryConsumerWitness::none(),
            &policy,
        )
        .expect("incumbent v1");
        let staged_v1 = stage
            .stage_npkg_realization(&incumbent.provenance().package_recipe, &npkg_v1)
            .expect("stage v1");
        incumbent.record_staged_castore_root(staged_v1.npkg_castore_root);

        // Candidate v2: alpha-refactored -> ReuseCachedNoReprove!
        let npkg_v2 = pack_foundry_fat_npkg_v2(&FoundryFatNpkgSpec {
            symbol: "lms_ct_root_eq_exec",
            spec_id_hex: &spec_id_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            canonical_ssa_blake3: &ssa_v2,
            pinned_toolchain_blake3: &toolchain_hex,
            x86_exec_bytes: &x86_v1,
            aarch64_exec_bytes: &a64_v1,
            x86_stack_bound_bytes: 64,
            aarch64_stack_bound_bytes: 64,
            ct_checked_final_program: true,
            aarch64_override_contract_id_hex: None,
        })
        .expect("pack v2");
        let v2_exec_len = verified_npkg_exec_text_len(&npkg_v2).expect("v2 exec len");
        let v2_verdict = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "lms_ct_root_eq_v2_alpha".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_v2).to_hex().to_string(),
                npkg_bytes: npkg_v2,
                exec_byte_len: v2_exec_len,
                bounds: mk_bounds(4, 48, 64, "v2"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("eval v2");
        assert_eq!(v2_verdict.verdict_tag(), "reuse_cached_no_reprove");
        assert_eq!(v2_verdict.trust_accounting().foundry_trust_role, FOUNDRY_TRUST_ROLE);
        assert!(!v2_verdict.trust_accounting().execution_admitted);

        // Candidate v3: strictly tighter ProvenBounds -> Promoted & staged in Mantle castore!
        let npkg_v3 = pack_foundry_fat_npkg_v2(&FoundryFatNpkgSpec {
            symbol: "lms_ct_root_eq_exec",
            spec_id_hex: &spec_id_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            canonical_ssa_blake3: &ssa_v3,
            pinned_toolchain_blake3: &toolchain_hex,
            x86_exec_bytes: &x86_v3,
            aarch64_exec_bytes: &a64_v3,
            x86_stack_bound_bytes: 32,
            aarch64_stack_bound_bytes: 32,
            ct_checked_final_program: true,
            aarch64_override_contract_id_hex: None,
        })
        .expect("pack v3");
        let npkg_v3_b3 = blake3::hash(&npkg_v3).to_hex().to_string();
        let v3_exec_len = verified_npkg_exec_text_len(&npkg_v3).expect("v3 exec len");
        let v3_verdict = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "lms_ct_root_eq_v3_opt".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: npkg_v3_b3.clone(),
                npkg_bytes: npkg_v3.clone(),
                exec_byte_len: v3_exec_len,
                bounds: mk_bounds(2, 20, 32, "v3"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("eval v3");
        assert_eq!(v3_verdict.verdict_tag(), "promoted");
        assert_eq!(incumbent.id(), "lms_ct_root_eq_v3_opt");
        assert_eq!(incumbent.npkg_blake3(), npkg_v3_b3);

        // Adversarial 1: mutated spec_id -> E_FOUNDRY_SPEC_ID_MUTATED
        let bad_spec = [0xEEu8; 32];
        let r1 = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv1_mutated_spec".to_string(),
                declared_spec_id: bad_spec,
                expected_npkg_blake3: npkg_v3_b3.clone(),
                npkg_bytes: npkg_v3.clone(),
                exec_byte_len: v3_exec_len,
                bounds: mk_bounds(1, 10, 16, "adv1"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv1");
        assert_eq!(r1.denial_code(), Some(E_FOUNDRY_SPEC_ID_MUTATED));

        // Adversarial 2: regressed ProvenBound -> RetainedIncumbent
        let ssa_adv2 = compute_alpha_canonical_ssa_blake3("fn f(%x: i64) -> i64 { ret %x }");
        let npkg_adv2 = pack_foundry_fat_npkg_v2(&FoundryFatNpkgSpec {
            symbol: "lms_ct_root_eq_exec",
            spec_id_hex: &spec_id_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            canonical_ssa_blake3: &ssa_adv2,
            pinned_toolchain_blake3: &toolchain_hex,
            x86_exec_bytes: &x86_v3,
            aarch64_exec_bytes: &a64_v3,
            x86_stack_bound_bytes: 32,
            aarch64_stack_bound_bytes: 32,
            ct_checked_final_program: true,
            aarch64_override_contract_id_hex: None,
        })
        .expect("pack adv2");
        let adv2_exec_len = verified_npkg_exec_text_len(&npkg_adv2).expect("adv2 exec len");
        let r2 = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv2_regressed_bound".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_adv2).to_hex().to_string(),
                npkg_bytes: npkg_adv2.clone(),
                exec_byte_len: adv2_exec_len,
                bounds: mk_bounds(5, 60, 48, "adv2"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv2");
        assert_eq!(r2.verdict_tag(), "retained_incumbent");

        // Adversarial 3: CT violation (both candidate flag AND compact witness)
        let r3 = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv3_ct_violation".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_adv2).to_hex().to_string(),
                npkg_bytes: npkg_adv2,
                exec_byte_len: adv2_exec_len,
                bounds: mk_bounds(1, 10, 16, "adv3"),
                ct_checked: false,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv3");
        assert_eq!(r3.denial_code(), Some(E_FOUNDRY_CT_GATE_FAILED));

        let npkg_adv3_witness_ct = pack_foundry_fat_npkg_v2(&FoundryFatNpkgSpec {
            symbol: "lms_ct_root_eq_exec",
            spec_id_hex: &spec_id_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            canonical_ssa_blake3: &ssa_adv2,
            pinned_toolchain_blake3: &toolchain_hex,
            x86_exec_bytes: &x86_v3,
            aarch64_exec_bytes: &a64_v3,
            x86_stack_bound_bytes: 16,
            aarch64_stack_bound_bytes: 16,
            ct_checked_final_program: false,
            aarch64_override_contract_id_hex: None,
        })
        .expect("pack adv3 witness ct");
        let r3b = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv3b_compact_witness_ct".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_adv3_witness_ct).to_hex().to_string(),
                npkg_bytes: npkg_adv3_witness_ct,
                exec_byte_len: adv2_exec_len,
                bounds: mk_bounds(1, 10, 16, "adv3b"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv3b");
        assert_eq!(r3b.denial_code(), Some(E_NPKG_WITNESS_CT_REQUIRED));

        // Adversarial 4: split-brain slice contract mismatch -> E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        let bad_slice_contract = blake3::hash(b"evil-split-brain-contract").to_hex().to_string();
        let npkg_adv4 = pack_foundry_fat_npkg_v2(&FoundryFatNpkgSpec {
            symbol: "lms_ct_root_eq_exec",
            spec_id_hex: &spec_id_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            canonical_ssa_blake3: &ssa_adv2,
            pinned_toolchain_blake3: &toolchain_hex,
            x86_exec_bytes: &x86_v3,
            aarch64_exec_bytes: &a64_v3,
            x86_stack_bound_bytes: 16,
            aarch64_stack_bound_bytes: 16,
            ct_checked_final_program: true,
            aarch64_override_contract_id_hex: Some(&bad_slice_contract),
        })
        .expect("pack adv4");
        let r4 = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv4_split_brain_slice".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_adv4).to_hex().to_string(),
                npkg_bytes: npkg_adv4,
                exec_byte_len: adv2_exec_len,
                bounds: mk_bounds(1, 10, 16, "adv4"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv4");
        assert_eq!(r4.denial_code(), Some(E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE));

        // Adversarial 5: 1-bit tampered .npkg bytes -> E_FOUNDRY_ARTIFACT_TAMPERED
        let mut tampered_v3 = npkg_v3.clone();
        let last_idx = tampered_v3.len().saturating_sub(1);
        tampered_v3[last_idx] ^= 0x01;
        let r5 = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv5_1bit_tamper".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&tampered_v3).to_hex().to_string(),
                npkg_bytes: tampered_v3,
                exec_byte_len: v3_exec_len,
                bounds: mk_bounds(1, 10, 16, "adv5"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv5");
        assert_eq!(r5.denial_code(), Some(E_FOUNDRY_ARTIFACT_TAMPERED));

        // Active incumbent MUST remain v3 undisturbed after all 5 adversarial attacks!
        assert_eq!(incumbent.id(), "lms_ct_root_eq_v3_opt");
        assert_eq!(incumbent.npkg_blake3(), npkg_v3_b3);
        ledger.verify_chain().expect("ledger chain intact");

        // Adversarial 6: crossing ProvenBound (1*n + 200 vs 2*n + 20) -> RetainedIncumbent!
        let ssa_cross = compute_alpha_canonical_ssa_blake3("fn cross(%a: i64) -> i64 { ret %a }");
        let npkg_cross = pack_foundry_fat_npkg_v2(&FoundryFatNpkgSpec {
            symbol: "lms_ct_root_eq_exec",
            spec_id_hex: &spec_id_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            canonical_ssa_blake3: &ssa_cross,
            pinned_toolchain_blake3: &toolchain_hex,
            x86_exec_bytes: &x86_v3,
            aarch64_exec_bytes: &a64_v3,
            x86_stack_bound_bytes: 16,
            aarch64_stack_bound_bytes: 16,
            ct_checked_final_program: true,
            aarch64_override_contract_id_hex: None,
        })
        .expect("pack cross");
        let cross_exec_len = verified_npkg_exec_text_len(&npkg_cross).expect("cross exec len");
        let r_cross = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv6_crossing_bound".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_cross).to_hex().to_string(),
                npkg_bytes: npkg_cross.clone(),
                exec_byte_len: cross_exec_len,
                bounds: mk_bounds(1, 200, 16, "cross"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv6");
        assert_eq!(r_cross.verdict_tag(), "retained_incumbent");

        // Adversarial 7: sneaky .npkg header spec_id mutation (declared_spec_id matches frozen,
        // but .npkg binary header carries a different spec_id) -> E_FOUNDRY_SPEC_ID_MUTATED!
        let evil_header_spec_hex = encode_hex(&[0xDDu8; 32]);
        let npkg_evil_hdr = pack_foundry_fat_npkg_v2(&FoundryFatNpkgSpec {
            symbol: "lms_ct_root_eq_exec",
            spec_id_hex: &evil_header_spec_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            canonical_ssa_blake3: &ssa_cross,
            pinned_toolchain_blake3: &toolchain_hex,
            x86_exec_bytes: &x86_v3,
            aarch64_exec_bytes: &a64_v3,
            x86_stack_bound_bytes: 16,
            aarch64_stack_bound_bytes: 16,
            ct_checked_final_program: true,
            aarch64_override_contract_id_hex: None,
        })
        .expect("pack evil hdr");
        let r_hdr = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv7_header_spec_id_mutated".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_evil_hdr).to_hex().to_string(),
                npkg_bytes: npkg_evil_hdr,
                exec_byte_len: cross_exec_len,
                bounds: mk_bounds(1, 10, 16, "adv7"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv7");
        assert_eq!(r_hdr.denial_code(), Some(E_FOUNDRY_SPEC_ID_MUTATED));

        // Adversarial 8a: candidate lies about exec_byte_len (smaller than actual container
        // exec_text to evade max_exec_budget_bytes!) -> E_FOUNDRY_EXEC_LEN_MISMATCH!
        let tight_policy = FoundryPolicy::new(
            cross_exec_len.saturating_sub(1),
            policy.domain_sample_points.clone(),
        )
        .expect("tight policy");
        let r_lie_small = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv8a_lying_exec_len_under".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_cross).to_hex().to_string(),
                npkg_bytes: npkg_cross.clone(),
                exec_byte_len: 1,
                bounds: mk_bounds(1, 10, 16, "adv8a"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &tight_policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv8a");
        assert_eq!(r_lie_small.denial_code(), Some(E_FOUNDRY_EXEC_LEN_MISMATCH));

        // Adversarial 8b: candidate lies about exec_byte_len (larger than actual container
        // exec_text) -> E_FOUNDRY_EXEC_LEN_MISMATCH BEFORE budget check!
        let r_lie_large = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv8b_lying_exec_len_over".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_cross).to_hex().to_string(),
                npkg_bytes: npkg_cross.clone(),
                exec_byte_len: cross_exec_len.saturating_add(1),
                bounds: mk_bounds(1, 10, 16, "adv8b"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv8b");
        assert_eq!(r_lie_large.denial_code(), Some(E_FOUNDRY_EXEC_LEN_MISMATCH));

        // Adversarial 8c: honest exec_byte_len == actual container exec_text exceeding tight
        // policy budget -> E_FOUNDRY_BUDGET_EXCEEDED!
        let r_budget = evaluate_candidate_promotion(
            &mut incumbent,
            FoundryCandidate {
                candidate_id: "adv8c_budget_exceeded".to_string(),
                declared_spec_id: spec_id,
                expected_npkg_blake3: blake3::hash(&npkg_cross).to_hex().to_string(),
                npkg_bytes: npkg_cross,
                exec_byte_len: cross_exec_len,
                bounds: mk_bounds(1, 10, 16, "adv8c"),
                ct_checked: true,
                consumer_witness: FoundryConsumerWitness::none(),
            },
            &tight_policy,
            &mut stage,
            &mut ledger,
        )
        .expect("adv8c");
        assert_eq!(r_budget.denial_code(), Some(E_FOUNDRY_BUDGET_EXCEEDED));

        // Ledger tamper detection fails closed with E_FOUNDRY_LEDGER_TAMPERED!
        ledger.verify_chain().expect("chain still valid");
        let mut tampered_ledger = ledger.clone();
        tampered_ledger.entries[0].detail.push_str(" tampered");
        assert_eq!(
            tampered_ledger.verify_chain().expect_err("tamper detected").code,
            E_FOUNDRY_LEDGER_TAMPERED
        );
    }
}
