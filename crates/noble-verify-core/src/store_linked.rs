#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc`, zero-POSIX Store-Native `.npkg` v3 CAS DAG Node,
//! `NDEP` Dependency-Table Codec, and `O(artifacts)` `ArtifactBaseTableCore` State Machine.
//!
//! Single-container invariant:
//! - Executable wire bundles MUST be `.npkg` v3 (`NPKG\x03\x00\x00\x00`) ONLY — ZERO secondary
//!   `.nsto` container framing, headers, or duplicate ISA enums exist anywhere in this module.
//! - Inside the World Store, DAG composition operates directly on sealed [`StoreCasNode`]s
//!   minted from `.npkg` v3 (either full proof-replayed [`NpkgV3Admitted`] /
//!   [`NpkgV3IntegrityAdmitted`], or explicitly `*_unadmitted` structural inspection that is
//!   refused before any W^X RX seal).
//! - Delegates ALL 4 KiB W^X disjointness, slot resolution, monotone subsumption (`c_new ⊑ c_old`),
//!   non-self-eviction, topological acyclicity, and `NDEP` header/record bounds directly to the
//!   Verus-verified `#![no_std]` cores in `noble_pcc_elf_core::{store_link_core, npkg_header_core}`.
//!
//! Sealed constructor — cannot forge a `StoreCasNode` outside verified `.npkg` v3 admission (`E0451`):
//! ```compile_fail,E0451
//! # use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
//! # use noble_verify_core::store_linked::StoreCasNode;
//! fn forge() -> StoreCasNode {
//!     StoreCasNode {
//!         isa: NpkgCoreIsaProfile::X86_64Baseline,
//!         artifact_blake3: [0u8; 32],
//!         code_blake3: [0u8; 32],
//!         code_len: 16,
//!         proof_admitted: true,
//!         deps: Vec::new(),
//!         entries: Vec::new(),
//!     }
//! }
//! ```

use alloc::{format, string::String, vec::Vec};
use core::fmt;

use noble_pcc_elf_core::npkg_header_core::{
    parse_npkg_v3_dep_table_header, validate_single_executable_container_magic, NpkgV3CoreError,
    NPKG_DEP_RECORD_BYTES, NPKG_DEP_TABLE_HEADER_BYTES, NPKG_DEP_TABLE_MAGIC, NPKG_MAX_DEPS,
};
use noble_pcc_elf_core::store_link_core::{
    check_hotswap_dep_not_evicted, check_store_hotswap_subsumption, parse_store_dep_record,
    resolve_base_table_slot_addr, validate_base_table_disjoint_wx,
    validate_store_contract_ids_unique, ContractId256, StoreBaseRegion, StoreCasEntryRecord,
    StoreDagCoreError, STORE_MAX_BASE_SLOTS, STORE_TRAMPOLINE_STRIDE, STORE_WX_PAGE_SIZE_4K,
};
pub use noble_pcc_elf_core::store_link_core::{
    validate_store_dep_graph_acyclic, StoreDepCoreError, STORE_DEP_RECORD_BYTES, STORE_MAX_DEPS,
    STORE_MAX_ENTRIES,
};

use crate::npkg_core::NpkgCoreIsaProfile;
use crate::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3Admitted, NpkgV3IntegrityAdmitted,
    NpkgV3StructuralView,
};
use crate::pqc_lms::ct_root_eq;

/// Domain separation prefix for Store-Native CAS DAG code-image BLAKE3 digest.
pub const STORE_CAS_CODE_DIGEST_DOMAIN: &[u8] = b"noble-store-cas-code/v1\0";
/// Domain separation prefix for `ArtifactBaseTableCore` state digest.
pub const STORE_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-store-base-table/v1\0";
/// Fail-closed denial code when a retired secondary container (`.nsto`, `.unpkg`, legacy v1/v2) is supplied.
pub const E_SECONDARY_CONTAINER_FORBIDDEN: &str = "E_SECONDARY_CONTAINER_FORBIDDEN";

const _: () = assert!(STORE_DEP_RECORD_BYTES == NPKG_DEP_RECORD_BYTES as usize);
const _: () = assert!(STORE_TRAMPOLINE_STRIDE == 8);
const _: () = assert!(STORE_MAX_ENTRIES == 4096);
const _: () = assert!(STORE_MAX_DEPS == NPKG_MAX_DEPS);
const _: () = assert!(STORE_MAX_BASE_SLOTS == 64);
const _: () = assert!(STORE_WX_PAGE_SIZE_4K == 4096);

/// Exhaustive machine-readable error kind for Store-Native `.npkg` v3 CAS DAG operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreDagErrorKind {
    SecondaryContainerForbidden,
    NpkgV3StructuralInvalid,
    UnadmittedNodeForbidden,
    DepTableInvalid,
    DepCountExceedsMax,
    ZeroEntries,
    EntryCountExceedsMax,
    CodeTooShortForTrampolines,
    BodyBeforeTrampolines,
    BadBodyAlignment,
    DuplicateContractId,
    TrampolineOutOfBounds,
    BadTrampolineOpcode,
    TrampolineTargetMismatch,
    BadTrampolinePadding,
    TrampolineDisplacementOverflow,
    BaseTableExceedsMax,
    NullOrEmptyBaseRegion,
    UnalignedBaseAddress,
    BaseRegionOverflow,
    BaseRegionsOverlap,
    InvalidBaseSlotIndex,
    InvalidEntrySlotIndex,
    SlotAddressOverflow,
    HotswapEntryCountShrank,
    HotswapContractMismatch,
    HotswapCapEscalation,
    HotswapStackWidened,
    HotswapIsaMismatch,
    ArtifactPinMismatch,
    CodePinMismatch,
    IsaPinMismatch,
    LayoutOverflow,
}

impl StoreDagErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::SecondaryContainerForbidden => E_SECONDARY_CONTAINER_FORBIDDEN,
            Self::NpkgV3StructuralInvalid => "E_STORE_DAG_NPKG_V3_INVALID",
            Self::UnadmittedNodeForbidden => "E_STORE_DAG_UNADMITTED_NODE_FORBIDDEN",
            Self::DepTableInvalid => "E_STORE_DAG_NDEP_INVALID",
            Self::DepCountExceedsMax => "E_STORE_DAG_DEP_COUNT_EXCEEDS_MAX",
            Self::ZeroEntries => "E_STORE_DAG_ZERO_ENTRIES",
            Self::EntryCountExceedsMax => "E_STORE_DAG_ENTRY_COUNT_EXCEEDS_MAX",
            Self::CodeTooShortForTrampolines => "E_STORE_DAG_CODE_TOO_SHORT",
            Self::BodyBeforeTrampolines => "E_STORE_DAG_BODY_BEFORE_TRAMPOLINES",
            Self::BadBodyAlignment => "E_STORE_DAG_BAD_BODY_ALIGNMENT",
            Self::DuplicateContractId => "E_STORE_DAG_DUPLICATE_CONTRACT_ID",
            Self::TrampolineOutOfBounds => "E_STORE_DAG_TRAMPOLINE_OOB",
            Self::BadTrampolineOpcode => "E_STORE_DAG_BAD_TRAMPOLINE_OPCODE",
            Self::TrampolineTargetMismatch => "E_STORE_DAG_TRAMPOLINE_TARGET_MISMATCH",
            Self::BadTrampolinePadding => "E_STORE_DAG_BAD_TRAMPOLINE_PADDING",
            Self::TrampolineDisplacementOverflow => "E_STORE_DAG_TRAMPOLINE_DISP_OVERFLOW",
            Self::BaseTableExceedsMax => "E_STORE_DAG_BASE_TABLE_FULL",
            Self::NullOrEmptyBaseRegion => "E_STORE_DAG_NULL_OR_EMPTY_BASE",
            Self::UnalignedBaseAddress => "E_STORE_DAG_UNALIGNED_BASE",
            Self::BaseRegionOverflow => "E_STORE_DAG_BASE_OVERFLOW",
            Self::BaseRegionsOverlap => "E_STORE_DAG_BASE_OVERLAP",
            Self::InvalidBaseSlotIndex => "E_STORE_DAG_INVALID_BASE_SLOT",
            Self::InvalidEntrySlotIndex => "E_STORE_DAG_INVALID_ENTRY_SLOT",
            Self::SlotAddressOverflow => "E_STORE_DAG_SLOT_ADDR_OVERFLOW",
            Self::HotswapEntryCountShrank => "E_STORE_DAG_HOTSWAP_ENTRY_COUNT_SHRANK",
            Self::HotswapContractMismatch => "E_STORE_DAG_HOTSWAP_CONTRACT_MISMATCH",
            Self::HotswapCapEscalation => "E_STORE_DAG_HOTSWAP_CAP_ESCALATION",
            Self::HotswapStackWidened => "E_STORE_DAG_HOTSWAP_STACK_WIDENED",
            Self::HotswapIsaMismatch => "E_STORE_DAG_HOTSWAP_ISA_MISMATCH",
            Self::ArtifactPinMismatch => "E_STORE_DAG_ARTIFACT_PIN_MISMATCH",
            Self::CodePinMismatch => "E_STORE_DAG_CODE_PIN_MISMATCH",
            Self::IsaPinMismatch => "E_STORE_DAG_ISA_PIN_MISMATCH",
            Self::LayoutOverflow => "E_STORE_DAG_LAYOUT_OVERFLOW",
        }
    }

    pub const fn from_core(err: StoreDagCoreError) -> Self {
        match err {
            StoreDagCoreError::ZeroEntries => Self::ZeroEntries,
            StoreDagCoreError::EntryCountExceedsMax => Self::EntryCountExceedsMax,
            StoreDagCoreError::CodeTooShortForTrampolines => Self::CodeTooShortForTrampolines,
            StoreDagCoreError::BodyBeforeTrampolines => Self::BodyBeforeTrampolines,
            StoreDagCoreError::BadBodyAlignment => Self::BadBodyAlignment,
            StoreDagCoreError::DuplicateContractId => Self::DuplicateContractId,
            StoreDagCoreError::TrampolineOutOfBounds => Self::TrampolineOutOfBounds,
            StoreDagCoreError::BadTrampolineOpcode => Self::BadTrampolineOpcode,
            StoreDagCoreError::TrampolineTargetMismatch => Self::TrampolineTargetMismatch,
            StoreDagCoreError::BadTrampolinePadding => Self::BadTrampolinePadding,
            StoreDagCoreError::TrampolineDisplacementOverflow => {
                Self::TrampolineDisplacementOverflow
            }
            StoreDagCoreError::BaseTableExceedsMax => Self::BaseTableExceedsMax,
            StoreDagCoreError::NullOrEmptyBaseRegion => Self::NullOrEmptyBaseRegion,
            StoreDagCoreError::UnalignedBaseAddress => Self::UnalignedBaseAddress,
            StoreDagCoreError::BaseRegionOverflow => Self::BaseRegionOverflow,
            StoreDagCoreError::BaseRegionsOverlap => Self::BaseRegionsOverlap,
            StoreDagCoreError::InvalidBaseSlotIndex => Self::InvalidBaseSlotIndex,
            StoreDagCoreError::InvalidEntrySlotIndex => Self::InvalidEntrySlotIndex,
            StoreDagCoreError::SlotAddressOverflow => Self::SlotAddressOverflow,
            StoreDagCoreError::HotswapEntryCountShrank => Self::HotswapEntryCountShrank,
            StoreDagCoreError::HotswapContractMismatch => Self::HotswapContractMismatch,
            StoreDagCoreError::HotswapCapEscalation => Self::HotswapCapEscalation,
            StoreDagCoreError::HotswapStackWidened => Self::HotswapStackWidened,
        }
    }
}

/// Structured fail-closed error returned by the Store-Native CAS DAG core.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreDagError {
    pub kind: StoreDagErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl StoreDagError {
    pub fn new(kind: StoreDagErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }

    pub fn from_core(err: StoreDagCoreError, context: &str) -> Self {
        let kind = StoreDagErrorKind::from_core(err);
        Self::new(kind, format!("{context}: {err:?}"))
    }
}

impl fmt::Display for StoreDagError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for StoreDagError {}

/// Imported immutable store CAS dependency record (`64` bytes in `NDEP` v1 wire form).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreDepRecord {
    pub dep_artifact_blake3: [u8; 32],
    pub dep_abi_id: [u8; 32],
}

/// Sealed verified view of a single exported Store-Native CAS entry record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreCasEntryView {
    contract_id: [u8; 32],
    core_record: StoreCasEntryRecord,
}

impl StoreCasEntryView {
    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub const fn slot_index(&self) -> u32 {
        self.core_record.slot_index
    }

    pub const fn body_offset(&self) -> u32 {
        self.core_record.body_offset
    }

    pub const fn body_len(&self) -> u32 {
        self.core_record.body_len
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.core_record.stack_bound_bytes
    }

    pub const fn cap_mask(&self) -> u64 {
        self.core_record.cap_mask
    }

    pub const fn core_record(&self) -> StoreCasEntryRecord {
        self.core_record
    }
}

/// Sealed Store-Native `.npkg` v3 CAS DAG node (ZERO `.nsto` header, ZERO byte repacking).
///
/// Can ONLY be constructed from verified `.npkg` v3 containers via:
/// - [`StoreCasNode::from_npkg_v3_admitted`] (ISA-refinement admitted, `proof_admitted == true`)
/// - [`StoreCasNode::from_npkg_v3_integrity_admitted`] (integrity-only admitted, `proof_admitted == true`)
/// - [`StoreCasNode::from_npkg_v3_structural_unadmitted`] (offline graph check ONLY, `proof_admitted == false`)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreCasNode {
    isa: NpkgCoreIsaProfile,
    artifact_blake3: [u8; 32],
    code_blake3: [u8; 32],
    code_len: u64,
    proof_admitted: bool,
    deps: Vec<StoreDepRecord>,
    entries: Vec<StoreCasEntryView>,
}

impl StoreCasNode {
    pub const fn isa(&self) -> NpkgCoreIsaProfile {
        self.isa
    }

    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    pub const fn code_blake3(&self) -> [u8; 32] {
        self.code_blake3
    }

    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    pub const fn is_proof_admitted(&self) -> bool {
        self.proof_admitted
    }

    pub fn entry_count(&self) -> u32 {
        self.entries.len() as u32
    }

    pub fn dep_count(&self) -> u32 {
        self.deps.len() as u32
    }

    pub fn deps(&self) -> &[StoreDepRecord] {
        &self.deps
    }

    pub fn entries(&self) -> &[StoreCasEntryView] {
        &self.entries
    }

    /// Mints a proof-admitted [`StoreCasNode`] directly from a full ISA-refinement
    /// [`NpkgV3Admitted`] witness with ZERO byte repacking.
    pub fn from_npkg_v3_admitted(
        admitted: &NpkgV3Admitted<'_>,
        deps: Vec<StoreDepRecord>,
        cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        Self::from_structural_inner(admitted.view().structure(), true, deps, cap_masks)
    }

    /// Mints a proof-admitted [`StoreCasNode`] directly from an integrity-only
    /// [`NpkgV3IntegrityAdmitted`] witness with ZERO byte repacking.
    pub fn from_npkg_v3_integrity_admitted(
        admitted: &NpkgV3IntegrityAdmitted<'_>,
        deps: Vec<StoreDepRecord>,
        cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        Self::from_structural_inner(admitted.view().structure(), true, deps, cap_masks)
    }

    /// Mints an explicitly UNADMITTED structural [`StoreCasNode`] from `.npkg` v3 bytes
    /// for offline DAG graph validation ONLY (refused fail-closed before any W^X RX seal).
    /// Calls Verus [`validate_single_executable_container_magic`] first, mathematically
    /// rejecting retired `.nsto`, `.unpkg`, and legacy `.npkg` v1/v2 containers.
    pub fn from_npkg_v3_structural_unadmitted(
        npkg_bytes: &[u8],
        deps: Vec<StoreDepRecord>,
        cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        validate_single_executable_container_magic(npkg_bytes).map_err(|e| match e {
            NpkgV3CoreError::SecondaryContainerForbidden => StoreDagError::new(
                StoreDagErrorKind::SecondaryContainerForbidden,
                "secondary executable container format (e.g. retired .nsto / .unpkg / legacy v1/v2) is forbidden; supply .npkg v3 only",
            ),
            other => StoreDagError::new(
                StoreDagErrorKind::NpkgV3StructuralInvalid,
                format!("single-container magic check failed: {other:?}"),
            ),
        })?;
        let view = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
            StoreDagError::new(
                StoreDagErrorKind::NpkgV3StructuralInvalid,
                format!("structural .npkg v3 verification failed: {e}"),
            )
        })?;
        Self::from_structural_inner(&view, false, deps, cap_masks)
    }

    fn from_structural_inner(
        view: &NpkgV3StructuralView<'_>,
        proof_admitted: bool,
        deps: Vec<StoreDepRecord>,
        cap_masks: &[u64],
    ) -> Result<Self, StoreDagError> {
        if deps.len() > STORE_MAX_DEPS as usize {
            return Err(StoreDagError::new(
                StoreDagErrorKind::DepCountExceedsMax,
                format!("dep count {} exceeds max {STORE_MAX_DEPS}", deps.len()),
            ));
        }
        let proof_entries = view.proof_entries();
        if proof_entries.is_empty() {
            return Err(StoreDagError::new(
                StoreDagErrorKind::ZeroEntries,
                ".npkg v3 contains zero exported proof entries",
            ));
        }
        if proof_entries.len() > STORE_MAX_ENTRIES as usize {
            return Err(StoreDagError::new(
                StoreDagErrorKind::EntryCountExceedsMax,
                format!(
                    "entry count {} exceeds max {STORE_MAX_ENTRIES}",
                    proof_entries.len()
                ),
            ));
        }

        let exec_img = view.native_exec_image().map_err(|e| {
            StoreDagError::new(
                StoreDagErrorKind::NpkgV3StructuralInvalid,
                format!("extract host-native exec image from .npkg v3: {e}"),
            )
        })?;
        let code_len = exec_img.len() as u64;
        let min_tramp = (proof_entries.len() as u64).saturating_mul(STORE_TRAMPOLINE_STRIDE as u64);
        let effective_code_len = code_len.max(min_tramp);
        let isa = proof_entries[0].isa_profile();

        let mut entries = Vec::with_capacity(proof_entries.len());
        let mut core_entries = Vec::with_capacity(proof_entries.len());
        for (idx, pe) in proof_entries.iter().enumerate() {
            let cid = *pe.contract_id();
            let cap_mask = cap_masks.get(idx).copied().unwrap_or(0u64);
            let rx_len = u32::try_from(pe.rx_bytes().len()).map_err(|_| {
                StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "entry rx_bytes len overflow")
            })?;
            let rec = StoreCasEntryRecord {
                contract_id: contract_id_from_bytes(&cid),
                slot_index: idx as u32,
                body_offset: 0u32,
                body_len: rx_len,
                stack_bound_bytes: pe.stack_bound_bytes(),
                cap_mask,
            };
            core_entries.push(rec);
            entries.push(StoreCasEntryView {
                contract_id: cid,
                core_record: rec,
            });
        }
        validate_store_contract_ids_unique(&core_entries).map_err(|e| {
            StoreDagError::from_core(e, "Store-Native CAS entry contract_id uniqueness failed")
        })?;

        let ndep_wire = encode_ndep_table(&deps)?;
        let mut node_hasher = blake3::Hasher::new();
        node_hasher.update(b"noble-store-cas-node/v1\0");
        node_hasher.update(view.header_blake3());
        node_hasher.update(view.proof_table_blake3());
        node_hasher.update(&ndep_wire);
        let cas_node_blake3 = *node_hasher.finalize().as_bytes();

        let code_blake3 = compute_store_cas_code_blake3(exec_img.as_ref());
        Ok(Self {
            isa,
            artifact_blake3: cas_node_blake3,
            code_blake3,
            code_len: effective_code_len,
            proof_admitted,
            deps,
            entries,
        })
    }

    /// Constant-time check against optional artifact, code, and ISA pins.
    pub fn verify_pins(
        &self,
        expected_artifact: Option<&[u8; 32]>,
        expected_code: Option<&[u8; 32]>,
        expected_isa: Option<NpkgCoreIsaProfile>,
    ) -> Result<(), StoreDagError> {
        if let Some(exp_art) = expected_artifact {
            if !ct_root_eq(&self.artifact_blake3, exp_art) {
                return Err(StoreDagError::new(
                    StoreDagErrorKind::ArtifactPinMismatch,
                    "CAS node artifact BLAKE3 does not match consumer pin",
                ));
            }
        }
        if let Some(exp_code) = expected_code {
            if !ct_root_eq(&self.code_blake3, exp_code) {
                return Err(StoreDagError::new(
                    StoreDagErrorKind::CodePinMismatch,
                    "CAS node code BLAKE3 does not match consumer pin",
                ));
            }
        }
        if let Some(exp_isa) = expected_isa {
            if self.isa != exp_isa {
                return Err(StoreDagError::new(
                    StoreDagErrorKind::IsaPinMismatch,
                    format!(
                        "CAS node ISA {} does not match pinned ISA {}",
                        self.isa.as_str(),
                        exp_isa.as_str()
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Verus-backed single-executable-container wire-magic check (`NPKG\x03\x00\x00\x00` ONLY).
/// Mathematically rejects retired `.nsto`, `.unpkg`, and legacy `.npkg` v1/v2 containers with
/// [`StoreDagErrorKind::SecondaryContainerForbidden`] (`E_SECONDARY_CONTAINER_FORBIDDEN`).
pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> Result<(), StoreDagError> {
    validate_single_executable_container_magic(bytes).map_err(|e| match e {
        NpkgV3CoreError::SecondaryContainerForbidden => StoreDagError::new(
            StoreDagErrorKind::SecondaryContainerForbidden,
            "secondary executable container format (e.g. retired .nsto / .unpkg / legacy v1/v2) is forbidden; supply .npkg v3 only",
        ),
        other => StoreDagError::new(
            StoreDagErrorKind::NpkgV3StructuralInvalid,
            format!("single-container magic check failed: {other:?}"),
        ),
    })
}

/// Computes the domain-separated BLAKE3-256 digest of a Store-Native CAS node's raw executable bytes.
pub fn compute_store_cas_code_blake3(code_bytes: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(STORE_CAS_CODE_DIGEST_DOMAIN);
    hasher.update(code_bytes);
    *hasher.finalize().as_bytes()
}

/// Encodes `deps` into canonical Verus-verified `NDEP\x01\x00\x00\x00` wire bytes (`16 + 64 * N` bytes).
pub fn encode_ndep_table(deps: &[StoreDepRecord]) -> Result<Vec<u8>, StoreDagError> {
    if deps.len() > STORE_MAX_DEPS as usize {
        return Err(StoreDagError::new(
            StoreDagErrorKind::DepCountExceedsMax,
            format!("NDEP dep count {} exceeds max {STORE_MAX_DEPS}", deps.len()),
        ));
    }
    let total = (NPKG_DEP_TABLE_HEADER_BYTES as usize)
        .checked_add(deps.len().saturating_mul(STORE_DEP_RECORD_BYTES))
        .ok_or_else(|| {
            StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "NDEP table size overflow")
        })?;
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&NPKG_DEP_TABLE_MAGIC);
    out.extend_from_slice(&(deps.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    for d in deps {
        out.extend_from_slice(&d.dep_artifact_blake3);
        out.extend_from_slice(&d.dep_abi_id);
    }
    Ok(out)
}

/// Decodes and Verus-verifies an `NDEP\x01\x00\x00\x00` dependency table (`zero trailing bytes`).
pub fn decode_ndep_table(bytes: &[u8]) -> Result<Vec<StoreDepRecord>, StoreDagError> {
    let hdr = parse_npkg_v3_dep_table_header(bytes).map_err(|e| {
        StoreDagError::new(
            StoreDagErrorKind::DepTableInvalid,
            format!("NDEP header validation failed: {e:?}"),
        )
    })?;
    let mut deps = Vec::with_capacity(hdr.dep_count as usize);
    for i in 0..(hdr.dep_count as usize) {
        let off = (NPKG_DEP_TABLE_HEADER_BYTES as usize) + i * STORE_DEP_RECORD_BYTES;
        let rec = parse_store_dep_record(bytes, off).map_err(|e| {
            StoreDagError::new(
                StoreDagErrorKind::DepTableInvalid,
                format!("NDEP record {i} parse failed: {e:?}"),
            )
        })?;
        deps.push(StoreDepRecord {
            dep_artifact_blake3: contract_id_to_bytes(rec.dep_artifact_blake3),
            dep_abi_id: contract_id_to_bytes(rec.dep_abi_id),
        });
    }
    Ok(deps)
}

fn contract_id_from_bytes(bytes: &[u8; 32]) -> ContractId256 {
    let w0 = u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]);
    let w1 = u64::from_le_bytes([
        bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
    ]);
    let w2 = u64::from_le_bytes([
        bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
    ]);
    let w3 = u64::from_le_bytes([
        bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
    ]);
    ContractId256 { w0, w1, w2, w3 }
}

fn contract_id_to_bytes(cid: ContractId256) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&cid.w0.to_le_bytes());
    out[8..16].copy_from_slice(&cid.w1.to_le_bytes());
    out[16..24].copy_from_slice(&cid.w2.to_le_bytes());
    out[24..32].copy_from_slice(&cid.w3.to_le_bytes());
    out
}

/// Verus-backed hot-swap non-self-eviction check (`[P3-14]`).
pub fn check_hotswap_deps_survive(
    slot_idx: usize,
    old_artifact_blake3: &[u8; 32],
    new_artifact_blake3: &[u8; 32],
    new_deps: &[StoreDepRecord],
    table_artifact_blake3s: &[[u8; 32]],
) -> Result<(), StoreDepCoreError> {
    let old_key = contract_id_from_bytes(old_artifact_blake3);
    let new_key = contract_id_from_bytes(new_artifact_blake3);
    let dep_keys: Vec<ContractId256> = new_deps
        .iter()
        .map(|d| contract_id_from_bytes(&d.dep_artifact_blake3))
        .collect();
    let slot_keys: Vec<ContractId256> = table_artifact_blake3s
        .iter()
        .map(contract_id_from_bytes)
        .collect();
    check_hotswap_dep_not_evicted(slot_idx, old_key, new_key, &dep_keys, &slot_keys)
}

/// Verus-backed monotone hot-swap subsumption (`c_new ⊑ c_old`) between two [`StoreCasNode`]s.
pub fn check_cas_node_hotswap_subsumption(
    new_node: &StoreCasNode,
    old_node: &StoreCasNode,
) -> Result<(), StoreDagError> {
    if new_node.isa() != old_node.isa() {
        return Err(StoreDagError::new(
            StoreDagErrorKind::HotswapIsaMismatch,
            format!(
                "cannot hot-swap {} CAS node into {} slot",
                new_node.isa().as_str(),
                old_node.isa().as_str()
            ),
        ));
    }
    let old_core: Vec<StoreCasEntryRecord> = old_node
        .entries()
        .iter()
        .map(StoreCasEntryView::core_record)
        .collect();
    let new_core: Vec<StoreCasEntryRecord> = new_node
        .entries()
        .iter()
        .map(StoreCasEntryView::core_record)
        .collect();
    check_store_hotswap_subsumption(&new_core, &old_core)
        .map_err(|e| StoreDagError::from_core(e, "CAS hot-swap subsumption c_new <= c_old failed"))
}

/// Active immutable Store-Native CAS node slot inside [`ArtifactBaseTableCore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseTableSlot {
    dep_idx: usize,
    base_addr: u64,
    generation: u64,
    node: StoreCasNode,
    region: StoreBaseRegion,
}

impl BaseTableSlot {
    pub const fn dep_idx(&self) -> usize {
        self.dep_idx
    }

    pub const fn base_addr(&self) -> u64 {
        self.base_addr
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn node(&self) -> &StoreCasNode {
        &self.node
    }

    pub const fn region(&self) -> StoreBaseRegion {
        self.region
    }
}

/// Pure `#![no_std]` `O(artifacts)` base-pointer table (`<= 64` W^X RX Store-Native CAS slots)
/// supporting atomic zero-rebuild hot-swap under Verus-verified `c_new ⊑ c_old` subsumption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArtifactBaseTableCore {
    slots: Vec<BaseTableSlot>,
}

impl Default for ArtifactBaseTableCore {
    fn default() -> Self {
        Self::new()
    }
}

impl ArtifactBaseTableCore {
    pub fn new() -> Self {
        Self { slots: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub fn slot(&self, dep_idx: usize) -> Option<&BaseTableSlot> {
        self.slots.get(dep_idx)
    }

    pub fn slots(&self) -> &[BaseTableSlot] {
        &self.slots
    }

    /// Registers a verified [`StoreCasNode`] at 4 KiB-aligned `base_addr`, enforcing
    /// pairwise W^X disjointness via Verus-verified [`validate_base_table_disjoint_wx`].
    pub fn register_node(
        &mut self,
        base_addr: u64,
        node: StoreCasNode,
    ) -> Result<usize, StoreDagError> {
        let candidate = StoreBaseRegion {
            base_addr,
            code_len: node.code_len(),
            entry_count: node.entry_count(),
        };
        let mut regions = Vec::with_capacity(self.slots.len() + 1);
        for s in &self.slots {
            regions.push(s.region);
        }
        regions.push(candidate);
        validate_base_table_disjoint_wx(&regions)
            .map_err(|e| StoreDagError::from_core(e, "base table W^X disjointness failed"))?;

        let dep_idx = self.slots.len();
        self.slots.push(BaseTableSlot {
            dep_idx,
            base_addr,
            generation: 1u64,
            node,
            region: candidate,
        });
        Ok(dep_idx)
    }

    /// Resolves `(dep_idx, slot_idx)` to the exact 8-byte W^X slot address
    /// `base[dep_idx] + slot_idx * 8` via Verus-verified [`resolve_base_table_slot_addr`].
    pub fn resolve_slot_address(&self, dep_idx: usize, slot_idx: u32) -> Result<u64, StoreDagError> {
        let mut regions = Vec::with_capacity(self.slots.len());
        for s in &self.slots {
            regions.push(s.region);
        }
        resolve_base_table_slot_addr(&regions, dep_idx, slot_idx)
            .map_err(|e| StoreDagError::from_core(e, "base table slot address resolution failed"))
    }

    /// Atomically replaces `base[dep_idx]` with `(new_base_addr, new_node)` under Verus-verified
    /// monotone subsumption `c_new ⊑ c_old` and pairwise 4 KiB W^X non-aliasing.
    pub fn hot_swap_node(
        &mut self,
        dep_idx: usize,
        new_base_addr: u64,
        new_node: StoreCasNode,
    ) -> Result<u64, StoreDagError> {
        let old_slot = self.slots.get(dep_idx).ok_or_else(|| {
            StoreDagError::new(
                StoreDagErrorKind::InvalidBaseSlotIndex,
                format!("dep_idx {dep_idx} out of bounds for {} slots", self.slots.len()),
            )
        })?;
        check_cas_node_hotswap_subsumption(&new_node, &old_slot.node)?;
        let next_gen = old_slot.generation.checked_add(1u64).ok_or_else(|| {
            StoreDagError::new(StoreDagErrorKind::LayoutOverflow, "slot generation overflow")
        })?;

        let new_region = StoreBaseRegion {
            base_addr: new_base_addr,
            code_len: new_node.code_len(),
            entry_count: new_node.entry_count(),
        };

        let mut transition_regions = Vec::with_capacity(self.slots.len());
        for (i, s) in self.slots.iter().enumerate() {
            if i != dep_idx {
                transition_regions.push(s.region);
            }
        }
        transition_regions.push(new_region);
        validate_base_table_disjoint_wx(&transition_regions)
            .map_err(|e| StoreDagError::from_core(e, "hot-swap post-state W^X disjointness failed"))?;
        validate_base_table_disjoint_wx(&[old_slot.region, new_region]).map_err(|e| {
            StoreDagError::from_core(e, "hot-swap retiring/staged W^X non-aliasing failed")
        })?;

        let slot_mut = self.slots.get_mut(dep_idx).ok_or_else(|| {
            StoreDagError::new(StoreDagErrorKind::InvalidBaseSlotIndex, "dep_idx vanished")
        })?;
        *slot_mut = BaseTableSlot {
            dep_idx,
            base_addr: new_base_addr,
            generation: next_gen,
            node: new_node,
            region: new_region,
        };
        Ok(next_gen)
    }

    /// Computes a deterministic domain-separated BLAKE3 digest binding every active
    /// base pointer, length, ISA, generation, and artifact/code hash in the table.
    pub fn table_blake3(&self) -> [u8; 32] {
        let mut hasher = blake3::Hasher::new();
        hasher.update(STORE_TABLE_DIGEST_DOMAIN);
        hasher.update(&(self.slots.len() as u32).to_le_bytes());
        for slot in &self.slots {
            let BaseTableSlot {
                dep_idx,
                base_addr,
                generation,
                node,
                region,
            } = slot;
            hasher.update(&(*dep_idx as u32).to_le_bytes());
            hasher.update(&base_addr.to_le_bytes());
            hasher.update(&region.code_len.to_le_bytes());
            hasher.update(&region.entry_count.to_le_bytes());
            hasher.update(&node.isa().wire_id().to_le_bytes());
            hasher.update(&generation.to_le_bytes());
            hasher.update(&node.artifact_blake3());
            hasher.update(&node.code_blake3());
        }
        *hasher.finalize().as_bytes()
    }
}

mod subtype_hotswap;
