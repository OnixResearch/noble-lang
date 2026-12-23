#![forbid(unsafe_code)]
//! Hosted `NSTO` v1 Store-Linked Artifact Verifier (`noble-store-core`).
//!
//! Delegates 100% of `NSTO` v1 header, layout, zero-padding, entry-table,
//! unique-`contract_id`, 8-byte W^X trampoline, bounded (`<= 15 B`) trap/NOP code-gap,
//! BLAKE3 digest pinning, and monotone hot-swap contract subsumption (`c_new ⊑ c_old`)
//! validation directly to the Verus-verified `#![no_std]` core in
//! `noble_verify_core::store_linked` and `noble_pcc_elf_core::store_link_core`.
//!
//! Honest verification labels:
//! - `status = "authenticated_store_linked_code"`
//! - `authenticated = true`, `admitted = false`, `verified = false`,
//!   `independent_kernel_verified = false`, `unverified_text_bytes = 0`, `wx_clean = true`.

use std::collections::{BTreeMap, BTreeSet};

use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::store_linked::{
    check_nsto_hotswap_subsumption, validate_nsto_dep_graph_acyclic, NstoEntryRecord,
    NSTO_CODE_ALIGN as CORE_CODE_ALIGN,
    NSTO_DEP_RECORD_BYTES, NSTO_ENTRY_RECORD_BYTES, NSTO_HEADER_BYTES,
    NSTO_ISA_AARCH64_NEON, NSTO_ISA_X86_64_BASELINE, NSTO_MAGIC as CORE_NSTO_MAGIC,
    NSTO_MAX_DEPS as CORE_MAX_DEPS, NSTO_MAX_ENTRIES as CORE_MAX_ENTRIES, NSTO_MAX_GAP_BYTES,
    NSTO_TRAMPOLINE_STRIDE as CORE_TRAMPOLINE_STRIDE, NSTO_VERSION as CORE_NSTO_VERSION,
};
use noble_verify_core::pqc_lms::ct_root_eq;
use noble_verify_core::store_linked::{
    compute_nsto_artifact_blake3 as core_compute_artifact_blake3,
    compute_nsto_code_blake3 as core_compute_code_blake3, parse_and_verify_nsto,
    parse_and_verify_nsto_with_pins, NstoArtifact, NstoError, NstoErrorKind,
    NstoIsa as CoreNstoIsa, NSTO_CODE_DIGEST_DOMAIN as CORE_CODE_DIGEST_DOMAIN,
    NSTO_MAX_FILE_BYTES as CORE_MAX_FILE_BYTES,
};
use serde::Serialize;

/// Deterministic error produced by hosted `NSTO` v1 witness verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoWitnessError {
    pub code: &'static str,
    pub message: String,
}

impl std::fmt::Display for NstoWitnessError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for NstoWitnessError {}

fn werr(code: &'static str, message: impl Into<String>) -> NstoWitnessError {
    NstoWitnessError {
        code,
        message: message.into(),
    }
}

pub const NSTO_MAGIC: [u8; 8] = CORE_NSTO_MAGIC;
pub const NSTO_VERSION: u32 = CORE_NSTO_VERSION;
pub const NSTO_HEADER_SIZE: usize = NSTO_HEADER_BYTES;
pub const NSTO_DEP_RECORD_SIZE: usize = NSTO_DEP_RECORD_BYTES;
pub const NSTO_ENTRY_RECORD_SIZE: usize = NSTO_ENTRY_RECORD_BYTES;
pub const NSTO_TRAMPOLINE_STRIDE: u32 = CORE_TRAMPOLINE_STRIDE;
pub const NSTO_CODE_ALIGN: usize = CORE_CODE_ALIGN as usize;
pub const NSTO_MAX_ENTRIES: u32 = CORE_MAX_ENTRIES;
pub const NSTO_MAX_DEPS: u32 = CORE_MAX_DEPS;
pub const NSTO_MAX_CODE_GAP_BYTES: usize = NSTO_MAX_GAP_BYTES as usize;
pub const NSTO_MAX_FILE_BYTES: usize = CORE_MAX_FILE_BYTES as usize;

pub const NSTO_ISA_WIRE_X86_64_BASELINE: u32 = NSTO_ISA_X86_64_BASELINE;
pub const NSTO_ISA_WIRE_AARCH64_NEON: u32 = NSTO_ISA_AARCH64_NEON;

pub const NSTO_CODE_DIGEST_DOMAIN: &[u8] = CORE_CODE_DIGEST_DOMAIN;
pub const NSTO_WITNESS_SCHEMA: &str = "noble-witness-check-nsto/v1";
pub const NSTO_AUTHENTICATED_STATUS: &str = "authenticated_store_linked_code";
pub const NSTO_STRUCTURALLY_VERIFIED_UNPINNED_STATUS: &str = "structurally_verified_unpinned";
pub const NSTO_HOTSWAP_STATUS: &str = "hotswap_subsumption_verified";

const _: () = assert!(NSTO_HEADER_SIZE == 48);
const _: () = assert!(NSTO_DEP_RECORD_SIZE == 64);
const _: () = assert!(NSTO_ENTRY_RECORD_SIZE == 64);
const _: () = assert!(NSTO_TRAMPOLINE_STRIDE == 8);
const _: () = assert!(NSTO_CODE_ALIGN == 16);
const _: () = assert!(NSTO_MAX_ENTRIES == 4096);
const _: () = assert!(NSTO_MAX_DEPS == 64);
const _: () = assert!(NSTO_MAX_CODE_GAP_BYTES == 15);
const _: () = assert!(NSTO_MAX_FILE_BYTES == 64 * 1024 * 1024);

/// Closed ISA enumeration for canonical `NSTO` v1 store-linked artifacts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum NstoIsa {
    X86_64Baseline,
    Aarch64Neon,
}

impl NstoIsa {
    pub fn from_wire_id(wire_id: u32) -> Result<Self, NstoWitnessError> {
        match CoreNstoIsa::from_wire_id(wire_id) {
            Some(core_isa) => Ok(Self::from_core(core_isa)),
            None => Err(werr(
                NstoErrorKind::UnsupportedIsa.code(),
                format!("unsupported NSTO isa_wire_id `{wire_id}` (expected 3 or 4)"),
            )),
        }
    }

    pub const fn from_core(core_isa: CoreNstoIsa) -> Self {
        match core_isa {
            CoreNstoIsa::X86_64Baseline => Self::X86_64Baseline,
            CoreNstoIsa::Aarch64Neon => Self::Aarch64Neon,
        }
    }

    pub const fn to_core(self) -> CoreNstoIsa {
        match self {
            Self::X86_64Baseline => CoreNstoIsa::X86_64Baseline,
            Self::Aarch64Neon => CoreNstoIsa::Aarch64Neon,
        }
    }

    pub const fn wire_id(self) -> u32 {
        self.to_core().wire_id()
    }

    pub const fn label(self) -> &'static str {
        self.to_core().label()
    }
}

/// Exhaustive deterministic mapping from Verus-backed `NstoErrorKind` to canonical `E_NSTO_*` code.
const fn map_nsto_error_kind(kind: NstoErrorKind) -> &'static str {
    match kind {
        NstoErrorKind::TruncatedHeader => "E_NSTO_TRUNCATED_HEADER",
        NstoErrorKind::BadMagic => "E_NSTO_BAD_MAGIC",
        NstoErrorKind::UnsupportedVersion => "E_NSTO_UNSUPPORTED_VERSION",
        NstoErrorKind::NonZeroFlags => "E_NSTO_NONZERO_FLAGS",
        NstoErrorKind::UnsupportedIsa => "E_NSTO_UNSUPPORTED_ISA",
        NstoErrorKind::ZeroEntries => "E_NSTO_ZERO_ENTRIES",
        NstoErrorKind::EntryCountExceedsMax => "E_NSTO_ENTRY_COUNT_EXCEEDS_MAX",
        NstoErrorKind::DepCountExceedsMax => "E_NSTO_DEP_COUNT_EXCEEDS_MAX",
        NstoErrorKind::BadTrampolineStride => "E_NSTO_BAD_TRAMPOLINE_STRIDE",
        NstoErrorKind::LayoutOverflow => "E_NSTO_LAYOUT_OVERFLOW",
        NstoErrorKind::CodeOffsetMismatch => "E_NSTO_CODE_OFFSET_MISMATCH",
        NstoErrorKind::CodeTooShortForTrampolines => "E_NSTO_CODE_TOO_SHORT",
        NstoErrorKind::TotalLenMismatch => "E_NSTO_TOTAL_LEN_MISMATCH",
        NstoErrorKind::FileTooLarge => "E_NSTO_FILE_TOO_LARGE",
        NstoErrorKind::BadCodeAlignment => "E_NSTO_BAD_CODE_ALIGNMENT",
        NstoErrorKind::NonZeroPaddingByte => "E_NSTO_NONZERO_PADDING",
        NstoErrorKind::EntryOutOfBounds => "E_NSTO_ENTRY_OOB",
        NstoErrorKind::SlotIndexMismatch => "E_NSTO_SLOT_INDEX_MISMATCH",
        NstoErrorKind::BodyBeforeTrampolines => "E_NSTO_BODY_BEFORE_TRAMPOLINES",
        NstoErrorKind::EmptyBody => "E_NSTO_EMPTY_BODY",
        NstoErrorKind::BodyOutOfBounds => "E_NSTO_BODY_OOB",
        NstoErrorKind::BodyOrderOrOverlap => "E_NSTO_BODY_OVERLAP",
        NstoErrorKind::BodyGapExceedsMax => "E_NSTO_GAP_EXCEEDS_MAX",
        NstoErrorKind::NonZeroEntryReserved => "E_NSTO_NONZERO_ENTRY_RESERVED",
        NstoErrorKind::BadBodyAlignment => "E_NSTO_BAD_BODY_ALIGNMENT",
        NstoErrorKind::DuplicateContractId => "E_NSTO_DUPLICATE_CONTRACT_ID",
        NstoErrorKind::TrampolineOutOfBounds => "E_NSTO_TRAMPOLINE_OOB",
        NstoErrorKind::BadTrampolineOpcode => "E_NSTO_BAD_TRAMPOLINE_OPCODE",
        NstoErrorKind::TrampolineTargetMismatch => "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
        NstoErrorKind::BadTrampolinePadding => "E_NSTO_BAD_TRAMPOLINE_PADDING",
        NstoErrorKind::TrampolineDisplacementOverflow => "E_NSTO_TRAMPOLINE_DISP_OVERFLOW",
        NstoErrorKind::UnverifiedGapByte => "E_NSTO_UNVERIFIED_GAP_BYTE",
        NstoErrorKind::BaseTableExceedsMax => "E_NSTO_BASE_TABLE_FULL",
        NstoErrorKind::NullOrEmptyBaseRegion => "E_NSTO_NULL_OR_EMPTY_BASE",
        NstoErrorKind::UnalignedBaseAddress => "E_NSTO_UNALIGNED_BASE",
        NstoErrorKind::BaseRegionOverflow => "E_NSTO_BASE_OVERFLOW",
        NstoErrorKind::BaseRegionsOverlap => "E_NSTO_BASE_OVERLAP",
        NstoErrorKind::InvalidBaseSlotIndex => "E_NSTO_INVALID_BASE_SLOT",
        NstoErrorKind::InvalidEntrySlotIndex => "E_NSTO_INVALID_ENTRY_SLOT",
        NstoErrorKind::SlotAddressOverflow => "E_NSTO_SLOT_ADDR_OVERFLOW",
        NstoErrorKind::HotswapEntryCountShrank => "E_NSTO_HOTSWAP_ENTRY_COUNT_SHRANK",
        NstoErrorKind::HotswapContractMismatch => "E_NSTO_HOTSWAP_CONTRACT_MISMATCH",
        NstoErrorKind::HotswapCapEscalation => "E_NSTO_HOTSWAP_CAP_ESCALATION",
        NstoErrorKind::HotswapStackWidened => "E_NSTO_HOTSWAP_STACK_WIDENED",
        NstoErrorKind::HotswapIsaMismatch => "E_NSTO_HOTSWAP_ISA_MISMATCH",
        NstoErrorKind::ArtifactPinMismatch => "E_NSTO_ARTIFACT_PIN_MISMATCH",
        NstoErrorKind::CodePinMismatch => "E_NSTO_CODE_PIN_MISMATCH",
        NstoErrorKind::IsaPinMismatch => "E_NSTO_ISA_PIN_MISMATCH",
        NstoErrorKind::BuildInvalid => "E_NSTO_BUILD_INVALID",
    }
}

fn map_nsto_error(err: NstoError) -> NstoWitnessError {
    let NstoError {
        kind,
        code: _,
        message,
    } = err;
    werr(map_nsto_error_kind(kind), message)
}

/// Verified dependency record inside an `NSTO` v1 artifact (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoDep {
    #[serde(skip)]
    dep_artifact_blake3_raw: [u8; 32],
    #[serde(skip)]
    dep_abi_id_raw: [u8; 32],
    dep_artifact_blake3: String,
    dep_abi_id: String,
}

impl VerifiedNstoDep {
    pub const fn dep_artifact_blake3_bytes(&self) -> &[u8; 32] {
        &self.dep_artifact_blake3_raw
    }

    pub const fn dep_abi_id_bytes(&self) -> &[u8; 32] {
        &self.dep_abi_id_raw
    }

    pub fn dep_artifact_blake3(&self) -> &str {
        &self.dep_artifact_blake3
    }

    pub fn dep_abi_id(&self) -> &str {
        &self.dep_abi_id
    }
}

/// Verified entry record inside an `NSTO` v1 artifact (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoEntry {
    #[serde(skip)]
    contract_id_raw: [u8; 32],
    #[serde(skip)]
    core_record: NstoEntryRecord,
    contract_id: String,
    slot_index: u32,
    trampoline_offset: u32,
    body_offset: u32,
    body_len: u32,
    stack_bound_bytes: u32,
    cap_mask: u64,
}

impl VerifiedNstoEntry {
    pub const fn contract_id_bytes(&self) -> &[u8; 32] {
        &self.contract_id_raw
    }

    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }

    pub const fn slot_index(&self) -> u32 {
        self.slot_index
    }

    pub const fn trampoline_offset(&self) -> u32 {
        self.trampoline_offset
    }

    pub const fn body_offset(&self) -> u32 {
        self.body_offset
    }

    pub const fn body_len(&self) -> u32 {
        self.body_len
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.stack_bound_bytes
    }

    pub const fn cap_mask(&self) -> u64 {
        self.cap_mask
    }

    const fn core_record(&self) -> NstoEntryRecord {
        self.core_record
    }
}

/// Sealed `NSTO` v1 verification witness minted SOLELY by [`verify_nsto_bytes`],
/// [`verify_nsto_with_pins`], or [`verify_nsto_pinned`] (`Serialize` ONLY, ZERO `Deserialize`,
/// private fields).
///
/// Honest admission labels: structural + pin authentication never claims Lean proof replay,
/// so `admitted`, `verified`, and `independent_kernel_verified` are ALWAYS `false`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoArtifact {
    schema: &'static str,
    status: &'static str,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    wx_clean: bool,
    version: u32,
    isa: NstoIsa,
    isa_wire_id: u32,
    entry_count: u32,
    dep_count: u32,
    trampoline_stride: u32,
    code_offset: u64,
    code_len: u64,
    trampoline_bytes: u64,
    verified_body_bytes: u64,
    verified_padding_bytes: u64,
    #[serde(skip)]
    artifact_blake3_raw: [u8; 32],
    #[serde(skip)]
    code_blake3_raw: [u8; 32],
    artifact_blake3: String,
    code_blake3: String,
    deps: Vec<VerifiedNstoDep>,
    entries: Vec<VerifiedNstoEntry>,
}

impl VerifiedNstoArtifact {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    pub const fn status(&self) -> &'static str {
        self.status
    }

    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn verified(&self) -> bool {
        self.verified
    }

    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    pub const fn unverified_text_bytes(&self) -> u64 {
        self.unverified_text_bytes
    }

    pub const fn wx_clean(&self) -> bool {
        self.wx_clean
    }

    pub const fn version(&self) -> u32 {
        self.version
    }

    pub const fn isa(&self) -> NstoIsa {
        self.isa
    }

    pub const fn isa_wire_id(&self) -> u32 {
        self.isa_wire_id
    }

    pub const fn entry_count(&self) -> u32 {
        self.entry_count
    }

    pub const fn dep_count(&self) -> u32 {
        self.dep_count
    }

    pub const fn trampoline_stride(&self) -> u32 {
        self.trampoline_stride
    }

    pub const fn code_offset(&self) -> u64 {
        self.code_offset
    }

    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    pub const fn trampoline_bytes(&self) -> u64 {
        self.trampoline_bytes
    }

    pub const fn verified_body_bytes(&self) -> u64 {
        self.verified_body_bytes
    }

    pub const fn verified_padding_bytes(&self) -> u64 {
        self.verified_padding_bytes
    }

    pub const fn artifact_blake3_bytes(&self) -> &[u8; 32] {
        &self.artifact_blake3_raw
    }

    pub const fn code_blake3_bytes(&self) -> &[u8; 32] {
        &self.code_blake3_raw
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn code_blake3(&self) -> &str {
        &self.code_blake3
    }

    pub fn deps(&self) -> &[VerifiedNstoDep] {
        &self.deps
    }

    pub fn entries(&self) -> &[VerifiedNstoEntry] {
        &self.entries
    }
}

/// Consumer-supplied dependency pin for `O(artifacts)` closure verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoDepPin {
    pub dep_artifact_blake3: [u8; 32],
    pub dep_abi_id: [u8; 32],
}

/// Consumer-owned pin bundle authenticating an `NSTO` v1 artifact and its `O(artifacts)`
/// dependency closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoClosurePin {
    pub expected_artifact_blake3: [u8; 32],
    pub expected_code_blake3: Option<[u8; 32]>,
    pub expected_isa: Option<NstoIsa>,
    pub dep_pins: Vec<NstoDepPin>,
}

/// Sealed multi-artifact `O(artifacts)` closure witness (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoClosure {
    schema: &'static str,
    status: &'static str,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    independent_kernel_verified: bool,
    root: VerifiedNstoArtifact,
    resolved_dependencies: Vec<VerifiedNstoArtifact>,
}

impl VerifiedNstoClosure {
    pub const fn status(&self) -> &'static str {
        self.status
    }

    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn verified(&self) -> bool {
        self.verified
    }

    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    pub const fn root(&self) -> &VerifiedNstoArtifact {
        &self.root
    }

    pub fn resolved_dependencies(&self) -> &[VerifiedNstoArtifact] {
        &self.resolved_dependencies
    }
}

/// Sealed hot-swap subsumption witness (`c_new ⊑ c_old`) minted SOLELY by
/// [`verify_nsto_hotswap_subsumption`] (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoHotSwap {
    schema: &'static str,
    status: &'static str,
    isa: NstoIsa,
    old_artifact_blake3: String,
    new_artifact_blake3: String,
    preserved_slots: u32,
    added_slots: u32,
    shifted_body_offsets_count: u32,
}

impl VerifiedNstoHotSwap {
    pub const fn status(&self) -> &'static str {
        self.status
    }

    pub const fn isa(&self) -> NstoIsa {
        self.isa
    }

    pub fn old_artifact_blake3(&self) -> &str {
        &self.old_artifact_blake3
    }

    pub fn new_artifact_blake3(&self) -> &str {
        &self.new_artifact_blake3
    }

    pub const fn preserved_slots(&self) -> u32 {
        self.preserved_slots
    }

    pub const fn added_slots(&self) -> u32 {
        self.added_slots
    }

    pub const fn shifted_body_offsets_count(&self) -> u32 {
        self.shifted_body_offsets_count
    }
}

/// Compute whole-artifact BLAKE3 digest over complete `NSTO` v1 bytes (delegated to Verus core).
pub fn compute_nsto_artifact_blake3(nsto_bytes: &[u8]) -> [u8; 32] {
    core_compute_artifact_blake3(nsto_bytes)
}

/// Compute domain-separated BLAKE3 digest over the `NSTO` v1 RX code image (delegated to Verus core).
pub fn compute_nsto_code_blake3(rx_code: &[u8]) -> [u8; 32] {
    core_compute_code_blake3(rx_code)
}

fn artifact_from_verified_core(
    core: NstoArtifact,
    authenticated: bool,
) -> Result<VerifiedNstoArtifact, NstoWitnessError> {
    let isa = NstoIsa::from_core(core.isa());
    let trampoline_bytes = core.trampoline_end();
    let code_len = core.code_len();

    let mut deps = Vec::with_capacity(core.deps().len());
    for dep in core.deps() {
        let dep_artifact_blake3_raw = dep.dep_artifact_blake3;
        let dep_abi_id_raw = dep.dep_abi_id;
        deps.push(VerifiedNstoDep {
            dep_artifact_blake3: encode_hex(&dep_artifact_blake3_raw),
            dep_abi_id: encode_hex(&dep_abi_id_raw),
            dep_artifact_blake3_raw,
            dep_abi_id_raw,
        });
    }

    let mut entries = Vec::with_capacity(core.entries().len());
    let mut verified_body_bytes = 0u64;
    for entry in core.entries() {
        let contract_id_raw = entry.contract_id();
        let slot_index = entry.slot_index();
        let trampoline_offset = slot_index
            .checked_mul(NSTO_TRAMPOLINE_STRIDE)
            .ok_or_else(|| werr(NstoErrorKind::LayoutOverflow.code(), "trampoline_offset overflow"))?;
        verified_body_bytes = verified_body_bytes
            .checked_add(u64::from(entry.body_len()))
            .ok_or_else(|| werr(NstoErrorKind::LayoutOverflow.code(), "verified_body_bytes overflow"))?;
        entries.push(VerifiedNstoEntry {
            contract_id: encode_hex(&contract_id_raw),
            contract_id_raw,
            core_record: entry.core_record(),
            slot_index,
            trampoline_offset,
            body_offset: entry.body_offset(),
            body_len: entry.body_len(),
            stack_bound_bytes: entry.stack_bound_bytes(),
            cap_mask: entry.cap_mask(),
        });
    }

    let accounted_non_pad = trampoline_bytes
        .checked_add(verified_body_bytes)
        .ok_or_else(|| werr(NstoErrorKind::LayoutOverflow.code(), "RX byte accounting overflow"))?;
    let verified_padding_bytes = code_len.checked_sub(accounted_non_pad).ok_or_else(|| {
        werr(
            NstoErrorKind::LayoutOverflow.code(),
            "RX verified code accounting underflow",
        )
    })?;

    let artifact_blake3_raw = core.artifact_blake3();
    let code_blake3_raw = core.code_blake3();

    let status = if authenticated {
        NSTO_AUTHENTICATED_STATUS
    } else {
        NSTO_STRUCTURALLY_VERIFIED_UNPINNED_STATUS
    };

    Ok(VerifiedNstoArtifact {
        schema: NSTO_WITNESS_SCHEMA,
        status,
        authenticated,
        admitted: false,
        verified: false,
        independent_kernel_verified: false,
        unverified_text_bytes: core.unverified_code_bytes(),
        wx_clean: true,
        version: core.version(),
        isa,
        isa_wire_id: isa.wire_id(),
        entry_count: core.entry_count(),
        dep_count: core.dep_count(),
        trampoline_stride: core.trampoline_stride(),
        code_offset: core.code_offset(),
        code_len,
        trampoline_bytes,
        verified_body_bytes,
        verified_padding_bytes,
        artifact_blake3: encode_hex(&artifact_blake3_raw),
        code_blake3: encode_hex(&code_blake3_raw),
        artifact_blake3_raw,
        code_blake3_raw,
        deps,
        entries,
    })
}

/// Fail-closed structural verification of a complete `NSTO` v1 store-linked artifact in memory.
///
/// Unpinned structural verification sets `authenticated = false` and
/// `status = "structurally_verified_unpinned"`. Use [`verify_nsto_with_pins`] or
/// [`verify_nsto_pinned`] to authenticate against a consumer-owned BLAKE3 pin.
pub fn verify_nsto_bytes(nsto_bytes: &[u8]) -> Result<VerifiedNstoArtifact, NstoWitnessError> {
    let core = parse_and_verify_nsto(nsto_bytes).map_err(map_nsto_error)?;
    artifact_from_verified_core(core, false)
}

/// Fail-closed verification of a complete `NSTO` v1 artifact with optional constant-time
/// `artifact_blake3`, `code_blake3`, and wire ISA pins.
///
/// Sets `authenticated = expected_artifact_blake3.is_some() || expected_code_blake3.is_some()`.
/// Delegates 100% to Verus-backed
/// [`noble_verify_core::store_linked::parse_and_verify_nsto_with_pins`].
pub fn verify_nsto_with_pins(
    nsto_bytes: &[u8],
    expected_artifact_blake3: Option<&[u8; 32]>,
    expected_code_blake3: Option<&[u8; 32]>,
    expected_isa: Option<NstoIsa>,
) -> Result<VerifiedNstoArtifact, NstoWitnessError> {
    let core = parse_and_verify_nsto_with_pins(
        nsto_bytes,
        expected_artifact_blake3,
        expected_code_blake3,
        expected_isa.map(NstoIsa::wire_id),
    )
    .map_err(map_nsto_error)?;
    let authenticated = expected_artifact_blake3.is_some() || expected_code_blake3.is_some();
    artifact_from_verified_core(core, authenticated)
}

/// Fail-closed verification of an `NSTO` v1 artifact against a consumer-owned `O(artifacts)` pin
/// (`expected_artifact_blake3`, optional `code_blake3`/`isa`, and exact dependency closure pins).
pub fn verify_nsto_pinned(
    nsto_bytes: &[u8],
    pin: &NstoClosurePin,
) -> Result<VerifiedNstoArtifact, NstoWitnessError> {
    let NstoClosurePin {
        expected_artifact_blake3,
        expected_code_blake3,
        expected_isa,
        dep_pins,
    } = pin;

    let artifact = verify_nsto_with_pins(
        nsto_bytes,
        Some(expected_artifact_blake3),
        expected_code_blake3.as_ref(),
        *expected_isa,
    )?;

    if artifact.deps().len() != dep_pins.len() {
        return Err(werr(
            "E_NSTO_DEP_CLOSURE_LEN_MISMATCH",
            format!(
                "NSTO dependency count {} != pinned closure count {}",
                artifact.deps().len(),
                dep_pins.len()
            ),
        ));
    }

    for (idx, (actual_dep, expected_dep)) in artifact.deps().iter().zip(dep_pins.iter()).enumerate() {
        let NstoDepPin {
            dep_artifact_blake3,
            dep_abi_id,
        } = expected_dep;
        if !ct_root_eq(actual_dep.dep_artifact_blake3_bytes(), dep_artifact_blake3)
            || !ct_root_eq(actual_dep.dep_abi_id_bytes(), dep_abi_id)
        {
            return Err(werr(
                "E_NSTO_DEP_CLOSURE_MISMATCH",
                format!("NSTO dependency slot {idx} differs from consumer closure pin"),
            ));
        }
    }

    Ok(artifact)
}

/// Verify a root `NSTO` artifact AND every transitive dependency artifact in `O(artifacts)` time
/// with explicit cycle detection and visited-set deduplication.
pub fn verify_nsto_closure_graph(
    root_bytes: &[u8],
    root_pin: &NstoClosurePin,
    dep_artifacts: &BTreeMap<[u8; 32], &[u8]>,
) -> Result<VerifiedNstoClosure, NstoWitnessError> {
    const MAX_NSTO_CLOSURE_ARTIFACTS: usize = 4096;

    let root = verify_nsto_pinned(root_bytes, root_pin)?;
    let root_isa = root.isa();
    let root_hash = *root.artifact_blake3_bytes();

    let mut visiting: BTreeSet<[u8; 32]> = BTreeSet::new();
    let visited: BTreeSet<[u8; 32]> = BTreeSet::new();
    visiting.insert(root_hash);

    let resolved_dependencies: Vec<VerifiedNstoArtifact> = Vec::with_capacity(root.deps().len());

    struct ClosureWalkCtx<'a> {
        root_isa: NstoIsa,
        dep_artifacts: &'a BTreeMap<[u8; 32], &'a [u8]>,
        visiting: BTreeSet<[u8; 32]>,
        visited: BTreeSet<[u8; 32]>,
        resolved: Vec<VerifiedNstoArtifact>,
    }

    fn visit_dep(
        ctx: &mut ClosureWalkCtx<'_>,
        dep_hash: &[u8; 32],
        slot_label: &str,
    ) -> Result<(), NstoWitnessError> {
        if ctx.visiting.contains(dep_hash) {
            return Err(werr(
                "E_NSTO_DEP_CYCLE",
                format!(
                    "cyclic dependency detected at {slot_label} ({})",
                    encode_hex(dep_hash)
                ),
            ));
        }
        if ctx.visited.contains(dep_hash) {
            return Ok(());
        }
        if ctx.resolved.len() >= MAX_NSTO_CLOSURE_ARTIFACTS {
            return Err(werr(
                "E_NSTO_CLOSURE_TOO_LARGE",
                format!("NSTO transitive dependency closure exceeds {MAX_NSTO_CLOSURE_ARTIFACTS} artifacts"),
            ));
        }
        let dep_bytes = ctx.dep_artifacts.get(dep_hash).ok_or_else(|| {
            werr(
                "E_NSTO_MISSING_DEP_ARTIFACT",
                format!(
                    "missing dependency artifact bytes for {slot_label} ({})",
                    encode_hex(dep_hash)
                ),
            )
        })?;
        let actual_dep_hash = compute_nsto_artifact_blake3(dep_bytes);
        if !ct_root_eq(&actual_dep_hash, dep_hash) {
            return Err(werr(
                "E_NSTO_DEP_ARTIFACT_TAMPERED",
                format!(
                    "dependency {slot_label} bytes hash {} != pinned {}",
                    encode_hex(&actual_dep_hash),
                    encode_hex(dep_hash)
                ),
            ));
        }
        let verified_dep = verify_nsto_with_pins(dep_bytes, Some(dep_hash), None, None)?;
        if verified_dep.isa() != ctx.root_isa {
            return Err(werr(
                "E_NSTO_DEP_ISA_MISMATCH",
                format!(
                    "dependency {slot_label} ISA {} != root ISA {}",
                    verified_dep.isa().label(),
                    ctx.root_isa.label()
                ),
            ));
        }

        ctx.visiting.insert(*dep_hash);
        let child_hashes: Vec<[u8; 32]> = verified_dep
            .deps()
            .iter()
            .map(|d| *d.dep_artifact_blake3_bytes())
            .collect();
        for (child_idx, child_hash) in child_hashes.iter().enumerate() {
            let child_label = format!("{slot_label}->dep[{child_idx}]");
            visit_dep(ctx, child_hash, &child_label)?;
        }
        ctx.visiting.remove(dep_hash);
        ctx.visited.insert(*dep_hash);
        ctx.resolved.push(verified_dep);
        Ok(())
    }

    let mut ctx = ClosureWalkCtx { root_isa, dep_artifacts, visiting, visited, resolved: resolved_dependencies };
    for (idx, dep) in root.deps().iter().enumerate() {
        visit_dep(&mut ctx, dep.dep_artifact_blake3_bytes(), &format!("dep slot {idx}"))?;
    }
    let mut node_index: BTreeMap<[u8; 32], usize> = BTreeMap::from([(root_hash, 0usize)]);
    for art in &ctx.resolved { let n = node_index.len(); node_index.entry(*art.artifact_blake3_bytes()).or_insert(n); }
    let (mut edge_from, mut edge_to) = (Vec::new(), Vec::new());
    for art in core::iter::once(&root).chain(ctx.resolved.iter()) {
        if let Some(&u) = node_index.get(art.artifact_blake3_bytes()) {
            for dep in art.deps() {
                if let Some(&v) = node_index.get(dep.dep_artifact_blake3_bytes()) { edge_from.push(u); edge_to.push(v); }
            }
        }
    }
    let mut rank_buf = vec![0usize; node_index.len()];
    validate_nsto_dep_graph_acyclic(node_index.len(), &edge_from, &edge_to, &mut rank_buf)
        .map_err(|err| werr("E_NSTO_DEP_CYCLE", format!("Verus dependency graph acyclicity failed: {err:?}")))?;
    Ok(VerifiedNstoClosure {
        schema: NSTO_WITNESS_SCHEMA, status: NSTO_AUTHENTICATED_STATUS, authenticated: true,
        admitted: false, verified: false, independent_kernel_verified: false,
        root, resolved_dependencies: ctx.resolved,
    })
}

/// Verify hot-swap monotone contract subsumption (`c_new ⊑ c_old`) between two verified `NSTO` v1
/// artifacts, delegating directly to Verus-verified
/// [`noble_pcc_elf_core::store_link_core::check_nsto_hotswap_subsumption`].
pub fn verify_nsto_hotswap_subsumption(
    old: &VerifiedNstoArtifact,
    new: &VerifiedNstoArtifact,
) -> Result<VerifiedNstoHotSwap, NstoWitnessError> {
    if new.isa() != old.isa() {
        return Err(map_nsto_error(NstoError::new(
            NstoErrorKind::HotswapIsaMismatch,
            format!(
                "hot-swap ISA {} != existing ISA {}",
                new.isa().label(),
                old.isa().label()
            ),
        )));
    }

    let old_core: Vec<NstoEntryRecord> = old.entries().iter().map(VerifiedNstoEntry::core_record).collect();
    let new_core: Vec<NstoEntryRecord> = new.entries().iter().map(VerifiedNstoEntry::core_record).collect();
    check_nsto_hotswap_subsumption(&new_core, &old_core)
        .map_err(|e| map_nsto_error(NstoError::from_core(e, "NSTO hot-swap subsumption c_new <= c_old failed")))?;

    let mut shifted_body_offsets_count = 0u32;
    for (old_entry, new_entry) in old.entries().iter().zip(new.entries().iter()) {
        if new_entry.body_offset() != old_entry.body_offset() {
            shifted_body_offsets_count = shifted_body_offsets_count.saturating_add(1);
        }
    }

    let added_slots = new.entry_count().saturating_sub(old.entry_count());
    Ok(VerifiedNstoHotSwap {
        schema: NSTO_WITNESS_SCHEMA,
        status: NSTO_HOTSWAP_STATUS,
        isa: new.isa(),
        old_artifact_blake3: old.artifact_blake3().to_string(),
        new_artifact_blake3: new.artifact_blake3().to_string(),
        preserved_slots: old.entry_count(),
        added_slots,
        shifted_body_offsets_count,
    })
}
