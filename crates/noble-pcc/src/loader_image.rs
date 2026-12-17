#![forbid(unsafe_code)]
//! One Executable-Image Authority: `LoaderImage<StaticPvh | DynamicCarrier>`,
//! `RxRange`, `VerifiedLmsDossierApproval`, and sealed `ReplayedKernelClaim`.
//!
//! All executable byte ranges and LMS dossier approvals are derived strictly from immutable,
//! Verus-validated `LoaderImage` instances and constant-time SP 800-208 LMS verification.
//! None of `LoaderImage`, `RxRange`, `VerifiedLmsDossierApproval`, or `ReplayedKernelClaim`
//! implements `Deserialize` or `Default`.
//!
//! Option A R5 Static-PVH connected-NVMe/GPU admission (`AdmittedOsImage`, `AdmittedEntry`,
//! `VerifiedDossierApproval`, `VerifiedR5BootAudit`, `ProfileEntry`) lives in
//! `noble-pcc-legacy::r5_loader_admission`.

use std::fmt;
use std::fs;
use std::marker::PhantomData;
use std::path::Path;

use serde::Serialize;

use noble_pcc_elf_core::elf64_loader::{
    ELF64_PHENTSIZE, ElfCoreError, PF_R, PF_W, PF_X, PT_LOAD, PtLoadEntry, find_containing_pt_load,
    parse_elf64_header, read_u32_le, read_u64_le, validate_dynamic_carrier_header_and_pt_loads,
    validate_pt_load_geometry, validate_pvh_physical_placement, validate_static_pvh_phdr_and_shdr,
};
#[cfg(feature = "pvh-audit")]
use noble_pcc_core::pvh_pt_audit::{
    R5BootFacts, StaticPvhBootLayout, audit_r5_boot_image, audit_static_pvh_boot_image,
};

use crate::pqc_lms::{
    canonical_approval_signing_message, verify_lms_signature, LmsPublicKey, LmsSignature,
    VerifiedLmsSignature,
};
pub use crate::pqc_lms::{UntrustedLmsDossierApproval, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND};
use crate::release::check::decode_hex_32;

const REPLAYED_CLAIM_CERT_DOMAIN: &str = "noble-replayed-kernel-claim/v1";

pub const E_LOADER_ELF_HEADER: &str = "E_LOADER_ELF_HEADER";
pub const E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC: &str = "E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC";
pub const E_LOADER_PHDR_PARSE: &str = "E_LOADER_PHDR_PARSE";
pub const E_LOADER_PT_LOAD_GEOMETRY: &str = "E_LOADER_PT_LOAD_GEOMETRY";
pub const E_LOADER_PVH_PHYSICAL_PLACEMENT: &str = "E_LOADER_PVH_PHYSICAL_PLACEMENT";
pub const E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH: &str =
    "E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH";
pub const E_LOADER_EMPTY_RANGE: &str = "E_LOADER_EMPTY_RANGE";
pub const E_LOADER_RANGE_NOT_CONTAINED: &str = "E_LOADER_RANGE_NOT_CONTAINED";
pub const E_LOADER_RANGE_FLAGS_MISMATCH: &str = "E_LOADER_RANGE_FLAGS_MISMATCH";
pub const E_LOADER_NON_FILE_BACKED_RX: &str = "E_LOADER_NON_FILE_BACKED_RX";
pub const E_LOADER_IMAGE_MISMATCH: &str = "E_LOADER_IMAGE_MISMATCH";
pub const E_LOADER_R5_BOOT_AUDIT: &str = "E_LOADER_R5_BOOT_AUDIT";
pub const E_LOADER_INVALID_REPLAYED_CLAIM: &str = "E_LOADER_INVALID_REPLAYED_CLAIM";
pub const E_PROFILE_DOSSIER_APPROVAL_INVALID: &str = "E_PROFILE_DOSSIER_APPROVAL_INVALID";

pub const PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3: &str =
    "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6";
pub const PINNED_STEP2_COMPOSED_AUTH_NVME_SPEC_ID: &str =
    "1056f4185607c2153b1678696c593b5b1ef1a6e1b7e1f6933cf38296500df57f";
pub const PINNED_STEP2_COMPOSED_AUTH_NVME_CONTRACT_ID: &str =
    "02dfe41056c9411574be9513f6b04d2828e260b7de3959e789f0531e442e461a";
pub const PINNED_STEP2_COMPOSED_AUTH_NVME_ABI_ID: &str =
    "ba0e0ba3fb888d87f8fda49e87f4ddd02cf0522bdc310ea332f553ce03885b99";
pub const STEP2_COMPOSED_AUTH_NVME_LMS_APPROVAL_REL_PATH: &str =
    "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.lms-approval.json";
pub const PINNED_STEP2_COMPOSED_AUTH_NVME_LMS_PUBKEY_HEX: &str =
    "0000000f0000000cff65e9b9f0d64bcbea4ea481ddb079bbe11315b2ace3cdd20964f989c8d3a75a5ddeedd0f1c6b3e8be6f01ff2b893cf9";
pub const PINNED_STEP2_COMPOSED_AUTH_NVME_LMS_APPROVAL_BLAKE3: &str =
    "201c554ed04dcc54831b6148f39dd6af8bac47ca58c8de9a6549f6505f06272b";
/// Canonical schema tag for CNSA 2.0 LMS-signed detached spec dossier approvals.
pub const LMS_DOSSIER_APPROVAL_SCHEMA: &str = "noble-spec-dossier-lms-approval/v1";

/// Sealed, cryptographically verified CNSA 2.0 LMS detached dossier approval.
///
/// - Strictly PRIVATE fields; `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**).
/// - Minted SOLELY by [`verify_lms_signed_dossier_approval`] after constant-time 256-bit
///   SP 800-208 LMS Merkle root verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsDossierApproval {
    dossier_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    approved_by: String,
    approved_at_utc: String,
    signature_kind: String,
    lms_signature: VerifiedLmsSignature,
}

impl VerifiedLmsDossierApproval {
    pub fn dossier_blake3(&self) -> &str {
        &self.dossier_blake3
    }

    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }

    pub fn abi_id(&self) -> &str {
        &self.abi_id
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

    pub fn lms_signature(&self) -> &VerifiedLmsSignature {
        &self.lms_signature
    }

    /// Verify raw JSON bytes of `r5-composed-auth-nvme.v1.lms-approval.json` against compiled-in
    /// Step 2 dossier + SP 800-208 `LMS_SHAKE_M32_H5` public-key pins (strict duplicate-key JSON
    /// parsing + constant-time Merkle root verification; fails closed on any tamper).
    pub fn verify_step2_composed_nvme_lms_approval_bytes(
        raw_bytes: &[u8],
    ) -> Result<Self, LoaderImageError> {
        let raw_hash = *blake3::hash(raw_bytes).as_bytes();
        let pinned_hash = decode_hex_32(
            PINNED_STEP2_COMPOSED_AUTH_NVME_LMS_APPROVAL_BLAKE3,
            "lms_approval_blake3",
        )
        .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        if raw_hash != pinned_hash {
            return Err(LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!(
                    "LMS dossier approval BLAKE3 `{}` disagrees with compiled-in pin `{PINNED_STEP2_COMPOSED_AUTH_NVME_LMS_APPROVAL_BLAKE3}`",
                    blake3::Hash::from_bytes(raw_hash).to_hex()
                ),
            ));
        }
        let raw_str = std::str::from_utf8(raw_bytes).map_err(|e| {
            LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!("LMS dossier approval is not valid UTF-8: {e}"),
            )
        })?;
        let val = crate::strict_json::parse_strict_json_object(raw_str).map_err(|e| {
            LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!("strict JSON parse failed on LMS dossier approval: {e}"),
            )
        })?;
        let untrusted: UntrustedLmsDossierApproval = serde_json::from_value(val).map_err(|e| {
            LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!("malformed LMS dossier approval schema: {e}"),
            )
        })?;
        let pubkey = LmsPublicKey::from_hex(PINNED_STEP2_COMPOSED_AUTH_NVME_LMS_PUBKEY_HEX)
            .map_err(|e| LoaderImageError::new(e.code, e.message))?;
        let expected_dossier =
            decode_hex_32(PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3, "dossier_blake3")
                .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        let expected_spec = decode_hex_32(PINNED_STEP2_COMPOSED_AUTH_NVME_SPEC_ID, "spec_id")
            .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        let expected_contract =
            decode_hex_32(PINNED_STEP2_COMPOSED_AUTH_NVME_CONTRACT_ID, "contract_id")
                .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        let expected_abi = decode_hex_32(PINNED_STEP2_COMPOSED_AUTH_NVME_ABI_ID, "abi_id")
            .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        verify_lms_signed_dossier_approval(
            &untrusted,
            &pubkey,
            expected_dossier,
            expected_spec,
            expected_contract,
            expected_abi,
        )
    }

    /// Read and cryptographically verify `r5-composed-auth-nvme.v1.lms-approval.json` from disk.
    pub fn verify_step2_composed_nvme_lms_approval_path(
        path: &Path,
    ) -> Result<Self, LoaderImageError> {
        let bytes = fs::read(path).map_err(|e| {
            LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                format!(
                    "failed reading LMS dossier approval record `{}`: {e}",
                    path.display()
                ),
            )
        })?;
        Self::verify_step2_composed_nvme_lms_approval_bytes(&bytes)
    }
}

/// Verify an [`UntrustedLmsDossierApproval`] against a validated [`LmsPublicKey`] and
/// expected 4-layer dossier identity `(expected_dossier_blake3, expected_spec_id,
/// expected_contract_id, expected_abi_id)`.
///
/// Exhaustively destructures every field with ZERO `..` wildcards; fails closed on any
/// schema, `signature_kind`, digest, or cryptographic LMS mismatch.
pub fn verify_lms_signed_dossier_approval(
    approval: &UntrustedLmsDossierApproval,
    pubkey: &LmsPublicKey,
    expected_dossier_blake3: [u8; 32],
    expected_spec_id: [u8; 32],
    expected_contract_id: [u8; 32],
    expected_abi_id: [u8; 32],
) -> Result<VerifiedLmsDossierApproval, LoaderImageError> {
    let UntrustedLmsDossierApproval {
        ref schema,
        ref dossier_blake3,
        ref spec_id,
        ref contract_id,
        ref abi_id,
        ref approved_by,
        ref approved_at_utc,
        ref signature_kind,
        ref lms_signature_hex,
    } = *approval;

    if schema != LMS_DOSSIER_APPROVAL_SCHEMA {
        return Err(LoaderImageError::new(
            E_PROFILE_DOSSIER_APPROVAL_INVALID,
            format!(
                "unexpected LMS dossier approval schema `{schema}` (required `{LMS_DOSSIER_APPROVAL_SCHEMA}`)"
            ),
        ));
    }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND {
        return Err(LoaderImageError::new(
            E_PROFILE_DOSSIER_APPROVAL_INVALID,
            format!(
                "unexpected LMS dossier approval signature_kind `{signature_kind}` (required `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}`)"
            ),
        ));
    }
    if approved_by.trim().is_empty() || approved_at_utc.trim().is_empty() {
        return Err(LoaderImageError::new(
            E_PROFILE_DOSSIER_APPROVAL_INVALID,
            "LMS dossier approval requires non-empty approved_by and approved_at_utc",
        ));
    }

    let parsed_dossier = decode_hex_32(dossier_blake3, "dossier_blake3")
        .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
    let parsed_spec = decode_hex_32(spec_id, "spec_id")
        .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
    let parsed_contract = decode_hex_32(contract_id, "contract_id")
        .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
    let parsed_abi = decode_hex_32(abi_id, "abi_id")
        .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;

    if parsed_dossier != expected_dossier_blake3 {
        return Err(LoaderImageError::new(
            E_PROFILE_DOSSIER_APPROVAL_INVALID,
            format!(
                "LMS dossier approval dossier_blake3 `{dossier_blake3}` disagrees with expected `{}`",
                blake3::Hash::from_bytes(expected_dossier_blake3).to_hex()
            ),
        ));
    }
    if parsed_spec != expected_spec_id {
        return Err(LoaderImageError::new(
            E_PROFILE_DOSSIER_APPROVAL_INVALID,
            format!(
                "LMS dossier approval spec_id `{spec_id}` disagrees with expected `{}`",
                blake3::Hash::from_bytes(expected_spec_id).to_hex()
            ),
        ));
    }
    if parsed_contract != expected_contract_id {
        return Err(LoaderImageError::new(
            E_PROFILE_DOSSIER_APPROVAL_INVALID,
            format!(
                "LMS dossier approval contract_id `{contract_id}` disagrees with expected `{}`",
                blake3::Hash::from_bytes(expected_contract_id).to_hex()
            ),
        ));
    }
    if parsed_abi != expected_abi_id {
        return Err(LoaderImageError::new(
            E_PROFILE_DOSSIER_APPROVAL_INVALID,
            format!(
                "LMS dossier approval abi_id `{abi_id}` disagrees with expected `{}`",
                blake3::Hash::from_bytes(expected_abi_id).to_hex()
            ),
        ));
    }

    let sig = LmsSignature::from_hex(lms_signature_hex)
        .map_err(|e| LoaderImageError::new(e.code, e.message))?;
    let signing_msg = canonical_approval_signing_message(
        &parsed_dossier,
        &parsed_spec,
        &parsed_contract,
        &parsed_abi,
        approved_by,
        approved_at_utc,
    )
    .map_err(|e| LoaderImageError::new(e.code, e.message))?;
    let verified_sig = verify_lms_signature(pubkey, &sig, &signing_msg)
        .map_err(|e| LoaderImageError::new(e.code, e.message))?;

    Ok(VerifiedLmsDossierApproval {
        dossier_blake3: blake3::Hash::from_bytes(parsed_dossier).to_hex().to_string(),
        spec_id: blake3::Hash::from_bytes(parsed_spec).to_hex().to_string(),
        contract_id: blake3::Hash::from_bytes(parsed_contract).to_hex().to_string(),
        abi_id: blake3::Hash::from_bytes(parsed_abi).to_hex().to_string(),
        approved_by: approved_by.clone(),
        approved_at_utc: approved_at_utc.clone(),
        signature_kind: signature_kind.clone(),
        lms_signature: verified_sig,
    })
}

/// Explicit physical memory address in guest/loader physical address space.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PhysAddr(pub u64);

/// Explicit virtual memory address in instruction/loader virtual address space.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VirtAddr(pub u64);

/// Explicit byte offset relative to a loaded image or segment base.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ImageOffset(pub u64);

/// Explicit byte offset inside the immutable ELF file byte slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FileOffset(pub u64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImageError {
    pub code: String,
    pub message: String,
}

impl LoaderImageError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
        }
    }
}

impl fmt::Display for LoaderImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for LoaderImageError {}

/// Phantom mode marker for a static bare-metal PVH ELF64 image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticPvh;

/// Phantom mode marker for a dynamic-carrier ELF64 image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynamicCarrier;

/// Immutable, Verus-validated executable ELF64 image parameterized by loader mode.
///
/// Intentionally does NOT implement `Deserialize` or `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImage<Mode> {
    bytes: Vec<u8>,
    image_blake3: [u8; 32],
    image_generation: u64,
    pt_loads: Vec<PtLoadEntry>,
    _mode: PhantomData<Mode>,
}

/// Private-constructor handle binding a verified, file-backed, W^X-compliant RX byte
/// range to a specific immutable [`LoaderImage`] instance and generation.
///
/// Intentionally does NOT implement `Deserialize` or `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RxRange {
    image_blake3: [u8; 32],
    image_generation: u64,
    vaddr: u64,
    file_offset: u64,
    len: u64,
    range_blake3: [u8; 32],
}

impl RxRange {
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn vaddr(&self) -> u64 {
        self.vaddr
    }

    pub fn virt_addr(&self) -> VirtAddr {
        VirtAddr(self.vaddr)
    }

    pub fn file_offset(&self) -> u64 {
        self.file_offset
    }

    pub fn file_off(&self) -> FileOffset {
        FileOffset(self.file_offset)
    }

    pub fn len(&self) -> u64 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn range_blake3(&self) -> [u8; 32] {
        self.range_blake3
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

impl ReplayedKernelClaim {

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

fn map_elf_validation_error(err: ElfCoreError) -> LoaderImageError {
    let code = match err {
        ElfCoreError::StaticPvhRequiresEtExec => E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC,
        ElfCoreError::ForbiddenDynamicPhdr | ElfCoreError::ForbiddenRelocOrDynamicShdr => {
            E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH
        }
        ElfCoreError::ExecutableGnuStack | ElfCoreError::SegmentPageCongruenceViolation => {
            E_LOADER_PT_LOAD_GEOMETRY
        }
        ElfCoreError::PhdrTableOutOfBounds => E_LOADER_PHDR_PARSE,
        ElfCoreError::TruncatedHeader
        | ElfCoreError::BadMagic
        | ElfCoreError::BadClass
        | ElfCoreError::BadEndian
        | ElfCoreError::BadVersion
        | ElfCoreError::BadMachine
        | ElfCoreError::BadEhsize
        | ElfCoreError::BadPhentsize
        | ElfCoreError::ExtendedPhnum
        | ElfCoreError::BadElfType
        | ElfCoreError::ShdrTableOutOfBounds => E_LOADER_ELF_HEADER,
        ElfCoreError::SegmentFileszExceedsMemsz
        | ElfCoreError::SegmentFileOutOfBounds
        | ElfCoreError::SegmentVaddrOverflow
        | ElfCoreError::SegmentPaddrOverflow
        | ElfCoreError::SegmentWxViolation
        | ElfCoreError::SegmentUnsortedOrPageOverlap
        | ElfCoreError::PvhPaddrVaddrMismatch
        | ElfCoreError::PvhPhysicalOverlap
        | ElfCoreError::VaddrRangeOverflow
        | ElfCoreError::VaddrNotContained
        | ElfCoreError::SegmentFlagsMismatch => E_LOADER_PT_LOAD_GEOMETRY,
    };
    LoaderImageError::new(code, format!("Verus ELF64 validation failed: {err:?}"))
}

fn parse_phdrs(bytes: &[u8], forbid_dynamic: bool) -> Result<Vec<PtLoadEntry>, LoaderImageError> {
    let hdr = parse_elf64_header(bytes).map_err(|e| {
        LoaderImageError::new(E_LOADER_ELF_HEADER, format!("invalid ELF64 header: {e:?}"))
    })?;
    if forbid_dynamic {
        validate_static_pvh_phdr_and_shdr(bytes, &hdr).map_err(map_elf_validation_error)?;
    }
    let mut pt_loads = Vec::with_capacity(usize::from(hdr.e_phnum));
    for i in 0..usize::from(hdr.e_phnum) {
        let ph_off = (hdr.e_phoff as usize)
            .checked_add(i.saturating_mul(usize::from(ELF64_PHENTSIZE)))
            .ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "program header offset overflow"))?;
        let p_type = read_u32_le(bytes, ph_off)
            .ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_type in PHDR"))?;
        if !forbid_dynamic && p_type == 0x6474_e551 {
            let p_flags = read_u32_le(bytes, ph_off.saturating_add(4)).ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_flags in PT_GNU_STACK"))?;
            if (p_flags & PF_X) != 0 { return Err(LoaderImageError::new(E_LOADER_PT_LOAD_GEOMETRY, "executable PT_GNU_STACK (PF_X) forbidden on DynamicCarrier")); }
        }
        if p_type == PT_LOAD {
            let p_flags = read_u32_le(bytes, ph_off.saturating_add(4))
                .ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_flags in PHDR"))?;
            let p_offset = read_u64_le(bytes, ph_off.saturating_add(8))
                .ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_offset in PHDR"))?;
            let p_vaddr = read_u64_le(bytes, ph_off.saturating_add(16))
                .ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_vaddr in PHDR"))?;
            let p_paddr = read_u64_le(bytes, ph_off.saturating_add(24))
                .ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_paddr in PHDR"))?;
            let p_filesz = read_u64_le(bytes, ph_off.saturating_add(32))
                .ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_filesz in PHDR"))?;
            let p_memsz = read_u64_le(bytes, ph_off.saturating_add(40))
                .ok_or_else(|| LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_memsz in PHDR"))?;
            pt_loads.push(PtLoadEntry { p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz });
        }
    }
    if !forbid_dynamic {
        validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads)
            .map_err(map_elf_validation_error)?;
    }
    validate_pt_load_geometry(&pt_loads, bytes.len() as u64).map_err(|e| {
        LoaderImageError::new(E_LOADER_PT_LOAD_GEOMETRY, format!("PT_LOAD geometry validation failed: {e:?}"))
    })?;
    Ok(pt_loads)
}

impl LoaderImage<StaticPvh> {
    /// Validate and construct an immutable static bare-metal PVH ELF64 image.
    ///
    /// Enforces `parse_elf64_header`, `validate_pt_load_geometry`,
    /// `validate_pvh_physical_placement`, and rejects `PT_DYNAMIC` / `PT_INTERP`.
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt_loads = parse_phdrs(&bytes, true)?;
        validate_pvh_physical_placement(&pt_loads).map_err(|e| {
            LoaderImageError::new(
                E_LOADER_PVH_PHYSICAL_PLACEMENT,
                format!("PVH physical placement validation failed: {e:?}"),
            )
        })?;
        let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Ok(Self {
            bytes,
            image_blake3,
            image_generation: generation,
            pt_loads,
            _mode: PhantomData,
        })
    }

    /// Execute the Verus-verified fixed-profile R5 PVH ELF & 4-level initial embedded
    /// page-table auditor directly on this exact immutable ELF byte slice.
    #[cfg(feature = "pvh-audit")]
    pub fn audit_r5_boot(&self) -> Result<R5BootFacts, LoaderImageError> {
        audit_r5_boot_image(&self.bytes).map_err(|e| {
            LoaderImageError::new(
                E_LOADER_R5_BOOT_AUDIT,
                format!("Verus R5 boot image audit failed: {e:?}"),
            )
        })
    }

    /// Execute the Verus-verified parameterized static PVH ELF & 4-level initial embedded
    /// page-table auditor (`audit_static_pvh_boot_image`) directly on this immutable ELF slice.
    #[cfg(feature = "pvh-audit")]
    pub fn audit_static_pvh_boot(
        &self,
        layout: &StaticPvhBootLayout,
    ) -> Result<R5BootFacts, LoaderImageError> {
        audit_static_pvh_boot_image(&self.bytes, layout).map_err(|e| {
            LoaderImageError::new(
                E_LOADER_R5_BOOT_AUDIT,
                format!("Verus static PVH boot image audit failed: {e:?}"),
            )
        })
    }

}

impl LoaderImage<DynamicCarrier> {
    /// Validate and construct an immutable dynamic-carrier ELF64 image.
    ///
    /// Enforces `parse_elf64_header` and `validate_pt_load_geometry` (sorted,
    /// non-overlapping, 4 KiB page-disjoint, strict W^X, file bounds).
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt_loads = parse_phdrs(&bytes, false)?;
        let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Ok(Self {
            bytes,
            image_blake3,
            image_generation: generation,
            pt_loads,
            _mode: PhantomData,
        })
    }
}

impl<Mode> LoaderImage<Mode> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn pt_loads(&self) -> &[PtLoadEntry] {
        &self.pt_loads
    }

    /// Borrow the exact immutable file slice backing an [`RxRange`] from this image/generation.
    ///
    /// Breaks the extraction-vs-admission circularity: extraction requires only a validated
    /// `LoaderImage`, NOT an `AdmittedEntry`; replay runs over this extracted slice; admission
    /// consumes replay.
    pub fn rx_slice(&self, range: &RxRange) -> Result<&[u8], LoaderImageError> {
        if range.image_blake3() != self.image_blake3
            || range.image_generation() != self.image_generation
        {
            return Err(LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                "RxRange does not belong to this LoaderImage instance/generation",
            ));
        }
        let start = usize::try_from(range.file_offset()).map_err(|_| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RxRange file_offset exceeds usize",
            )
        })?;
        let len_usize = usize::try_from(range.len()).map_err(|_| {
            LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "RxRange len exceeds usize")
        })?;
        let end = start.checked_add(len_usize).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RxRange file slice end overflowed usize",
            )
        })?;
        self.bytes.get(start..end).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RxRange file slice out of bounds for LoaderImage",
            )
        })
    }

    /// Resolve a non-empty, file-backed, W^X-compliant (`PF_R | PF_X`, `!PF_W`) byte range
    /// `[vaddr, vaddr + len)` inside this immutable image.
    pub fn rx_range(&self, vaddr: u64, len: u64) -> Result<RxRange, LoaderImageError> {
        if len == 0 {
            return Err(LoaderImageError::new(
                E_LOADER_EMPTY_RANGE,
                "RX range length must be non-zero",
            ));
        }

        let seg_idx = find_containing_pt_load(&self.pt_loads, vaddr, len, PF_R | PF_X, PF_W)
            .map_err(|e| match e {
                ElfCoreError::SegmentFlagsMismatch => LoaderImageError::new(
                    E_LOADER_RANGE_FLAGS_MISMATCH,
                    format!("range [0x{vaddr:x}..+0x{len:x}) violates RX (!W) segment flags"),
                ),
                other => LoaderImageError::new(
                    E_LOADER_RANGE_NOT_CONTAINED,
                    format!("range [0x{vaddr:x}..+0x{len:x}) not contained in PT_LOAD: {other:?}"),
                ),
            })?;

        let seg = &self.pt_loads[seg_idx];
        let delta = vaddr.saturating_sub(seg.p_vaddr);
        let end_in_seg = delta.checked_add(len).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RX range delta + len overflowed u64",
            )
        })?;
        if end_in_seg > seg.p_filesz {
            return Err(LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                format!(
                    "RX range [0x{vaddr:x}..+0x{len:x}) extends into non-file-backed BSS (end_in_seg=0x{end_in_seg:x} > p_filesz=0x{:x})",
                    seg.p_filesz
                ),
            ));
        }

        let file_offset = seg.p_offset.checked_add(delta).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RX range file_offset overflowed u64",
            )
        })?;
        let start = usize::try_from(file_offset).map_err(|_| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RX range file_offset exceeds usize",
            )
        })?;
        let len_usize = usize::try_from(len).map_err(|_| {
            LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "RX range len exceeds usize")
        })?;
        let end = start.checked_add(len_usize).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RX range file slice end overflowed usize",
            )
        })?;
        let slice = self.bytes.get(start..end).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                format!(
                    "RX file slice [0x{start:x}..0x{end:x}) out of bounds for image len 0x{:x}",
                    self.bytes.len()
                ),
            )
        })?;

        let range_blake3 = *blake3::hash(slice).as_bytes();
        Ok(RxRange {
            image_blake3: self.image_blake3,
            image_generation: self.image_generation,
            vaddr,
            file_offset,
            len,
            range_blake3,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc_elf::{ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC};
    use noble_pcc_elf_core::elf64_loader::{
        ELF64_SHENTSIZE, PT_DYNAMIC, PT_GNU_STACK, PT_TLS, SHT_DYNAMIC, SHT_REL, SHT_RELA, SHT_RELR,
    };

    const EV_CURRENT: u8 = 1;
    const ET_EXEC: u16 = 2;
    const ET_DYN: u16 = 3;
    const EM_X86_64: u16 = 62;
    const LEGACY_DETACHED_SIGNATURE_KIND: &str =
        "detached_repository_approval_record_no_external_pk_key";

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

    #[test]
    fn valid_dynamic_carrier_allows_pt_dynamic() {
        let elf = build_test_elf(
            ET_DYN,
            &[
                TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1000,
                    p_vaddr: 0x1000,
                    p_paddr: 0x1000,
                    p_filesz: 0x80,
                    p_memsz: 0x80,
                },
                TestPhdr {
                    p_type: PT_DYNAMIC,
                    p_flags: PF_R | PF_W,
                    p_offset: 0x2000,
                    p_vaddr: 0x2000,
                    p_paddr: 0x2000,
                    p_filesz: 0x20,
                    p_memsz: 0x20,
                },
            ],
            0x3000,
        );

        let img = LoaderImage::<DynamicCarrier>::from_bytes(elf, 7).expect("valid DynamicCarrier");
        let rx = img.rx_range(0x1000, 16).expect("rx range");
        assert_eq!(rx.image_generation(), 7);
    }

    #[test]
    fn wx_segment_rejected() {
        let elf = build_test_elf(
            ET_EXEC,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_W | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x10_0000,
                p_filesz: 0x80,
                p_memsz: 0x80,
            }],
            0x2000,
        );
        let err = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap_err();
        assert_eq!(err.code, E_LOADER_PT_LOAD_GEOMETRY);
    }

    #[test]
    fn pt_dynamic_rejected_in_static_pvh() {
        let elf = build_test_elf(
            ET_EXEC,
            &[
                TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1000,
                    p_vaddr: 0x10_0000,
                    p_paddr: 0x10_0000,
                    p_filesz: 0x80,
                    p_memsz: 0x80,
                },
                TestPhdr {
                    p_type: PT_DYNAMIC,
                    p_flags: PF_R | PF_W,
                    p_offset: 0x1800,
                    p_vaddr: 0x10_2000,
                    p_paddr: 0x10_2000,
                    p_filesz: 0x20,
                    p_memsz: 0x20,
                },
            ],
            0x2000,
        );
        let err = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap_err();
        assert_eq!(err.code, E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH);
    }

    #[test]
    fn non_file_backed_rx_range_rejected() {
        let elf = build_test_elf(
            ET_EXEC,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x10_0000,
                p_filesz: 0x40,
                p_memsz: 0x100,
            }],
            0x2000,
        );
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid image");
        assert!(img.rx_range(0x10_0000, 0x40).is_ok());
        let err = img.rx_range(0x10_0000, 0x41).unwrap_err();
        assert_eq!(err.code, E_LOADER_NON_FILE_BACKED_RX);
    }

    #[test]
    fn pvh_physical_mismatch_rejected() {
        let elf = build_test_elf(
            ET_EXEC,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x20_0000,
                p_filesz: 0x40,
                p_memsz: 0x40,
            }],
            0x2000,
        );
        let err = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap_err();
        assert_eq!(err.code, E_LOADER_PVH_PHYSICAL_PLACEMENT);
    }

    #[test]
    fn static_pvh_rejects_et_dyn_while_dynamic_carrier_accepts() {
        let elf = build_test_elf(
            ET_DYN,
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
        let err = LoaderImage::<StaticPvh>::from_bytes(elf.clone(), 1).unwrap_err();
        assert_eq!(err.code, E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC);

        let dyn_img = LoaderImage::<DynamicCarrier>::from_bytes(elf, 1)
            .expect("DynamicCarrier must accept ET_DYN");
        assert!(dyn_img.rx_range(0x10_0000, 0x40).is_ok());
    }

    /// Astra Audit #4 Push-Blocker #1 & #2 Discriminating Negative Control:
    /// On the EXACT SAME R5-HW PVH ELF and IDENTICAL 3,433-byte NVMe slot (`0x0020d000`):
    /// - Supplying generic `Subject::StoreWorld` byte-refinement evidence for those identical
    ///   3,433 bytes is DENIED fail-closed by `ReplayedKernelClaim::from_release_evidence` with
    ///   `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE` (both when requesting the connected theorem AND
    ///   even when requesting `"sw_store_world_pcc_sound"`!).
    /// - Supplying `Subject::StoreWorldConnectedNvme` evidence WITHOUT `"consumer_sw_pcc_sound_connected_e2e"`
    ///   in `verified_theorem_names()` is ALSO DENIED with `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE`.
    /// - ONLY `Subject::StoreWorldConnectedNvme` evidence that ACTUALLY proved
    ///   `"consumer_sw_pcc_sound_connected_e2e"` mints `ReplayedKernelClaim` (deriving theorem,
    ///   artifact, observation models, and assumptions strictly from evidence) and admits the slot!

    #[test]
    fn verify_lms_signed_dossier_approval_roundtrip_and_tamper_kills() {
        use crate::pqc_lms::{
            canonical_approval_signing_message, LmsKeypair, E_LMS_ROOT_MISMATCH,
        };

        let dossier_b3 = *blake3::hash(b"pqc-lms-cnsa2-dossier-bytes").as_bytes();
        let spec_id = *blake3::hash(b"pqc-lms-cnsa2-spec-id").as_bytes();
        let contract_id = *blake3::hash(b"pqc-lms-cnsa2-contract-id").as_bytes();
        let abi_id = *blake3::hash(b"pqc-lms-cnsa2-abi-id").as_bytes();
        let approved_by = "Britton";
        let approved_at_utc = "2026-12-08T02:25:00Z";

        let mut kp = LmsKeypair::from_seed_deterministic(
            [0x33u8; 16],
            *blake3::hash(b"lms-dossier-approval-kp-seed").as_bytes(),
        );
        let pubkey = kp.public_key();
        let msg = canonical_approval_signing_message(
            &dossier_b3,
            &spec_id,
            &contract_id,
            &abi_id,
            approved_by,
            approved_at_utc,
        )
        .expect("canonical approval signing message");
        let sig = kp
            .sign_lms_message_for_key(5, [0x99u8; 32], &msg)
            .expect("sign approval");

        let approval = UntrustedLmsDossierApproval {
            schema: LMS_DOSSIER_APPROVAL_SCHEMA.to_string(),
            dossier_blake3: blake3::Hash::from_bytes(dossier_b3).to_hex().to_string(),
            spec_id: blake3::Hash::from_bytes(spec_id).to_hex().to_string(),
            contract_id: blake3::Hash::from_bytes(contract_id).to_hex().to_string(),
            abi_id: blake3::Hash::from_bytes(abi_id).to_hex().to_string(),
            approved_by: approved_by.to_string(),
            approved_at_utc: approved_at_utc.to_string(),
            signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
            lms_signature_hex: sig.to_hex(),
        };

        let verified = verify_lms_signed_dossier_approval(
            &approval,
            &pubkey,
            dossier_b3,
            spec_id,
            contract_id,
            abi_id,
        )
        .expect("valid LMS dossier approval MUST pass");
        assert_eq!(verified.approved_by(), approved_by);
        assert_eq!(verified.signature_kind(), LMS_DOSSIER_APPROVAL_SIGNATURE_KIND);
        assert_eq!(verified.lms_signature().leaf_index_q(), 5);

        // Tamper dossier_blake3, spec_id, contract_id, abi_id -> fail closed
        let mut alt = dossier_b3;
        alt[0] ^= 0x01;
        assert_eq!(
            verify_lms_signed_dossier_approval(&approval, &pubkey, alt, spec_id, contract_id, abi_id)
                .unwrap_err()
                .code,
            E_PROFILE_DOSSIER_APPROVAL_INVALID
        );
        assert_eq!(
            verify_lms_signed_dossier_approval(&approval, &pubkey, dossier_b3, alt, contract_id, abi_id)
                .unwrap_err()
                .code,
            E_PROFILE_DOSSIER_APPROVAL_INVALID
        );
        assert_eq!(
            verify_lms_signed_dossier_approval(&approval, &pubkey, dossier_b3, spec_id, alt, abi_id)
                .unwrap_err()
                .code,
            E_PROFILE_DOSSIER_APPROVAL_INVALID
        );
        assert_eq!(
            verify_lms_signed_dossier_approval(&approval, &pubkey, dossier_b3, spec_id, contract_id, alt)
                .unwrap_err()
                .code,
            E_PROFILE_DOSSIER_APPROVAL_INVALID
        );

        // Tamper approved_by without re-signing -> fails closed with E_LMS_ROOT_MISMATCH
        let mut bad_approver = approval.clone();
        bad_approver.approved_by = "Mallory".to_string();
        assert_eq!(
            verify_lms_signed_dossier_approval(
                &bad_approver,
                &pubkey,
                dossier_b3,
                spec_id,
                contract_id,
                abi_id
            )
            .unwrap_err()
            .code,
            E_LMS_ROOT_MISMATCH
        );

        // Wrong signature_kind -> fails closed
        let mut bad_kind = approval.clone();
        bad_kind.signature_kind = LEGACY_DETACHED_SIGNATURE_KIND.to_string();
        assert_eq!(
            verify_lms_signed_dossier_approval(
                &bad_kind,
                &pubkey,
                dossier_b3,
                spec_id,
                contract_id,
                abi_id
            )
            .unwrap_err()
            .code,
            E_PROFILE_DOSSIER_APPROVAL_INVALID
        );
    }

    #[test]
    fn step2_composed_auth_nvme_committed_lms_approval_verifies_and_rejects_tamper() {
        let approval_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../")
            .join(STEP2_COMPOSED_AUTH_NVME_LMS_APPROVAL_REL_PATH);
        let verified = VerifiedLmsDossierApproval::verify_step2_composed_nvme_lms_approval_path(
            &approval_path,
        )
        .expect("committed SP 800-208 LMS approval JSON must verify");
        assert_eq!(verified.dossier_blake3(), PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3);
        assert_eq!(verified.spec_id(), PINNED_STEP2_COMPOSED_AUTH_NVME_SPEC_ID);
        assert_eq!(verified.contract_id(), PINNED_STEP2_COMPOSED_AUTH_NVME_CONTRACT_ID);
        assert_eq!(verified.abi_id(), PINNED_STEP2_COMPOSED_AUTH_NVME_ABI_ID);
        assert_eq!(verified.approved_by(), "Britton");
        assert_eq!(verified.signature_kind(), LMS_DOSSIER_APPROVAL_SIGNATURE_KIND);
        assert_eq!(verified.lms_signature().leaf_index_q(), 0);

        // 1-byte tamper of committed LMS approval JSON fails closed!
        let mut raw = fs::read(&approval_path).expect("read lms approval");
        raw[10] ^= 0x01;
        assert_eq!(
            VerifiedLmsDossierApproval::verify_step2_composed_nvme_lms_approval_bytes(&raw)
                .unwrap_err()
                .code,
            E_PROFILE_DOSSIER_APPROVAL_INVALID
        );
    }

    #[test]
    fn audit_p1_3_static_pvh_and_dynamic_carrier_elf_hardening() {
        let base_pvh_phdr = || TestPhdr {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_X,
            p_offset: 0x1000,
            p_vaddr: 0x10_0000,
            p_paddr: 0x10_0000,
            p_filesz: 0x80,
            p_memsz: 0x80,
        };

        // 1. StaticPvh rejects PT_TLS
        let tls_elf = build_test_elf(
            ET_EXEC,
            &[
                base_pvh_phdr(),
                TestPhdr {
                    p_type: PT_TLS,
                    p_flags: PF_R,
                    p_offset: 0x1100,
                    p_vaddr: 0x10_1100,
                    p_paddr: 0x10_1100,
                    p_filesz: 8,
                    p_memsz: 8,
                },
            ],
            0x2000,
        );
        assert_eq!(
            LoaderImage::<StaticPvh>::from_bytes(tls_elf, 1).unwrap_err().code,
            E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH
        );

        // 2. StaticPvh rejects executable PT_GNU_STACK, permits non-exec PT_GNU_STACK
        let exec_stack_elf = build_test_elf(
            ET_EXEC,
            &[
                base_pvh_phdr(),
                TestPhdr {
                    p_type: PT_GNU_STACK,
                    p_flags: PF_R | PF_W | PF_X,
                    p_offset: 0,
                    p_vaddr: 0,
                    p_paddr: 0,
                    p_filesz: 0,
                    p_memsz: 0,
                },
            ],
            0x2000,
        );
        assert_eq!(
            LoaderImage::<StaticPvh>::from_bytes(exec_stack_elf, 1).unwrap_err().code,
            E_LOADER_PT_LOAD_GEOMETRY
        );
        let nx_stack_elf = build_test_elf(
            ET_EXEC,
            &[
                base_pvh_phdr(),
                TestPhdr {
                    p_type: PT_GNU_STACK,
                    p_flags: PF_R | PF_W,
                    p_offset: 0,
                    p_vaddr: 0,
                    p_paddr: 0,
                    p_filesz: 0,
                    p_memsz: 0,
                },
            ],
            0x2000,
        );
        assert!(LoaderImage::<StaticPvh>::from_bytes(nx_stack_elf, 1).is_ok());

        // 3. StaticPvh rejects SHT_REL, SHT_RELA, SHT_RELR, SHT_DYNAMIC when section table present
        for bad_sh_type in [SHT_REL, SHT_RELA, SHT_RELR, SHT_DYNAMIC] {
            let mut elf = build_test_elf(ET_EXEC, &[base_pvh_phdr()], 0x2000);
            let shoff: u64 = 0x1800;
            elf[40..48].copy_from_slice(&shoff.to_le_bytes());
            elf[58..60].copy_from_slice(&ELF64_SHENTSIZE.to_le_bytes());
            elf[60..62].copy_from_slice(&1u16.to_le_bytes());
            let sh_base = shoff as usize;
            elf[sh_base + 4..sh_base + 8].copy_from_slice(&bad_sh_type.to_le_bytes());
            assert_eq!(
                LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap_err().code,
                E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH,
                "sh_type={bad_sh_type} must fail closed"
            );
        }

        // 4. StaticPvh rejects malformed/OOB section header table
        let mut bad_sh_elf = build_test_elf(ET_EXEC, &[base_pvh_phdr()], 0x2000);
        bad_sh_elf[40..48].copy_from_slice(&0x1ff0u64.to_le_bytes());
        bad_sh_elf[58..60].copy_from_slice(&ELF64_SHENTSIZE.to_le_bytes());
        bad_sh_elf[60..62].copy_from_slice(&1u16.to_le_bytes());
        assert_eq!(
            LoaderImage::<StaticPvh>::from_bytes(bad_sh_elf, 1).unwrap_err().code,
            E_LOADER_ELF_HEADER
        );

        // 5. DynamicCarrier rejects ET_REL (1), ET_CORE (4), ET_NONE (0)
        for bad_etype in [0u16, 1, 4, 99] {
            let elf = build_test_elf(
                bad_etype,
                &[TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1000,
                    p_vaddr: 0x1000,
                    p_paddr: 0x1000,
                    p_filesz: 0x40,
                    p_memsz: 0x40,
                }],
                0x2000,
            );
            assert_eq!(
                LoaderImage::<DynamicCarrier>::from_bytes(elf, 1).unwrap_err().code,
                E_LOADER_ELF_HEADER,
                "e_type={bad_etype} must be rejected by DynamicCarrier"
            );
        }

        // 6. DynamicCarrier rejects non-page-congruent PT_LOAD
        let incongruent = build_test_elf(
            ET_DYN,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1080,
                p_vaddr: 0x1000,
                p_paddr: 0x1000,
                p_filesz: 0x40,
                p_memsz: 0x40,
            }],
            0x2000,
        );
        assert_eq!(
            LoaderImage::<DynamicCarrier>::from_bytes(incongruent, 1).unwrap_err().code,
            E_LOADER_PT_LOAD_GEOMETRY
        );

        // 7. [R2-P2-12] DynamicCarrier rejects executable PT_GNU_STACK (PF_X), accepts RW PT_GNU_STACK
        let exec_stack = build_test_elf(
            ET_DYN,
            &[
                TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1000,
                    p_vaddr: 0x1000,
                    p_paddr: 0x1000,
                    p_filesz: 0x40,
                    p_memsz: 0x40,
                },
                TestPhdr {
                    p_type: 0x6474_e551,
                    p_flags: PF_R | PF_W | PF_X,
                    p_offset: 0,
                    p_vaddr: 0,
                    p_paddr: 0,
                    p_filesz: 0,
                    p_memsz: 0,
                },
            ],
            0x2000,
        );
        assert_eq!(
            LoaderImage::<DynamicCarrier>::from_bytes(exec_stack, 1).unwrap_err().code,
            E_LOADER_PT_LOAD_GEOMETRY
        );
        let nx_stack = build_test_elf(
            ET_DYN,
            &[
                TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1000,
                    p_vaddr: 0x1000,
                    p_paddr: 0x1000,
                    p_filesz: 0x40,
                    p_memsz: 0x40,
                },
                TestPhdr {
                    p_type: 0x6474_e551,
                    p_flags: PF_R | PF_W,
                    p_offset: 0,
                    p_vaddr: 0,
                    p_paddr: 0,
                    p_filesz: 0,
                    p_memsz: 0,
                },
            ],
            0x2000,
        );
        assert!(LoaderImage::<DynamicCarrier>::from_bytes(nx_stack, 1).is_ok());
    }
}

