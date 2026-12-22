//! Pure `#![no_std]` + `alloc` Zero-POSIX Bare-Metal W^X Admission Loader & Hot-Swap Dispatcher.
//!
//! Combines:
//! - Verus + Vermilion-verified [`noble_pcc_elf_core::wx_hotswap_core`] (`RwNx -> RxClean -> Revoked`),
//! - Pure `#![no_std]` `.npkg` binary container verification ([`noble_verify_core::npkg_core`]), and
//! - Sealed [`noble_verify_core::evidence::AdmissionCapability`] / [`AdmissionSlotBinding`]
//!   authorization.
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `std::`, ZERO POSIX/`libc`/`mmap`/`mprotect`,
//!   ZERO `#[allow(...)]`, ZERO `..` struct wildcards, ZERO `Deserialize` on proof/slot witnesses.
//! - Anti-TOCTOU staging: bytes are copied into a private 4 KiB-aligned `RwNx` page buffer first,
//!   then re-hashed directly from that staged buffer before calling `wx_seal_rx_after_verify`.
//! - Hardware TLB / instruction-cache synchronization is strictly required after sealing
//!   `RxClean` and before execution or atomic hot-swap commit (`wx_commit_hotswap`):
//!   [`BareMetalWxDispatcher::mark_tlb_flushed`] takes the [`IcacheFlushWitness`] of an
//!   exec-memory port seal of exactly the staged bytes (audit F4).
//! - In default builds a [`VerifiedBareMetalCodeImage`] is minted only from [`NpkgV3Admitted`],
//!   and holds only the host architecture's code (audits F1 and F5). The raw-bytes path
//!   `verify_unadmitted_raw_code_image` exists only in tests and behind the
//!   `unadmitted-raw-images` feature, which Gate 17 keeps out of every dependency edge.
//! - Old active slots are atomically transitioned to `PagePermState::Revoked` (`P=0` guard page)
//!   on commit and can NEVER be executed again.

use alloc::{format, string::String, vec, vec::Vec};
use core::fmt;

use noble_pcc_elf_core::wx_hotswap_core::{
    wx_begin_stage, wx_can_execute, wx_commit_hotswap, wx_seal_rx_after_verify, PagePermState,
    WxHotswapError, WxPageSlot, WX_MAX_PAGES, WX_PAGE_SIZE_4K,
};
use noble_verify_core::evidence::{AdmissionCapability, AdmissionSlotBinding};
use noble_verify_core::npkg_v3_core::{wx_seal_rx_with_permit, NpkgV3Admitted, SealPermit};
use noble_verify_core::ports::{wx_mark_tlb_flushed_with_witness, IcacheFlushWitness};
use noble_verify_core::pqc_lms::ct_root_eq;

/// Maximum number of revoked guard-page descriptors retained in [`BareMetalWxDispatcher`].
pub const MAX_REVOKED_SLOT_HISTORY: usize = 256;

/// Maximum staged code size permitted in bare-metal dispatch (`16 MiB`, 4096 pages).
pub const MAX_BAREMETAL_CODE_BYTES: usize = 16 * 1024 * 1024;

/// Exhaustive machine-readable error kind for bare-metal W^X admission & hot-swap operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BareMetalHotswapErrorKind {
    NpkgVerificationFailed,
    DevKeyForbidden,
    AdmissionBindingFailed,
    ArtifactDigestMismatch,
    SpecIdMismatch,
    EmptyCodeImage,
    CodeImageTooLarge,
    PageCountOverflow,
    NoActiveSlot,
    ActiveSlotAlreadyInstalled,
    RevokedHistoryFull,
    RevokedRangeReuse,
    WxCore(WxHotswapError),
}

impl BareMetalHotswapErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::NpkgVerificationFailed => "E_BM_WX_NPKG_VERIFY_FAILED",
            Self::DevKeyForbidden => noble_verify_core::npkg_v3_core::E_RELEASE_DEV_KEY_FORBIDDEN,
            Self::AdmissionBindingFailed => "E_BM_WX_ADMISSION_BINDING_FAILED",
            Self::ArtifactDigestMismatch => "E_BM_WX_ARTIFACT_DIGEST_MISMATCH",
            Self::SpecIdMismatch => "E_BM_WX_SPEC_ID_MISMATCH",
            Self::EmptyCodeImage => "E_BM_WX_EMPTY_CODE_IMAGE",
            Self::CodeImageTooLarge => "E_BM_WX_CODE_IMAGE_TOO_LARGE",
            Self::PageCountOverflow => "E_BM_WX_PAGE_COUNT_OVERFLOW",
            Self::NoActiveSlot => "E_BM_WX_NO_ACTIVE_SLOT",
            Self::ActiveSlotAlreadyInstalled => "E_BM_WX_ACTIVE_ALREADY_INSTALLED",
            Self::RevokedHistoryFull => "E_BM_WX_REVOKED_HISTORY_FULL",
            Self::RevokedRangeReuse => "E_BAREMETAL_REVOKED_RANGE_REUSE",
            Self::WxCore(err) => match err {
                WxHotswapError::NullBaseVaddr => "E_BM_WX_NULL_BASE_VADDR",
                WxHotswapError::UnalignedBaseVaddr => "E_BM_WX_UNALIGNED_BASE_VADDR",
                WxHotswapError::ZeroPages => "E_BM_WX_ZERO_PAGES",
                WxHotswapError::EmptyCode => "E_BM_WX_EMPTY_CODE",
                WxHotswapError::RangeSizeOverflow => "E_BM_WX_RANGE_SIZE_OVERFLOW",
                WxHotswapError::RangeEndOverflow => "E_BM_WX_RANGE_END_OVERFLOW",
                WxHotswapError::CodeExceedsPages => "E_BM_WX_CODE_EXCEEDS_PAGES",
                WxHotswapError::InvalidPermissionState => "E_BM_WX_INVALID_PERM_STATE",
                WxHotswapError::AdmissionNotVerified => "E_BM_WX_ADMISSION_NOT_VERIFIED",
                WxHotswapError::BytesHashMismatch => "E_BM_WX_BYTES_HASH_MISMATCH",
                WxHotswapError::TlbNotFlushed => "E_BM_WX_TLB_NOT_FLUSHED",
                WxHotswapError::GenerationOverflow => "E_BM_WX_GENERATION_OVERFLOW",
                WxHotswapError::GenerationNotMonotone => "E_BM_WX_GENERATION_NOT_MONOTONE",
                WxHotswapError::SlotsNotDisjoint => "E_BM_WX_SLOTS_NOT_DISJOINT",
                WxHotswapError::SlotRevoked => "E_BM_WX_SLOT_REVOKED",
            },
        }
    }
}

/// Fail-closed structured error returned by [`BareMetalAdmissionLoader`] and
/// [`BareMetalWxDispatcher`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BareMetalHotswapError {
    pub kind: BareMetalHotswapErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl BareMetalHotswapError {
    pub fn new(kind: BareMetalHotswapErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }

    fn from_wx_core(err: WxHotswapError, context: &str) -> Self {
        Self::new(
            BareMetalHotswapErrorKind::WxCore(err),
            format!("{context}: {err:?}"),
        )
    }
}

impl fmt::Display for BareMetalHotswapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for BareMetalHotswapError {}

/// Closed witness provenance recording how a [`VerifiedBareMetalCodeImage`] was authenticated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VerifiedImageSourceKind {
    NpkgContainer,
    /// Raw bytes matched only against a capability's artifact digest: no proof replay and no
    /// code binding (audit F1). Exists only in tests and under `unadmitted-raw-images`.
    #[cfg(any(test, feature = "unadmitted-raw-images"))]
    RawCodeArtifact,
}

/// Sealed, authenticated bare-metal executable code image (private fields, ZERO `Deserialize`,
/// ZERO `Default`). In default builds it is minted SOLELY by
/// [`BareMetalAdmissionLoader::load_admitted_npkg_v3`], which requires [`NpkgV3Admitted`]
/// (audit F1). Tests and the `unadmitted-raw-images` feature add
/// `BareMetalAdmissionLoader::verify_unadmitted_raw_code_image`, which replays no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedBareMetalCodeImage {
    code_bytes: Vec<u8>,
    code_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    spec_id: [u8; 32],
    capability_blake3: [u8; 32],
    slot_binding_blake3: [u8; 32],
    source_kind: VerifiedImageSourceKind,
}

impl VerifiedBareMetalCodeImage {
    /// The bytes this image stages executable: the host architecture's exec image of the
    /// package (audit F5).
    pub fn code_bytes(&self) -> &[u8] {
        &self.code_bytes
    }

    /// BLAKE3 of [`Self::code_bytes`], the digest staging and sealing re-check.
    pub const fn code_blake3(&self) -> &[u8; 32] {
        &self.code_blake3
    }

    /// BLAKE3 of the package's whole `exec_text` section, as admission verified it. Equal to
    /// [`Self::code_blake3`] unless the package also carries other architectures' code.
    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    pub const fn capability_blake3(&self) -> &[u8; 32] {
        &self.capability_blake3
    }

    pub const fn slot_binding_blake3(&self) -> &[u8; 32] {
        &self.slot_binding_blake3
    }
}

/// Pure `#![no_std]` zero-POSIX bare-metal loader binding an admitted `.npkg` v3 package to a
/// sealed [`AdmissionCapability`].
///
/// Default builds have no raw-bytes path (audit F1):
#[cfg_attr(
    not(feature = "unadmitted-raw-images"),
    doc = r#"
```compile_fail,E0599
use noble_embed::baremetal_hotswap::BareMetalAdmissionLoader;
use noble_verify_core::evidence::AdmissionCapability;
fn raw(cap: &AdmissionCapability) {
    let _ = BareMetalAdmissionLoader::verify_unadmitted_raw_code_image(cap, &[0xc3]);
}
```
"#
)]
pub struct BareMetalAdmissionLoader;

impl BareMetalAdmissionLoader {
    /// Computes the exact number of 4 KiB pages required to hold `code_len` bytes with zero
    /// overflow.
    pub fn required_pages_4k(code_len: u64) -> Result<u64, BareMetalHotswapError> {
        if code_len == 0u64 {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::EmptyCodeImage,
                "bare-metal code image must be non-empty",
            ));
        }
        let pages = code_len
            .saturating_sub(1u64)
            .checked_div(WX_PAGE_SIZE_4K)
            .and_then(|q| q.checked_add(1u64))
            .ok_or_else(|| {
                BareMetalHotswapError::new(
                    BareMetalHotswapErrorKind::PageCountOverflow,
                    "4 KiB page count overflow",
                )
            })?;
        if pages > WX_MAX_PAGES {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::PageCountOverflow,
                "4 KiB page count exceeds WX_MAX_PAGES",
            ));
        }
        Ok(pages)
    }

    /// UNADMITTED raw-bytes path: checks only `blake3(code_bytes) ==
    /// capability.identities().artifact_blake3` (constant-time) and binds the resulting
    /// [`VerifiedBareMetalCodeImage`] to that capability. No proof is replayed and no code
    /// binding is checked, and an [`AdmissionCapability`] is minted from claims, so this
    /// admits nothing (audit F1). It is compiled only for tests and under the
    /// `unadmitted-raw-images` feature (the zero-trust demo); Gate 17 rejects any manifest
    /// that enables that feature through a dependency.
    #[cfg(any(test, feature = "unadmitted-raw-images"))]
    pub fn verify_unadmitted_raw_code_image(
        capability: &AdmissionCapability,
        code_bytes: &[u8],
    ) -> Result<VerifiedBareMetalCodeImage, BareMetalHotswapError> {
        if code_bytes.is_empty() {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::EmptyCodeImage,
                "raw bare-metal code image must be non-empty",
            ));
        }
        if code_bytes.len() > MAX_BAREMETAL_CODE_BYTES {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::CodeImageTooLarge,
                format!(
                    "raw code length {} exceeds MAX_BAREMETAL_CODE_BYTES ({})",
                    code_bytes.len(),
                    MAX_BAREMETAL_CODE_BYTES
                ),
            ));
        }

        let slot_binding = AdmissionSlotBinding::from_capability(capability).map_err(|e| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::AdmissionBindingFailed,
                format!("AdmissionSlotBinding derivation failed: {e}"),
            )
        })?;

        let cap_ids = capability.identities();
        let actual_code_b3 = *blake3::hash(code_bytes).as_bytes();
        if !ct_root_eq(&actual_code_b3, &cap_ids.artifact_blake3) {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::ArtifactDigestMismatch,
                "blake3(code_bytes) disagrees with AdmissionCapability.identities.artifact_blake3",
            ));
        }

        let spec_id = cap_ids.spec_id.ok_or_else(|| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::SpecIdMismatch,
                "AdmissionCapability is missing required spec_id for bare-metal raw code image",
            )
        })?;

        Ok(VerifiedBareMetalCodeImage {
            code_bytes: code_bytes.to_vec(),
            code_blake3: actual_code_b3,
            exec_text_blake3: actual_code_b3,
            artifact_blake3: actual_code_b3,
            spec_id,
            capability_blake3: capability.capability_blake3(),
            slot_binding_blake3: slot_binding.slot_binding_blake3(),
            source_kind: VerifiedImageSourceKind::RawCodeArtifact,
        })
    }

    /// Bind a code-bound, CIC-replayed [`NpkgV3Admitted`] `.npkg` v3 container to a sealed
    /// [`AdmissionCapability`] in pure `#![no_std]` RAM.
    ///
    /// Replaces legacy unreplayed v1/v2 container loading in production paths so bare-metal
    /// code staging requires compile-time proof of full `NoStdLeanKernel` CIC replay, consumer
    /// statement binding, code binding, and publisher authentication.
    ///
    /// The image holds only the host architecture's code: other architectures' bytes of a fat
    /// `exec_text` become trap filler, and a package with no code for the host is refused
    /// (`E_NPKG_V3_EXEC_ARCH_ABSENT`, audit F5).
    ///
    /// ```compile_fail,E0308
    /// use noble_embed::baremetal_hotswap::BareMetalAdmissionLoader;
    /// use noble_verify_core::evidence::AdmissionCapability;
    /// use noble_verify_core::npkg_v3_core::NpkgV3SpecVerifiedView;
    /// fn reject_unadmitted(view: &NpkgV3SpecVerifiedView<'_>, cap: &AdmissionCapability) {
    ///     let _ = BareMetalAdmissionLoader::load_admitted_npkg_v3(view, cap);
    /// }
    /// ```
    pub fn load_admitted_npkg_v3(
        admitted: &NpkgV3Admitted<'_>,
        capability: &AdmissionCapability,
    ) -> Result<VerifiedBareMetalCodeImage, BareMetalHotswapError> {
        let view = admitted.view();
        let structure = view.structure();

        let slot_binding = AdmissionSlotBinding::from_capability(capability).map_err(|e| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::AdmissionBindingFailed,
                format!("AdmissionSlotBinding derivation failed: {e}"),
            )
        })?;

        let cap_ids = capability.identities();
        if !ct_root_eq(structure.artifact_blake3(), &cap_ids.artifact_blake3) {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::ArtifactDigestMismatch,
                "npkg v3 artifact_blake3 disagrees with AdmissionCapability.identities.artifact_blake3",
            ));
        }

        if let Some(expected_spec_id) = cap_ids.spec_id {
            if !ct_root_eq(structure.spec_id(), &expected_spec_id) {
                return Err(BareMetalHotswapError::new(
                    BareMetalHotswapErrorKind::SpecIdMismatch,
                    "npkg v3 spec_id disagrees with AdmissionCapability.identities.spec_id",
                ));
            }
        }

        let exec_slice = structure.exec_text_slice();
        if exec_slice.is_empty() {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::EmptyCodeImage,
                "npkg v3 exec_text section is empty",
            ));
        }
        if exec_slice.len() > MAX_BAREMETAL_CODE_BYTES {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::CodeImageTooLarge,
                format!(
                    "npkg v3 exec_text length {} exceeds MAX_BAREMETAL_CODE_BYTES ({})",
                    exec_slice.len(),
                    MAX_BAREMETAL_CODE_BYTES
                ),
            ));
        }

        let actual_exec_b3 = *blake3::hash(exec_slice).as_bytes();
        if !ct_root_eq(&actual_exec_b3, structure.exec_text_blake3()) {
            return Err(BareMetalHotswapError::from_wx_core(
                WxHotswapError::BytesHashMismatch,
                "recomputed exec_text BLAKE3 mismatch",
            ));
        }

        let permit = admitted.mint_seal_permit().map_err(|e| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::NpkgVerificationFailed,
                format!("{}: {}", e.code, e.message),
            )
        })?;
        let native_image = structure.native_exec_image().map_err(|e| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::NpkgVerificationFailed,
                format!("{}: {}", e.code, e.message),
            )
        })?;
        if !permit.is_admitted() || !permit.matches_staged_bytes(&native_image) {
            return Err(BareMetalHotswapError::from_wx_core(
                WxHotswapError::BytesHashMismatch,
                "SealPermit digest/length mismatch for admitted native_exec_image",
            ));
        }
        let code_b3 = *permit.exec_image_blake3();

        Ok(VerifiedBareMetalCodeImage {
            code_bytes: native_image.into_owned(),
            code_blake3: code_b3,
            exec_text_blake3: actual_exec_b3,
            artifact_blake3: *structure.artifact_blake3(),
            spec_id: *structure.spec_id(),
            capability_blake3: capability.capability_blake3(),
            slot_binding_blake3: slot_binding.slot_binding_blake3(),
            source_kind: VerifiedImageSourceKind::NpkgContainer,
        })
    }
}

/// Private-field managed W^X code-page slot backing [`BareMetalWxDispatcher`]
/// (ZERO `Deserialize`, ZERO `Default`, unconditionally bound to a verified artifact &
/// capability digest).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManagedWxSlot {
    descriptor: WxPageSlot,
    page_backing: Vec<u8>,
    code_len_usize: usize,
    expected_code_blake3: [u8; 32],
    expected_artifact_blake3: [u8; 32],
    expected_capability_blake3: [u8; 32],
    slot_binding_blake3: [u8; 32],
    source_kind: VerifiedImageSourceKind,
}

impl ManagedWxSlot {
    pub const fn descriptor(&self) -> WxPageSlot {
        self.descriptor
    }

    pub const fn perm(&self) -> PagePermState {
        self.descriptor.perm()
    }

    pub const fn generation(&self) -> u64 {
        self.descriptor.generation()
    }

    pub fn code_bytes(&self) -> &[u8] {
        &self.page_backing[..self.code_len_usize]
    }

    pub fn page_backing(&self) -> &[u8] {
        &self.page_backing
    }

    pub const fn expected_code_blake3(&self) -> &[u8; 32] {
        &self.expected_code_blake3
    }

    pub const fn expected_artifact_blake3(&self) -> &[u8; 32] {
        &self.expected_artifact_blake3
    }

    pub const fn expected_capability_blake3(&self) -> &[u8; 32] {
        &self.expected_capability_blake3
    }

    pub const fn slot_binding_blake3(&self) -> &[u8; 32] {
        &self.slot_binding_blake3
    }
}

/// Sealed atomic hot-swap commit receipt returned by [`BareMetalWxDispatcher::commit_hotswap`]
/// (private fields, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BareMetalHotSwapReceipt {
    new_active: WxPageSlot,
    revoked_old: WxPageSlot,
    new_code_blake3: [u8; 32],
    new_artifact_blake3: [u8; 32],
    new_slot_binding_blake3: [u8; 32],
}

impl BareMetalHotSwapReceipt {
    pub const fn new_active(&self) -> WxPageSlot {
        self.new_active
    }

    pub const fn revoked_old(&self) -> WxPageSlot {
        self.revoked_old
    }

    pub const fn new_code_blake3(&self) -> &[u8; 32] {
        &self.new_code_blake3
    }

    pub const fn new_artifact_blake3(&self) -> &[u8; 32] {
        &self.new_artifact_blake3
    }

    pub const fn new_slot_binding_blake3(&self) -> &[u8; 32] {
        &self.new_slot_binding_blake3
    }
}

/// Pure `#![no_std]` + `alloc` Zero-POSIX Bare-Metal W^X Code-Page Hot-Swap Dispatcher.
///
/// Every permission transition (`RwNx -> RxClean -> Revoked`), alignment check, non-aliasing
/// disjointness check, monotonic generation advance (`gen -> gen + 1`), TLB flush gate, and
/// execution dispatch check delegates directly to the Verus + Vermilion-verified core in
/// [`noble_pcc_elf_core::wx_hotswap_core`].
#[derive(Clone, Debug)]
pub struct BareMetalWxDispatcher {
    active: Option<ManagedWxSlot>,
    revoked_history: Vec<WxPageSlot>,
}

impl BareMetalWxDispatcher {
    pub const fn new() -> Self {
        Self {
            active: None,
            revoked_history: Vec::new(),
        }
    }

    pub fn active_slot(&self) -> Option<&ManagedWxSlot> {
        self.active.as_ref()
    }

    pub fn revoked_slots(&self) -> &[WxPageSlot] {
        &self.revoked_history
    }

    fn slot_byte_end(slot: WxPageSlot) -> Result<u64, BareMetalHotswapError> {
        let base_vaddr = slot.base_vaddr();
        let num_pages = slot.num_pages();
        if num_pages == 0u64 {
            return Err(BareMetalHotswapError::from_wx_core(
                WxHotswapError::ZeroPages,
                "slot page count must be non-zero",
            ));
        }
        let mapped_bytes = num_pages.checked_mul(WX_PAGE_SIZE_4K).ok_or_else(|| {
            BareMetalHotswapError::from_wx_core(
                WxHotswapError::RangeSizeOverflow,
                "slot mapped byte length overflow",
            )
        })?;
        base_vaddr.checked_add(mapped_bytes).ok_or_else(|| {
            BareMetalHotswapError::from_wx_core(
                WxHotswapError::RangeEndOverflow,
                "slot exclusive end address overflow",
            )
        })
    }

    fn ensure_disjoint_from_revoked(
        &self,
        candidate: WxPageSlot,
    ) -> Result<(), BareMetalHotswapError> {
        let cand_start = candidate.base_vaddr();
        let cand_end = Self::slot_byte_end(candidate)?;
        for revoked in &self.revoked_history {
            let rev_start = revoked.base_vaddr();
            let rev_end = Self::slot_byte_end(*revoked)?;
            let disjoint = cand_end <= rev_start || rev_end <= cand_start;
            if noble_verified_cores::embed_core::check_embed_wx_hotswap_transition(
                true,
                true,
                true,
                disjoint,
                revoked.generation(),
                revoked.generation().saturating_add(1),
                !disjoint,
            )
            .is_err()
                || !disjoint
            {
                return Err(BareMetalHotswapError::new(
                    BareMetalHotswapErrorKind::RevokedRangeReuse,
                    format!(
                        "slot range [{cand_start:#x}..{cand_end:#x}) overlaps revoked P=0 guard range [{rev_start:#x}..{rev_end:#x}) (gen {})",
                        revoked.generation()
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Stages a [`VerifiedBareMetalCodeImage`] into freshly allocated 4 KiB-aligned `RwNx` pages
    /// at `base_vaddr` for `next_gen` via [`wx_begin_stage`], rejecting any overlap with
    /// previously revoked `P=0` guard slots fail-closed (`E_BAREMETAL_REVOKED_RANGE_REUSE`).
    pub fn stage_code_pages(
        &self,
        image: &VerifiedBareMetalCodeImage,
        base_vaddr: u64,
        next_gen: u64,
    ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
        let VerifiedBareMetalCodeImage {
            code_bytes,
            code_blake3,
            exec_text_blake3: _,
            artifact_blake3,
            spec_id: _,
            capability_blake3,
            slot_binding_blake3,
            source_kind,
        } = image;

        if code_bytes.is_empty() {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::EmptyCodeImage,
                "cannot stage empty code image",
            ));
        }
        if code_bytes.len() > MAX_BAREMETAL_CODE_BYTES {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::CodeImageTooLarge,
                format!(
                    "code length {} exceeds MAX_BAREMETAL_CODE_BYTES ({})",
                    code_bytes.len(),
                    MAX_BAREMETAL_CODE_BYTES
                ),
            ));
        }

        let observed_b3 = *blake3::hash(code_bytes).as_bytes();
        let digest_ok = match source_kind {
            #[cfg(any(test, feature = "unadmitted-raw-images"))]
            VerifiedImageSourceKind::RawCodeArtifact => {
                ct_root_eq(&observed_b3, code_blake3) && ct_root_eq(&observed_b3, artifact_blake3)
            }
            VerifiedImageSourceKind::NpkgContainer => ct_root_eq(&observed_b3, code_blake3),
        };
        if !digest_ok {
            return Err(BareMetalHotswapError::from_wx_core(
                WxHotswapError::BytesHashMismatch,
                "VerifiedBareMetalCodeImage code bytes digest mismatch before staging",
            ));
        }

        let code_len_u64 = u64::try_from(code_bytes.len()).map_err(|_| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::CodeImageTooLarge,
                "code_len overflows u64",
            )
        })?;
        let num_pages = BareMetalAdmissionLoader::required_pages_4k(code_len_u64)?;
        let descriptor = wx_begin_stage(base_vaddr, num_pages, code_len_u64, next_gen)
            .map_err(|e| BareMetalHotswapError::from_wx_core(e, "wx_begin_stage failed"))?;

        self.ensure_disjoint_from_revoked(descriptor)?;

        let backing_len_u64 = num_pages.checked_mul(WX_PAGE_SIZE_4K).ok_or_else(|| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::PageCountOverflow,
                "page backing byte size overflow",
            )
        })?;
        let backing_len = usize::try_from(backing_len_u64).map_err(|_| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::CodeImageTooLarge,
                "page backing byte size overflows usize",
            )
        })?;
        let mut page_backing = vec![0u8; backing_len];
        page_backing[..code_bytes.len()].copy_from_slice(code_bytes);

        Ok(ManagedWxSlot {
            descriptor,
            page_backing,
            code_len_usize: code_bytes.len(),
            expected_code_blake3: *code_blake3,
            expected_artifact_blake3: *artifact_blake3,
            expected_capability_blake3: *capability_blake3,
            slot_binding_blake3: *slot_binding_blake3,
            source_kind: *source_kind,
        })
    }

    /// Stages a [`VerifiedBareMetalCodeImage`] into `RwNx` pages at `base_vaddr` for `next_gen`.
    pub fn stage_verified_image(
        &self,
        image: &VerifiedBareMetalCodeImage,
        base_vaddr: u64,
        next_gen: u64,
    ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
        self.stage_code_pages(image, base_vaddr, next_gen)
    }

    /// Verifies BOTH formal admission (`AdmissionCapability` + unconditional artifact,
    /// capability, and slot-binding digest match) AND the exact BLAKE3 digest of the bytes
    /// currently residing in the staged `RwNx` buffer (zero double-fetch TOCTOU!), then seals
    /// the slot to `PagePermState::RxClean` via [`wx_seal_rx_after_verify`].
    pub fn seal_rx_after_verify(
        &self,
        staged: ManagedWxSlot,
        capability: Option<&AdmissionCapability>,
    ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
        let ManagedWxSlot {
            descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            expected_artifact_blake3,
            expected_capability_blake3,
            slot_binding_blake3,
            source_kind,
        } = staged;

        let admission_ok = match capability {
            None => false,
            Some(cap) => match AdmissionSlotBinding::from_capability(cap) {
                Err(_) => false,
                Ok(binding) => {
                    let artifact_ok =
                        ct_root_eq(&cap.identities().artifact_blake3, &expected_artifact_blake3);
                    let cap_ok = ct_root_eq(&cap.capability_blake3(), &expected_capability_blake3);
                    let binding_ok =
                        ct_root_eq(&binding.slot_binding_blake3(), &slot_binding_blake3);
                    artifact_ok && cap_ok && binding_ok
                }
            },
        };

        let staged_code = &page_backing[..code_len_usize];
        let observed_hash = *blake3::hash(staged_code).as_bytes();
        let bytes_hash_matched = match source_kind {
            #[cfg(any(test, feature = "unadmitted-raw-images"))]
            VerifiedImageSourceKind::RawCodeArtifact => {
                ct_root_eq(&observed_hash, &expected_code_blake3)
                    && ct_root_eq(&observed_hash, &expected_artifact_blake3)
            }
            VerifiedImageSourceKind::NpkgContainer => {
                ct_root_eq(&observed_hash, &expected_code_blake3)
            }
        };

        let sealed_descriptor =
            wx_seal_rx_after_verify(descriptor, admission_ok, bytes_hash_matched).map_err(|e| {
                BareMetalHotswapError::from_wx_core(e, "wx_seal_rx_after_verify failed")
            })?;

        Ok(ManagedWxSlot {
            descriptor: sealed_descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            expected_artifact_blake3,
            expected_capability_blake3,
            slot_binding_blake3,
            source_kind,
        })
    }

    /// Seals a staged `RwNx` bare-metal slot to `RxClean` strictly via a linear [`SealPermit`]
    /// minted from [`NpkgV3Admitted::mint_seal_permit`] PLUS verified [`AdmissionCapability`]
    /// binding parity (delegating directly to [`wx_seal_rx_with_permit`]).
    ///
    /// Raw bytes cannot be passed in place of `&SealPermit`:
    /// ```compile_fail,E0308
    /// use noble_embed::baremetal_hotswap::{BareMetalWxDispatcher, ManagedWxSlot};
    /// use noble_verify_core::evidence::AdmissionCapability;
    /// fn raw_bytes_rejected(d: &BareMetalWxDispatcher, staged: ManagedWxSlot, cap: &AdmissionCapability) {
    ///     let _ = d.seal_rx_with_permit(staged, &[0xc3u8][..], cap);
    /// }
    /// ```
    pub fn seal_rx_with_permit(
        &self,
        staged: ManagedWxSlot,
        permit: &SealPermit,
        capability: &AdmissionCapability,
    ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
        let ManagedWxSlot {
            descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            expected_artifact_blake3,
            expected_capability_blake3,
            slot_binding_blake3,
            source_kind,
        } = staged;

        let binding = AdmissionSlotBinding::from_capability(capability).map_err(|e| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::AdmissionBindingFailed,
                format!("AdmissionSlotBinding derivation failed: {e}"),
            )
        })?;
        let cap_matches = ct_root_eq(
            &capability.identities().artifact_blake3,
            &expected_artifact_blake3,
        ) && ct_root_eq(&capability.capability_blake3(), &expected_capability_blake3)
            && ct_root_eq(&binding.slot_binding_blake3(), &slot_binding_blake3);
        if !cap_matches {
            return Err(BareMetalHotswapError::from_wx_core(
                WxHotswapError::AdmissionNotVerified,
                "seal_rx_with_permit capability binding disagrees with staged slot",
            ));
        }

        let staged_code = &page_backing[..code_len_usize];
        if !ct_root_eq(permit.exec_image_blake3(), &expected_code_blake3) {
            return Err(BareMetalHotswapError::from_wx_core(
                WxHotswapError::BytesHashMismatch,
                "SealPermit exec_image_blake3 disagrees with staged slot expected_code_blake3",
            ));
        }
        let sealed_descriptor = wx_seal_rx_with_permit(descriptor, permit, staged_code)
            .map_err(|e| BareMetalHotswapError::from_wx_core(e, "wx_seal_rx_with_permit failed"))?;

        Ok(ManagedWxSlot {
            descriptor: sealed_descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            expected_artifact_blake3,
            expected_capability_blake3,
            slot_binding_blake3,
            source_kind,
        })
    }

    /// Records hardware TLB / I-cache synchronization (`invlpg`/CR3/`ISB`/`FENCE.I`) for a
    /// sealed slot. `flush` must be the [`IcacheFlushWitness`] of an exec-memory port seal of
    /// exactly this slot's bytes (same length and BLAKE3), checked by
    /// [`wx_mark_tlb_flushed_with_witness`]; the unwitnessed transition is no longer reachable
    /// from here (audit F4).
    ///
    /// ```compile_fail,E0061
    /// use noble_embed::baremetal_hotswap::{BareMetalWxDispatcher, ManagedWxSlot};
    /// fn unwitnessed(d: &BareMetalWxDispatcher, sealed: ManagedWxSlot) {
    ///     // No I-cache witness: E0061 (wrong number of arguments).
    ///     let _ = d.mark_tlb_flushed(sealed);
    /// }
    /// ```
    pub fn mark_tlb_flushed(
        &self,
        sealed: ManagedWxSlot,
        flush: &IcacheFlushWitness,
    ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
        let ManagedWxSlot {
            descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            expected_artifact_blake3,
            expected_capability_blake3,
            slot_binding_blake3,
            source_kind,
        } = sealed;

        if noble_verified_cores::embed_core::check_icache_witness_matches_seal(
            true,
            ct_root_eq(&flush.code_blake3(), &expected_code_blake3),
            code_len_usize as u64,
            flush.byte_len() as u64,
        )
        .is_err()
        {
            return Err(BareMetalHotswapError::from_wx_core(
                WxHotswapError::BytesHashMismatch,
                "Verus-verified I-cache flush witness mismatch",
            ));
        }
        let flushed_descriptor =
            wx_mark_tlb_flushed_with_witness(descriptor, flush, &expected_code_blake3).map_err(
                |e| BareMetalHotswapError::from_wx_core(e, "wx_mark_tlb_flushed_with_witness failed"),
            )?;

        Ok(ManagedWxSlot {
            descriptor: flushed_descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            expected_artifact_blake3,
            expected_capability_blake3,
            slot_binding_blake3,
            source_kind,
        })
    }

    /// Installs the initial `RxClean`, admission-verified, hash-matched, TLB-flushed slot as the
    /// active dispatch slot (`gen 1` or initial generation), rejecting any overlap with
    /// previously revoked `P=0` guard ranges (`E_BAREMETAL_REVOKED_RANGE_REUSE`).
    pub fn install_initial_active(
        &mut self,
        ready: ManagedWxSlot,
    ) -> Result<WxPageSlot, BareMetalHotswapError> {
        if self.active.is_some() {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::ActiveSlotAlreadyInstalled,
                "active slot is already installed; use commit_hotswap for atomic replacement",
            ));
        }
        self.ensure_disjoint_from_revoked(ready.descriptor)?;
        wx_can_execute(ready.descriptor).map_err(|e| {
            BareMetalHotswapError::from_wx_core(e, "install_initial_active wx_can_execute failed")
        })?;
        let installed = ready.descriptor;
        self.active = Some(ready);
        Ok(installed)
    }

    /// Atomically swaps the active slot to `ready_staged` via [`wx_commit_hotswap`], enforcing
    /// address disjointness against BOTH `active` and every entry in `revoked_history`
    /// (`E_BAREMETAL_REVOKED_RANGE_REUSE`), revoking the previous active slot to
    /// `PagePermState::Revoked` (`P=0` guard page), and verifying [`wx_can_execute`] on the
    /// newly active slot.
    pub fn commit_hotswap(
        &mut self,
        ready_staged: ManagedWxSlot,
    ) -> Result<BareMetalHotSwapReceipt, BareMetalHotswapError> {
        let active_ref = self.active.as_ref().ok_or_else(|| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::NoActiveSlot,
                "cannot commit hot-swap without an active slot",
            )
        })?;

        if self.revoked_history.len() >= MAX_REVOKED_SLOT_HISTORY {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::RevokedHistoryFull,
                "revoked guard-page slot history reached MAX_REVOKED_SLOT_HISTORY",
            ));
        }

        self.ensure_disjoint_from_revoked(ready_staged.descriptor)?;

        let (new_active_desc, revoked_old_desc) =
            wx_commit_hotswap(active_ref.descriptor, ready_staged.descriptor)
                .map_err(|e| BareMetalHotswapError::from_wx_core(e, "wx_commit_hotswap failed"))?;

        wx_can_execute(new_active_desc).map_err(|e| {
            BareMetalHotswapError::from_wx_core(e, "post-commit wx_can_execute failed")
        })?;

        let ManagedWxSlot {
            descriptor: _,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            expected_artifact_blake3,
            expected_capability_blake3,
            slot_binding_blake3,
            source_kind,
        } = ready_staged;

        self.revoked_history.push(revoked_old_desc);
        self.active = Some(ManagedWxSlot {
            descriptor: new_active_desc,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            expected_artifact_blake3,
            expected_capability_blake3,
            slot_binding_blake3,
            source_kind,
        });

        Ok(BareMetalHotSwapReceipt {
            new_active: new_active_desc,
            revoked_old: revoked_old_desc,
            new_code_blake3: expected_code_blake3,
            new_artifact_blake3: expected_artifact_blake3,
            new_slot_binding_blake3: slot_binding_blake3,
        })
    }

    /// Checks whether a given [`WxPageSlot`] descriptor is executable via [`wx_can_execute`].
    pub fn verify_slot_executable(&self, slot: WxPageSlot) -> Result<(), BareMetalHotswapError> {
        wx_can_execute(slot)
            .map_err(|e| BareMetalHotswapError::from_wx_core(e, "wx_can_execute failed"))
    }

    /// Checks whether the currently active slot is executable via [`wx_can_execute`].
    pub fn verify_active_executable(&self) -> Result<WxPageSlot, BareMetalHotswapError> {
        let active_ref = self.active.as_ref().ok_or_else(|| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::NoActiveSlot,
                "no active bare-metal W^X slot installed",
            )
        })?;
        self.verify_slot_executable(active_ref.descriptor)?;
        Ok(active_ref.descriptor)
    }
}

