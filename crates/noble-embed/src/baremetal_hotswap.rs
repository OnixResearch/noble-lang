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
//! - Hardware TLB / instruction-cache synchronization (`wx_mark_tlb_flushed`) is strictly required
//!   after sealing `RxClean` and before execution or atomic hot-swap commit (`wx_commit_hotswap`).
//! - Old active slots are atomically transitioned to `PagePermState::Revoked` (`P=0` guard page)
//!   on commit and can NEVER be executed again.

use alloc::{format, string::String, vec, vec::Vec};
use core::fmt;

use noble_pcc_elf_core::wx_hotswap_core::{
    wx_begin_stage, wx_can_execute, wx_commit_hotswap, wx_mark_tlb_flushed,
    wx_seal_rx_after_verify, PagePermState, WxHotswapError, WxPageSlot, WX_MAX_PAGES,
    WX_PAGE_SIZE_4K,
};
use noble_verify_core::evidence::{AdmissionCapability, AdmissionSlotBinding};
use noble_verify_core::npkg_core::{verify_npkg_container_bytes, NpkgCoreAuth};
use noble_verify_core::pqc_lms::ct_root_eq;

/// Maximum number of revoked guard-page descriptors retained in [`BareMetalWxDispatcher`].
pub const MAX_REVOKED_SLOT_HISTORY: usize = 256;

/// Maximum staged code size permitted in bare-metal dispatch (`16 MiB`, 4096 pages).
pub const MAX_BAREMETAL_CODE_BYTES: usize = 16 * 1024 * 1024;

/// Exhaustive machine-readable error kind for bare-metal W^X admission & hot-swap operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BareMetalHotswapErrorKind {
    NpkgVerificationFailed,
    AdmissionBindingFailed,
    ArtifactDigestMismatch,
    SpecIdMismatch,
    EmptyCodeImage,
    CodeImageTooLarge,
    PageCountOverflow,
    NoActiveSlot,
    ActiveSlotAlreadyInstalled,
    RevokedHistoryFull,
    WxCore(WxHotswapError),
}

impl BareMetalHotswapErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::NpkgVerificationFailed => "E_BM_WX_NPKG_VERIFY_FAILED",
            Self::AdmissionBindingFailed => "E_BM_WX_ADMISSION_BINDING_FAILED",
            Self::ArtifactDigestMismatch => "E_BM_WX_ARTIFACT_DIGEST_MISMATCH",
            Self::SpecIdMismatch => "E_BM_WX_SPEC_ID_MISMATCH",
            Self::EmptyCodeImage => "E_BM_WX_EMPTY_CODE_IMAGE",
            Self::CodeImageTooLarge => "E_BM_WX_CODE_IMAGE_TOO_LARGE",
            Self::PageCountOverflow => "E_BM_WX_PAGE_COUNT_OVERFLOW",
            Self::NoActiveSlot => "E_BM_WX_NO_ACTIVE_SLOT",
            Self::ActiveSlotAlreadyInstalled => "E_BM_WX_ACTIVE_ALREADY_INSTALLED",
            Self::RevokedHistoryFull => "E_BM_WX_REVOKED_HISTORY_FULL",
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

/// Sealed, authenticated bare-metal executable code image minted SOLELY by
/// [`BareMetalAdmissionLoader::load_verified_npkg`] (private fields, ZERO `Deserialize`,
/// ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedBareMetalCodeImage {
    code_bytes: Vec<u8>,
    exec_text_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    spec_id: [u8; 32],
    capability_blake3: [u8; 32],
    slot_binding_blake3: [u8; 32],
}

impl VerifiedBareMetalCodeImage {
    pub fn code_bytes(&self) -> &[u8] {
        &self.code_bytes
    }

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

/// Pure `#![no_std]` zero-POSIX bare-metal loader authenticating `.npkg` containers against
/// a sealed [`AdmissionCapability`].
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

    /// Verifies an `.npkg` binary container in pure `#![no_std]` RAM and binds its executable
    /// text to an authorized [`AdmissionCapability`].
    pub fn load_verified_npkg(
        npkg_bytes: &[u8],
        auth: &NpkgCoreAuth<'_>,
        capability: &AdmissionCapability,
    ) -> Result<VerifiedBareMetalCodeImage, BareMetalHotswapError> {
        let view = verify_npkg_container_bytes(npkg_bytes, auth).map_err(|e| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::NpkgVerificationFailed,
                format!("npkg container verification failed: {e}"),
            )
        })?;

        let slot_binding = AdmissionSlotBinding::from_capability(capability).map_err(|e| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::AdmissionBindingFailed,
                format!("AdmissionSlotBinding derivation failed: {e}"),
            )
        })?;

        let cap_ids = capability.identities();
        if !ct_root_eq(view.artifact_blake3(), &cap_ids.artifact_blake3) {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::ArtifactDigestMismatch,
                "npkg artifact_blake3 disagrees with AdmissionCapability.identities.artifact_blake3",
            ));
        }

        if let Some(expected_spec_id) = cap_ids.spec_id {
            if !ct_root_eq(view.spec_id(), &expected_spec_id) {
                return Err(BareMetalHotswapError::new(
                    BareMetalHotswapErrorKind::SpecIdMismatch,
                    "npkg spec_id disagrees with AdmissionCapability.identities.spec_id",
                ));
            }
        }

        let exec_slice = view.exec_text_slice();
        if exec_slice.is_empty() {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::EmptyCodeImage,
                "npkg exec_text section is empty",
            ));
        }
        if exec_slice.len() > MAX_BAREMETAL_CODE_BYTES {
            return Err(BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::CodeImageTooLarge,
                format!(
                    "npkg exec_text length {} exceeds MAX_BAREMETAL_CODE_BYTES ({})",
                    exec_slice.len(),
                    MAX_BAREMETAL_CODE_BYTES
                ),
            ));
        }

        let actual_exec_b3 = *blake3::hash(exec_slice).as_bytes();
        if !ct_root_eq(&actual_exec_b3, view.exec_text_blake3()) {
            return Err(BareMetalHotswapError::from_wx_core(
                WxHotswapError::BytesHashMismatch,
                "recomputed exec_text BLAKE3 mismatch",
            ));
        }

        Ok(VerifiedBareMetalCodeImage {
            code_bytes: exec_slice.to_vec(),
            exec_text_blake3: actual_exec_b3,
            artifact_blake3: *view.artifact_blake3(),
            spec_id: *view.spec_id(),
            capability_blake3: capability.capability_blake3(),
            slot_binding_blake3: slot_binding.slot_binding_blake3(),
        })
    }
}

/// Private-field managed W^X code-page slot backing [`BareMetalWxDispatcher`]
/// (ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManagedWxSlot {
    descriptor: WxPageSlot,
    page_backing: Vec<u8>,
    code_len_usize: usize,
    expected_code_blake3: [u8; 32],
    artifact_blake3: Option<[u8; 32]>,
    slot_binding_blake3: Option<[u8; 32]>,
}

impl ManagedWxSlot {
    pub const fn descriptor(&self) -> WxPageSlot {
        self.descriptor
    }

    pub const fn perm(&self) -> PagePermState {
        self.descriptor.perm
    }

    pub const fn generation(&self) -> u64 {
        self.descriptor.generation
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

    pub const fn artifact_blake3(&self) -> Option<[u8; 32]> {
        self.artifact_blake3
    }

    pub const fn slot_binding_blake3(&self) -> Option<[u8; 32]> {
        self.slot_binding_blake3
    }

    #[cfg(test)]
    pub(crate) fn tamper_staged_byte_for_test(&mut self, offset: usize) {
        if offset < self.code_len_usize {
            self.page_backing[offset] ^= 0x01u8;
        }
    }
}

/// Sealed atomic hot-swap commit receipt returned by [`BareMetalWxDispatcher::commit_hotswap`]
/// (private fields, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BareMetalHotSwapReceipt {
    new_active: WxPageSlot,
    revoked_old: WxPageSlot,
    new_code_blake3: [u8; 32],
    new_slot_binding_blake3: Option<[u8; 32]>,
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

    pub const fn new_slot_binding_blake3(&self) -> Option<[u8; 32]> {
        self.new_slot_binding_blake3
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

    /// Stages `code_bytes` into a freshly allocated 4 KiB-aligned `RwNx` slot via
    /// [`wx_begin_stage`].
    pub fn stage_code_pages(
        &self,
        base_vaddr: u64,
        code_bytes: &[u8],
        expected_code_blake3: [u8; 32],
        artifact_blake3: Option<[u8; 32]>,
        next_gen: u64,
    ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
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
        let code_len_u64 = u64::try_from(code_bytes.len()).map_err(|_| {
            BareMetalHotswapError::new(
                BareMetalHotswapErrorKind::CodeImageTooLarge,
                "code_len overflows u64",
            )
        })?;
        let num_pages = BareMetalAdmissionLoader::required_pages_4k(code_len_u64)?;
        let descriptor = wx_begin_stage(base_vaddr, num_pages, code_len_u64, next_gen)
            .map_err(|e| BareMetalHotswapError::from_wx_core(e, "wx_begin_stage failed"))?;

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
            expected_code_blake3,
            artifact_blake3,
            slot_binding_blake3: None,
        })
    }

    /// Stages a [`VerifiedBareMetalCodeImage`] into `RwNx` pages at `base_vaddr` for `next_gen`.
    pub fn stage_verified_image(
        &self,
        image: &VerifiedBareMetalCodeImage,
        base_vaddr: u64,
        next_gen: u64,
    ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
        let mut staged = self.stage_code_pages(
            base_vaddr,
            image.code_bytes(),
            *image.exec_text_blake3(),
            Some(*image.artifact_blake3()),
            next_gen,
        )?;
        staged.slot_binding_blake3 = Some(*image.slot_binding_blake3());
        Ok(staged)
    }

    /// Verifies BOTH formal admission (`AdmissionCapability` + artifact digest binding) AND the
    /// exact BLAKE3 digest of the bytes currently residing in the staged `RwNx` buffer (zero
    /// double-fetch TOCTOU!), then seals the slot to `PagePermState::RxClean` via
    /// [`wx_seal_rx_after_verify`].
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
            artifact_blake3,
            slot_binding_blake3: existing_binding,
        } = staged;

        let (admission_ok, resolved_binding) = match capability {
            None => (false, existing_binding),
            Some(cap) => match AdmissionSlotBinding::from_capability(cap) {
                Err(_) => (false, existing_binding),
                Ok(binding) => {
                    let artifact_ok = match artifact_blake3 {
                        Some(expected_art) => {
                            ct_root_eq(&cap.identities().artifact_blake3, &expected_art)
                        }
                        None => true,
                    };
                    (artifact_ok, Some(binding.slot_binding_blake3()))
                }
            },
        };

        let staged_code = &page_backing[..code_len_usize];
        let observed_hash = *blake3::hash(staged_code).as_bytes();
        let bytes_hash_matched = ct_root_eq(&observed_hash, &expected_code_blake3);

        let sealed_descriptor =
            wx_seal_rx_after_verify(descriptor, admission_ok, bytes_hash_matched).map_err(|e| {
                BareMetalHotswapError::from_wx_core(e, "wx_seal_rx_after_verify failed")
            })?;

        Ok(ManagedWxSlot {
            descriptor: sealed_descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            artifact_blake3,
            slot_binding_blake3: resolved_binding,
        })
    }

    /// Records hardware TLB / icache synchronization (`invlpg`/CR3/`ISB`/`FENCE.I`) via
    /// [`wx_mark_tlb_flushed`].
    pub fn mark_tlb_flushed(
        &self,
        sealed: ManagedWxSlot,
    ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
        let ManagedWxSlot {
            descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            artifact_blake3,
            slot_binding_blake3,
        } = sealed;

        let flushed_descriptor = wx_mark_tlb_flushed(descriptor)
            .map_err(|e| BareMetalHotswapError::from_wx_core(e, "wx_mark_tlb_flushed failed"))?;

        Ok(ManagedWxSlot {
            descriptor: flushed_descriptor,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            artifact_blake3,
            slot_binding_blake3,
        })
    }

    /// Installs the initial `RxClean`, admission-verified, hash-matched, TLB-flushed slot as the
    /// active dispatch slot (`gen 1` or initial generation).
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
        wx_can_execute(ready.descriptor).map_err(|e| {
            BareMetalHotswapError::from_wx_core(e, "install_initial_active wx_can_execute failed")
        })?;
        let installed = ready.descriptor;
        self.active = Some(ready);
        Ok(installed)
    }

    /// Atomically swaps the active slot to `ready_staged` via [`wx_commit_hotswap`], revoking the
    /// previous active slot to `PagePermState::Revoked` (`P=0` guard page) and verifying
    /// [`wx_can_execute`] on the newly active slot.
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
            artifact_blake3,
            slot_binding_blake3,
        } = ready_staged;

        self.revoked_history.push(revoked_old_desc);
        self.active = Some(ManagedWxSlot {
            descriptor: new_active_desc,
            page_backing,
            code_len_usize,
            expected_code_blake3,
            artifact_blake3,
            slot_binding_blake3,
        });

        Ok(BareMetalHotSwapReceipt {
            new_active: new_active_desc,
            revoked_old: revoked_old_desc,
            new_code_blake3: expected_code_blake3,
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

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeMap;
    use alloc::string::ToString;
    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        LeakagePolicyEvidence, LeakagePolicyKind, ProofScope, PropertyStatus, ReleaseProfile,
        ResearchEvidence, ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption,
        TheoremRef,
    };
    use noble_verify_core::npkg_core::{
        NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
        NPKG_MAGIC, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
        ResourceUnit,
    };

    fn align_up(v: usize, align: usize) -> usize {
        (v + align - 1) / align * align
    }

    fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
        let mut e = [0u8; 128];
        e[..name.len()].copy_from_slice(name.as_bytes());
        e[64..68].copy_from_slice(&off.to_le_bytes());
        e[68..72].copy_from_slice(&size.to_le_bytes());
        e[72..76].copy_from_slice(&stack.to_le_bytes());
        e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
        e
    }

    fn build_minimal_npkg(
        spec_id: [u8; 32],
        exec_text: &[u8],
        payload: &[u8],
        sym_name: &str,
    ) -> Vec<u8> {
        let sym = make_symtab_entry(
            sym_name,
            0,
            u32::try_from(exec_text.len()).expect("exec_text fits u32"),
            64,
            "x86_64-baseline",
        );
        let metadata = br#"{"schema":"npkg-metadata/v1"}"#;
        let mut out = vec![0u8; NPKG_HEADER_SIZE];
        let symtab_off = out.len() as u64;
        out.extend_from_slice(&sym);
        let metadata_off = align_up(out.len(), 8);
        out.resize(metadata_off, 0);
        out.extend_from_slice(metadata);
        let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
        out.resize(exec_text_off, 0);
        out.extend_from_slice(exec_text);
        let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
        out.resize(payload_off, 0);
        out.extend_from_slice(payload);

        let total_len = out.len() as u64;
        let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
        let contract_id = *blake3::hash(b"bm-wx-contract-id").as_bytes();
        let abi_id = *blake3::hash(b"bm-wx-abi-id").as_bytes();
        let payload_b3 = *blake3::hash(payload).as_bytes();
        let symtab_b3 = *blake3::hash(&sym).as_bytes();
        let meta_b3 = *blake3::hash(metadata).as_bytes();
        let exec_b3 = *blake3::hash(exec_text).as_bytes();
        let empty_b3 = *blake3::hash(&[]).as_bytes();

        out[0..8].copy_from_slice(&NPKG_MAGIC);
        out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
        out[12..16].copy_from_slice(&flags.to_le_bytes());
        out[16..48].copy_from_slice(&spec_id);
        out[48..80].copy_from_slice(&contract_id);
        out[80..112].copy_from_slice(&abi_id);
        out[112..144].copy_from_slice(&payload_b3);
        out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
        out[152..156].copy_from_slice(&1u32.to_le_bytes());
        out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
        out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
        out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
        out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
        out[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
        out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
        out[240..248].copy_from_slice(&total_len.to_le_bytes());
        out[256..288].copy_from_slice(&symtab_b3);
        out[288..320].copy_from_slice(&meta_b3);
        out[320..352].copy_from_slice(&payload_b3);
        out[352..384].copy_from_slice(&exec_b3);
        out[384..416].copy_from_slice(&empty_b3);
        out[416..448].copy_from_slice(&empty_b3);
        let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        out[480..512].copy_from_slice(&hdr_b3);
        out
    }

    fn mint_admitted_capability(
        kernel_name: &str,
        spec_id: [u8; 32],
        artifact_blake3: [u8; 32],
    ) -> AdmissionCapability {
        let checker_digest = *blake3::hash(b"noble-bm-wx-checker-v1").as_bytes();
        let policy = ConsumerAdmissionPolicy::strict(checker_digest).expect("strict policy");
        let auth = policy
            .mint_verified_authority(*blake3::hash(b"noble-bm-wx-stmt").as_bytes())
            .expect("mint authority");
        let thm = |name: &str| {
            TheoremRef::new("NobleBareMetalWx", name, [0x42u8; 32]).expect("valid theorem ref")
        };

        let mut params = BTreeMap::new();
        params.insert(
            "n".to_string(),
            InputParamRange {
                min: 0,
                max: Some(4096),
            },
        );
        let dom = InputDomain::new("len_n", params).expect("domain");
        let exec_bound = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom,
            BoundExpr::Linear {
                coeff: 8,
                var: "n".to_string(),
                offset: 32,
            },
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "NobleBareMetalWx.insn_bound",
        )
        .expect("exec bound");

        let stack_dom = InputDomain::new("const_stack", BTreeMap::new()).expect("stack domain");
        let stack_bound = ProvenBound::new(
            ResourceUnit::StackBytes,
            stack_dom,
            BoundExpr::Const(64),
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::StaticPeakStackBytes,
            "NobleBareMetalWx.stack_bound",
        )
        .expect("stack bound");

        let evidence = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: kernel_name.to_string(),
                artifact_blake3,
                source_ssa_blake3: *blake3::hash(b"bm-wx-ssa").as_bytes(),
                spec_id: Some(spec_id),
                checker_digest,
                statement_authority: auth,
            },
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry_ok")),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(thm("ret_ok")),
                final_memory: CallerVisibleMemoryObligations {
                    output_bytes_match_source: PropertyStatus::Established(thm("out_ok")),
                    preservation_outside_write_footprint: PropertyStatus::Established(thm("pres_ok")),
                    private_frame_extent: PropertyStatus::Established(thm("frame_ok")),
                    stack_safety: PropertyStatus::Established(thm("stack_ok")),
                    return_slot_integrity: PropertyStatus::Established(thm("slot_ok")),
                    region_frame_disjointness: PropertyStatus::Established(thm("disj_ok")),
                    stack_bound: PropertyStatus::Established(stack_bound),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id,
                    behavioral_spec_ref: thm("spec_ok"),
                }),
                termination: PropertyStatus::Established(thm("term_ok")),
                execution_bound: ResourceEvidence::proven(exec_bound),
                access_safety: PropertyStatus::Established(thm("acc_ok")),
                abi_restoration: PropertyStatus::Established(thm("abi_ok")),
                leakage: Some(LeakagePolicyEvidence {
                    policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                    theorem_ref: thm("ct_ok"),
                }),
            },
        )
        .expect("research evidence");

        policy
            .authorize(&evidence, ReleaseProfile::CallableCallee)
            .expect("authorized capability")
    }

    fn load_fixture_image(
        spec_id: [u8; 32],
        exec_text: &[u8],
        payload: &[u8],
        sym_name: &str,
    ) -> (VerifiedBareMetalCodeImage, AdmissionCapability) {
        let npkg = build_minimal_npkg(spec_id, exec_text, payload, sym_name);
        let exec_b3 = *blake3::hash(exec_text).as_bytes();
        let art_b3 = *blake3::hash(payload).as_bytes();
        let cap = mint_admitted_capability(sym_name, spec_id, art_b3);
        let img = BareMetalAdmissionLoader::load_verified_npkg(
            &npkg,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: exec_b3,
                expected_artifact_blake3: Some(art_b3),
            },
            &cap,
        )
        .expect("load_verified_npkg succeeds");
        (img, cap)
    }

    #[test]
    fn positive_zero_posix_baremetal_wx_hotswap_gen1_to_gen2() {
        let spec_id = *blake3::hash(b"noble-bm-wx-spec-v1").as_bytes();
        let code_v1 = [0x48u8, 0x31, 0xc0, 0xc3]; // xor rax, rax; ret
        let code_v2 = [0xb8u8, 0x2a, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 42; ret

        let (img_v1, cap_v1) = load_fixture_image(spec_id, &code_v1, b"elf-payload-v1", "k_v1");
        let (img_v2, cap_v2) = load_fixture_image(spec_id, &code_v2, b"elf-payload-v2", "k_v2");

        let mut dispatcher = BareMetalWxDispatcher::new();

        // Install v1 at 0x10_0000 (gen 1): RwNx -> RxClean -> TLB flushed -> Active
        let staged_v1 = dispatcher
            .stage_verified_image(&img_v1, 0x10_0000, 1)
            .expect("stage v1");
        assert_eq!(staged_v1.perm(), PagePermState::RwNx);
        assert!(!staged_v1.descriptor().admission_verified);
        assert!(!staged_v1.descriptor().bytes_hash_matched);
        assert!(!staged_v1.descriptor().tlb_flushed);

        let sealed_v1 = dispatcher
            .seal_rx_after_verify(staged_v1, Some(&cap_v1))
            .expect("seal v1 RxClean");
        assert_eq!(sealed_v1.perm(), PagePermState::RxClean);
        assert!(sealed_v1.descriptor().admission_verified);
        assert!(sealed_v1.descriptor().bytes_hash_matched);
        assert!(!sealed_v1.descriptor().tlb_flushed);

        let flushed_v1 = dispatcher
            .mark_tlb_flushed(sealed_v1)
            .expect("flush TLB v1");
        assert!(flushed_v1.descriptor().tlb_flushed);

        let active_v1 = dispatcher
            .install_initial_active(flushed_v1)
            .expect("install gen 1");
        assert_eq!(active_v1.generation, 1);
        assert_eq!(dispatcher.verify_active_executable(), Ok(active_v1));

        // Stage & commit v2 at disjoint 4 KiB-aligned page 0x10_1000 (gen 2)
        let staged_v2 = dispatcher
            .stage_verified_image(&img_v2, 0x10_1000, 2)
            .expect("stage v2");
        assert_eq!(staged_v2.perm(), PagePermState::RwNx);

        let sealed_v2 = dispatcher
            .seal_rx_after_verify(staged_v2, Some(&cap_v2))
            .expect("seal v2 RxClean");
        let flushed_v2 = dispatcher
            .mark_tlb_flushed(sealed_v2)
            .expect("flush TLB v2");

        let receipt = dispatcher
            .commit_hotswap(flushed_v2)
            .expect("atomic hot-swap gen 1 -> 2");
        assert_eq!(receipt.new_active().generation, 2);
        assert_eq!(receipt.new_active().base_vaddr, 0x10_1000);
        assert_eq!(receipt.new_active().perm, PagePermState::RxClean);
        assert_eq!(receipt.revoked_old().generation, 1);
        assert_eq!(receipt.revoked_old().base_vaddr, 0x10_0000);
        assert_eq!(receipt.revoked_old().perm, PagePermState::Revoked);
        assert_eq!(receipt.new_code_blake3(), img_v2.exec_text_blake3());
        assert_eq!(
            receipt.new_slot_binding_blake3(),
            Some(*img_v2.slot_binding_blake3())
        );
        assert_eq!(
            dispatcher.verify_active_executable(),
            Ok(receipt.new_active())
        );
        assert_eq!(dispatcher.revoked_slots(), &[receipt.revoked_old()]);
    }

    #[test]
    fn negative_1_unverified_admission_rejected_fail_closed() {
        let spec_id = *blake3::hash(b"noble-bm-wx-neg1").as_bytes();
        let code_v1 = [0x90u8, 0xc3];
        let (img_v1, _cap_v1) = load_fixture_image(spec_id, &code_v1, b"payload-neg1", "k_neg1");

        let dispatcher = BareMetalWxDispatcher::new();
        let staged = dispatcher
            .stage_verified_image(&img_v1, 0x20_0000, 1)
            .expect("stage ok");

        // Attempting to seal RxClean without AdmissionCapability fails closed.
        let err = dispatcher
            .seal_rx_after_verify(staged, None)
            .expect_err("unverified admission must fail closed");
        assert_eq!(
            err.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::AdmissionNotVerified)
        );
        assert_eq!(err.code, "E_BM_WX_ADMISSION_NOT_VERIFIED");

        // Mismatched capability artifact_blake3 also fails closed.
        let wrong_cap =
            mint_admitted_capability("wrong", spec_id, *blake3::hash(b"other-payload").as_bytes());
        let staged2 = dispatcher
            .stage_verified_image(&img_v1, 0x20_0000, 1)
            .expect("stage2 ok");
        let err2 = dispatcher
            .seal_rx_after_verify(staged2, Some(&wrong_cap))
            .expect_err("wrong capability binding must fail closed");
        assert_eq!(
            err2.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::AdmissionNotVerified)
        );
    }

    #[test]
    fn negative_2_byte_hash_mismatch_rejected_fail_closed() {
        let spec_id = *blake3::hash(b"noble-bm-wx-neg2").as_bytes();
        let code_v1 = [0x90u8, 0x90, 0x90, 0xc3];
        let (img_v1, cap_v1) = load_fixture_image(spec_id, &code_v1, b"payload-neg2", "k_neg2");

        let dispatcher = BareMetalWxDispatcher::new();
        let mut staged = dispatcher
            .stage_verified_image(&img_v1, 0x21_0000, 1)
            .expect("stage ok");
        // 1-bit tamper inside staged RwNx page buffer before sealing!
        staged.tamper_staged_byte_for_test(0);

        let err = dispatcher
            .seal_rx_after_verify(staged, Some(&cap_v1))
            .expect_err("tampered staged bytes must fail closed");
        assert_eq!(
            err.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::BytesHashMismatch)
        );
        assert_eq!(err.code, "E_BM_WX_BYTES_HASH_MISMATCH");
    }

    #[test]
    fn negative_3_missing_tlb_flush_rejected_fail_closed() {
        let spec_id = *blake3::hash(b"noble-bm-wx-neg3").as_bytes();
        let (img_v1, cap_v1) = load_fixture_image(spec_id, &[0x90, 0xc3], b"payload-v1", "k_v1");
        let (img_v2, cap_v2) = load_fixture_image(spec_id, &[0x31, 0xc0, 0xc3], b"payload-v2", "k_v2");

        let mut dispatcher = BareMetalWxDispatcher::new();
        let sealed_v1 = dispatcher
            .seal_rx_after_verify(
                dispatcher
                    .stage_verified_image(&img_v1, 0x30_0000, 1)
                    .expect("stage v1"),
                Some(&cap_v1),
            )
            .expect("seal v1");

        // Cannot install or execute v1 before TLB flush.
        let err_exec = dispatcher
            .verify_slot_executable(sealed_v1.descriptor())
            .expect_err("unflushed slot must not execute");
        assert_eq!(
            err_exec.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::TlbNotFlushed)
        );
        assert_eq!(err_exec.code, "E_BM_WX_TLB_NOT_FLUSHED");

        let flushed_v1 = dispatcher.mark_tlb_flushed(sealed_v1).expect("flush v1");
        dispatcher
            .install_initial_active(flushed_v1)
            .expect("install v1");

        // Stage & seal v2, but skip mark_tlb_flushed -> commit_hotswap fails closed!
        let sealed_v2_unflushed = dispatcher
            .seal_rx_after_verify(
                dispatcher
                    .stage_verified_image(&img_v2, 0x30_1000, 2)
                    .expect("stage v2"),
                Some(&cap_v2),
            )
            .expect("seal v2");
        let err_commit = dispatcher
            .commit_hotswap(sealed_v2_unflushed)
            .expect_err("unflushed v2 commit must fail closed");
        assert_eq!(
            err_commit.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::TlbNotFlushed)
        );
        assert_eq!(err_commit.code, "E_BM_WX_TLB_NOT_FLUSHED");
    }

    #[test]
    fn negative_4_overlapping_active_and_staged_pages_rejected_fail_closed() {
        let spec_id = *blake3::hash(b"noble-bm-wx-neg4").as_bytes();
        // Multi-page v1 occupying 2 pages: [0x40_0000, 0x40_2000)
        let code_v1 = vec![0x90u8; 5000];
        let code_v2 = [0x90u8, 0xc3];
        let (img_v1, cap_v1) = load_fixture_image(spec_id, &code_v1, b"payload-v1-2p", "k_v1");
        let (img_v2, cap_v2) = load_fixture_image(spec_id, &code_v2, b"payload-v2-1p", "k_v2");

        let mut dispatcher = BareMetalWxDispatcher::new();
        let ready_v1 = dispatcher
            .mark_tlb_flushed(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_verified_image(&img_v1, 0x40_0000, 1)
                            .expect("stage v1"),
                        Some(&cap_v1),
                    )
                    .expect("seal v1"),
            )
            .expect("flush v1");
        assert_eq!(ready_v1.descriptor().num_pages, 2);
        dispatcher
            .install_initial_active(ready_v1)
            .expect("install v1");

        // Stage v2 at 0x40_1000 which aliases the second page of v1 [0x40_0000, 0x40_2000)!
        let ready_v2_overlap = dispatcher
            .mark_tlb_flushed(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_verified_image(&img_v2, 0x40_1000, 2)
                            .expect("stage v2 overlap"),
                        Some(&cap_v2),
                    )
                    .expect("seal v2 overlap"),
            )
            .expect("flush v2 overlap");

        let err = dispatcher
            .commit_hotswap(ready_v2_overlap)
            .expect_err("overlapping pages must fail closed");
        assert_eq!(
            err.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::SlotsNotDisjoint)
        );
        assert_eq!(err.code, "E_BM_WX_SLOTS_NOT_DISJOINT");
    }

    #[test]
    fn negative_5_generation_rollback_and_skip_rejected_fail_closed() {
        let spec_id = *blake3::hash(b"noble-bm-wx-neg5").as_bytes();
        let (img_v1, cap_v1) = load_fixture_image(spec_id, &[0x90, 0xc3], b"payload-v1", "k_v1");
        let (img_v2, cap_v2) = load_fixture_image(spec_id, &[0x31, 0xc0, 0xc3], b"payload-v2", "k_v2");

        let mut dispatcher = BareMetalWxDispatcher::new();
        let ready_v1 = dispatcher
            .mark_tlb_flushed(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_verified_image(&img_v1, 0x50_0000, 5)
                            .expect("stage gen 5"),
                        Some(&cap_v1),
                    )
                    .expect("seal gen 5"),
            )
            .expect("flush gen 5");
        dispatcher
            .install_initial_active(ready_v1)
            .expect("install gen 5");

        for bad_gen in [0u64, 4u64, 5u64, 7u64] {
            let ready_bad = dispatcher
                .mark_tlb_flushed(
                    dispatcher
                        .seal_rx_after_verify(
                            dispatcher
                                .stage_verified_image(&img_v2, 0x50_1000, bad_gen)
                                .expect("stage bad gen"),
                            Some(&cap_v2),
                        )
                        .expect("seal bad gen"),
                )
                .expect("flush bad gen");
            let err = dispatcher
                .commit_hotswap(ready_bad)
                .expect_err("non-monotone generation must fail closed");
            assert_eq!(
                err.kind,
                BareMetalHotswapErrorKind::WxCore(WxHotswapError::GenerationNotMonotone)
            );
            assert_eq!(err.code, "E_BM_WX_GENERATION_NOT_MONOTONE");
        }
    }

    #[test]
    fn negative_6_executing_revoked_old_slot_rejected_fail_closed() {
        let spec_id = *blake3::hash(b"noble-bm-wx-neg6").as_bytes();
        let (img_v1, cap_v1) = load_fixture_image(spec_id, &[0x90, 0xc3], b"payload-v1", "k_v1");
        let (img_v2, cap_v2) = load_fixture_image(spec_id, &[0x31, 0xc0, 0xc3], b"payload-v2", "k_v2");

        let mut dispatcher = BareMetalWxDispatcher::new();
        let ready_v1 = dispatcher
            .mark_tlb_flushed(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_verified_image(&img_v1, 0x60_0000, 1)
                            .expect("stage v1"),
                        Some(&cap_v1),
                    )
                    .expect("seal v1"),
            )
            .expect("flush v1");
        dispatcher
            .install_initial_active(ready_v1)
            .expect("install v1");

        let ready_v2 = dispatcher
            .mark_tlb_flushed(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_verified_image(&img_v2, 0x60_1000, 2)
                            .expect("stage v2"),
                        Some(&cap_v2),
                    )
                    .expect("seal v2"),
            )
            .expect("flush v2");
        let receipt = dispatcher
            .commit_hotswap(ready_v2)
            .expect("hot-swap v1 -> v2");

        let revoked_old = receipt.revoked_old();
        assert_eq!(revoked_old.perm, PagePermState::Revoked);

        // Attempting to execute the revoked old slot MUST fail closed!
        let err = dispatcher
            .verify_slot_executable(revoked_old)
            .expect_err("revoked old slot must never execute");
        assert_eq!(
            err.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::SlotRevoked)
        );
        assert_eq!(err.code, "E_BM_WX_SLOT_REVOKED");

        // Attempting to re-seal or TLB-flush a revoked slot also fails closed!
        assert_eq!(
            wx_seal_rx_after_verify(revoked_old, true, true),
            Err(WxHotswapError::SlotRevoked)
        );
        assert_eq!(
            wx_mark_tlb_flushed(revoked_old),
            Err(WxHotswapError::SlotRevoked)
        );
    }
}
