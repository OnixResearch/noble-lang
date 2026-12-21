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
#[cfg(test)]
use noble_verify_core::npkg_core::{verify_npkg_container_bytes, NpkgCoreAuth};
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

    /// Legacy v1/v2 unreplayed `.npkg` loader retained ONLY under `#[cfg(test)]` for
    /// container-level negative tests (production callers MUST use
    /// [`Self::load_admitted_npkg_v3`]).
    #[cfg(test)]
    pub fn load_verified_npkg(
        npkg_bytes: &[u8],
        auth: &NpkgCoreAuth<'_>,
        capability: &AdmissionCapability,
    ) -> Result<VerifiedBareMetalCodeImage, BareMetalHotswapError> {
        match auth {
            NpkgCoreAuth::PinnedLmsSignature { pubkey, signature: _ }
            | NpkgCoreAuth::PinnedLmsSignatureV2 { pubkey, signature: _ } => {
                if noble_verify_core::npkg_v3_core::is_dev_ci_lms_pubkey(pubkey) {
                    return Err(BareMetalHotswapError::new(
                        BareMetalHotswapErrorKind::DevKeyForbidden,
                        "CI dev LMS public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden in bare-metal loader",
                    ));
                }
            }
            NpkgCoreAuth::PinnedHssSignature { pubkey, signature: _ }
            | NpkgCoreAuth::PinnedHssSignatureV2 { pubkey, signature: _ } => {
                if noble_verify_core::npkg_v3_core::is_dev_ci_hss_pubkey(pubkey) {
                    return Err(BareMetalHotswapError::new(
                        BareMetalHotswapErrorKind::DevKeyForbidden,
                        "CI dev HSS root public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden in bare-metal loader",
                    ));
                }
            }
            NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: _,
                expected_exec_text_blake3: _,
                expected_artifact_blake3: _,
            } => {}
        }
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
            code_blake3: actual_exec_b3,
            exec_text_blake3: actual_exec_b3,
            artifact_blake3: *view.artifact_blake3(),
            spec_id: *view.spec_id(),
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
            if !disjoint {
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
    use noble_pcc_elf_core::wx_hotswap_core::wx_mark_tlb_flushed;
    use noble_verify_core::ports::{ExecMemoryPort, SealedExecRegion, SimulatedWxMemoryPort};
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
        ResourceUnit,
    };

    /// Seals `bytes` RX in a simulated exec-memory port; the region's I-cache witness is what
    /// [`BareMetalWxDispatcher::mark_tlb_flushed`] requires (audit F4).
    fn simulated_seal(bytes: &[u8]) -> SealedExecRegion {
        let mut port = SimulatedWxMemoryPort::new(MAX_BAREMETAL_CODE_BYTES);
        let region = port.alloc_rw_pages(bytes.len()).expect("simulated alloc");
        port.write_code(region, 0, bytes).expect("simulated write");
        port.seal_rx_and_flush(region).expect("simulated seal")
    }

    trait SimulatedFlush {
        fn mark_tlb_flushed_simulated(
            &self,
            sealed: ManagedWxSlot,
        ) -> Result<ManagedWxSlot, BareMetalHotswapError>;
    }

    impl SimulatedFlush for BareMetalWxDispatcher {
        /// Seals the slot's staged bytes through a simulated port, then records the flush with
        /// that seal's witness.
        fn mark_tlb_flushed_simulated(
            &self,
            sealed: ManagedWxSlot,
        ) -> Result<ManagedWxSlot, BareMetalHotswapError> {
            let region = simulated_seal(sealed.code_bytes());
            self.mark_tlb_flushed(sealed, region.icache_flush_witness())
        }
    }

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
        assert!(!staged_v1.descriptor().admission_verified());
        assert!(!staged_v1.descriptor().bytes_hash_matched());
        assert!(!staged_v1.descriptor().tlb_flushed());

        let sealed_v1 = dispatcher
            .seal_rx_after_verify(staged_v1, Some(&cap_v1))
            .expect("seal v1 RxClean");
        assert_eq!(sealed_v1.perm(), PagePermState::RxClean);
        assert!(sealed_v1.descriptor().admission_verified());
        assert!(sealed_v1.descriptor().bytes_hash_matched());
        assert!(!sealed_v1.descriptor().tlb_flushed());

        let flushed_v1 = dispatcher
            .mark_tlb_flushed_simulated(sealed_v1)
            .expect("flush TLB v1");
        assert!(flushed_v1.descriptor().tlb_flushed());

        let active_v1 = dispatcher
            .install_initial_active(flushed_v1)
            .expect("install gen 1");
        assert_eq!(active_v1.generation(), 1);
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
            .mark_tlb_flushed_simulated(sealed_v2)
            .expect("flush TLB v2");

        let receipt = dispatcher
            .commit_hotswap(flushed_v2)
            .expect("atomic hot-swap gen 1 -> 2");
        assert_eq!(receipt.new_active().generation(), 2);
        assert_eq!(receipt.new_active().base_vaddr(), 0x10_1000);
        assert_eq!(receipt.new_active().perm(), PagePermState::RxClean);
        assert_eq!(receipt.revoked_old().generation(), 1);
        assert_eq!(receipt.revoked_old().base_vaddr(), 0x10_0000);
        assert_eq!(receipt.revoked_old().perm(), PagePermState::Revoked);
        assert_eq!(receipt.new_code_blake3(), img_v2.code_blake3());
        assert_eq!(receipt.new_artifact_blake3(), img_v2.artifact_blake3());
        assert_eq!(
            receipt.new_slot_binding_blake3(),
            img_v2.slot_binding_blake3()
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

        let flushed_v1 = dispatcher.mark_tlb_flushed_simulated(sealed_v1).expect("flush v1");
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
            .mark_tlb_flushed_simulated(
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
        assert_eq!(ready_v1.descriptor().num_pages(), 2);
        dispatcher
            .install_initial_active(ready_v1)
            .expect("install v1");

        // Stage v2 at 0x40_1000 which aliases the second page of v1 [0x40_0000, 0x40_2000)!
        let ready_v2_overlap = dispatcher
            .mark_tlb_flushed_simulated(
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
            .mark_tlb_flushed_simulated(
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
                .mark_tlb_flushed_simulated(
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
            .mark_tlb_flushed_simulated(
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
            .mark_tlb_flushed_simulated(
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
        assert_eq!(revoked_old.perm(), PagePermState::Revoked);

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

    #[test]
    fn positive_verify_unadmitted_raw_code_image_stage_seal_and_hotswap() {
        let spec_id = *blake3::hash(b"noble-bm-wx-raw-pos").as_bytes();
        let raw_v1 = [0x48u8, 0x31, 0xc0, 0xc3];
        let raw_v2 = [0xb8u8, 0x07, 0x00, 0x00, 0x00, 0xc3];
        let cap_v1 = mint_admitted_capability("raw_v1", spec_id, *blake3::hash(&raw_v1).as_bytes());
        let cap_v2 = mint_admitted_capability("raw_v2", spec_id, *blake3::hash(&raw_v2).as_bytes());

        let img_v1 = BareMetalAdmissionLoader::verify_unadmitted_raw_code_image(&cap_v1, &raw_v1)
            .expect("verify_unadmitted_raw_code_image v1");
        let img_v2 = BareMetalAdmissionLoader::verify_unadmitted_raw_code_image(&cap_v2, &raw_v2)
            .expect("verify_unadmitted_raw_code_image v2");

        let mut dispatcher = BareMetalWxDispatcher::new();
        let staged_v1 = dispatcher
            .stage_code_pages(&img_v1, 0x80_0000, 1)
            .expect("stage raw v1");
        assert_eq!(staged_v1.expected_artifact_blake3(), img_v1.artifact_blake3());
        assert_eq!(staged_v1.expected_code_blake3(), img_v1.artifact_blake3());
        let ready_v1 = dispatcher
            .mark_tlb_flushed_simulated(
                dispatcher
                    .seal_rx_after_verify(staged_v1, Some(&cap_v1))
                    .expect("seal raw v1"),
            )
            .expect("flush raw v1");
        dispatcher
            .install_initial_active(ready_v1)
            .expect("install raw v1");

        let ready_v2 = dispatcher
            .mark_tlb_flushed_simulated(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_code_pages(&img_v2, 0x80_1000, 2)
                            .expect("stage raw v2"),
                        Some(&cap_v2),
                    )
                    .expect("seal raw v2"),
            )
            .expect("flush raw v2");
        let receipt = dispatcher.commit_hotswap(ready_v2).expect("hotswap raw v2");
        assert_eq!(receipt.new_artifact_blake3(), img_v2.artifact_blake3());
        assert_eq!(receipt.new_code_blake3(), img_v2.code_blake3());
    }

    #[test]
    fn negative_7_gate_zposix_p1_poc_unverified_raw_bytes_rejected_fail_closed() {
        // Reproduces gate-zposix P1 PoC: attempt to admit raw unverified bytes `[0xCC; 4]`
        // under an unrelated valid AdmissionCapability.
        // Because `stage_code_pages` requires `&VerifiedBareMetalCodeImage` (private constructor)
        // and `verify_unadmitted_raw_code_image` checks `blake3(code_bytes) == cap.identities().artifact_blake3`,
        // raw unverified bytes can NEVER be staged or sealed under an unrelated capability.
        let spec_id = *blake3::hash(b"noble-bm-wx-p1-poc").as_bytes();
        let legit_bytes = [0x48u8, 0x31, 0xc0, 0xc3];
        let unrelated_cap = mint_admitted_capability(
            "legit_kernel",
            spec_id,
            *blake3::hash(&legit_bytes).as_bytes(),
        );
        let hostile_bytes = [0xCCu8; 4];

        let err = BareMetalAdmissionLoader::verify_unadmitted_raw_code_image(&unrelated_cap, &hostile_bytes)
            .expect_err("hostile raw bytes must fail closed against unrelated capability");
        assert_eq!(err.kind, BareMetalHotswapErrorKind::ArtifactDigestMismatch);
        assert_eq!(err.code, "E_BM_WX_ARTIFACT_DIGEST_MISMATCH");

        // Even if a legitimate VerifiedBareMetalCodeImage is minted for `legit_bytes`,
        // tampering its staged page bytes OR passing a different AdmissionCapability
        // unconditionally fails closed in `seal_rx_after_verify` (zero `None => true` bypass).
        let legit_img = BareMetalAdmissionLoader::verify_unadmitted_raw_code_image(&unrelated_cap, &legit_bytes)
            .expect("verify_unadmitted_raw_code_image legit");
        let dispatcher = BareMetalWxDispatcher::new();

        let other_cap = mint_admitted_capability(
            "other_kernel",
            spec_id,
            *blake3::hash(&hostile_bytes).as_bytes(),
        );
        let staged_for_wrong_cap = dispatcher
            .stage_code_pages(&legit_img, 0x90_0000, 1)
            .expect("stage legit");
        let wrong_cap_err = dispatcher
            .seal_rx_after_verify(staged_for_wrong_cap, Some(&other_cap))
            .expect_err("mismatched capability must fail closed");
        assert_eq!(
            wrong_cap_err.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::AdmissionNotVerified)
        );
        assert_eq!(wrong_cap_err.code, "E_BM_WX_ADMISSION_NOT_VERIFIED");

        let mut staged_tampered = dispatcher
            .stage_code_pages(&legit_img, 0x90_0000, 1)
            .expect("stage legit 2");
        staged_tampered.tamper_staged_byte_for_test(0);
        let tamper_err = dispatcher
            .seal_rx_after_verify(staged_tampered, Some(&unrelated_cap))
            .expect_err("tampered raw staged bytes must fail closed");
        assert_eq!(
            tamper_err.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::BytesHashMismatch)
        );
        assert_eq!(tamper_err.code, "E_BM_WX_BYTES_HASH_MISMATCH");
    }

    #[test]
    fn negative_8_revoked_guard_range_reuse_rejected_fail_closed() {
        let spec_id = *blake3::hash(b"noble-bm-wx-neg8-revoked-reuse").as_bytes();
        // v1 occupies 2 pages: [0x70_0000, 0x70_2000)
        let code_v1 = vec![0x90u8; 5000];
        let code_v2 = [0x31u8, 0xc0, 0xc3];
        let code_v3 = [0xb8u8, 0x01, 0x00, 0x00, 0x00, 0xc3];

        let (img_v1, cap_v1) = load_fixture_image(spec_id, &code_v1, b"payload-neg8-v1", "k_v1");
        let (img_v2, cap_v2) = load_fixture_image(spec_id, &code_v2, b"payload-neg8-v2", "k_v2");
        let (img_v3, cap_v3) = load_fixture_image(spec_id, &code_v3, b"payload-neg8-v3", "k_v3");

        let mut dispatcher = BareMetalWxDispatcher::new();
        let ready_v1 = dispatcher
            .mark_tlb_flushed_simulated(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_code_pages(&img_v1, 0x70_0000, 1)
                            .expect("stage v1"),
                        Some(&cap_v1),
                    )
                    .expect("seal v1"),
            )
            .expect("flush v1");
        assert_eq!(ready_v1.descriptor().num_pages(), 2);
        dispatcher
            .install_initial_active(ready_v1)
            .expect("install v1");

        // Pre-stage a gen 3 slot overlapping v1's second page [0x70_1000, 0x70_2000) BEFORE
        // v1 is revoked, so we also exercise `commit_hotswap`'s revoked_history guard directly!
        let pre_staged_v3_reusing_v1 = dispatcher
            .mark_tlb_flushed_simulated(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_code_pages(&img_v3, 0x70_1000, 3)
                            .expect("pre-stage v3 before v1 revoked"),
                        Some(&cap_v3),
                    )
                    .expect("seal pre-staged v3"),
            )
            .expect("flush pre-staged v3");

        // Commit v2 at [0x70_2000, 0x70_3000) -> v1 [0x70_0000, 0x70_2000) becomes Revoked!
        let ready_v2 = dispatcher
            .mark_tlb_flushed_simulated(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_code_pages(&img_v2, 0x70_2000, 2)
                            .expect("stage v2"),
                        Some(&cap_v2),
                    )
                    .expect("seal v2"),
            )
            .expect("flush v2");
        dispatcher
            .commit_hotswap(ready_v2)
            .expect("commit v1 -> v2");

        // 1) Staging at exact revoked base 0x70_0000 MUST fail closed!
        let err_stage_exact = dispatcher
            .stage_code_pages(&img_v3, 0x70_0000, 3)
            .expect_err("reusing exact revoked address must fail closed at stage");
        assert_eq!(err_stage_exact.kind, BareMetalHotswapErrorKind::RevokedRangeReuse);
        assert_eq!(err_stage_exact.code, "E_BAREMETAL_REVOKED_RANGE_REUSE");

        // 2) Staging at partial overlap 0x70_1000 (page 2 of revoked v1) MUST fail closed!
        let err_stage_partial = dispatcher
            .stage_code_pages(&img_v3, 0x70_1000, 3)
            .expect_err("overlapping revoked guard range must fail closed at stage");
        assert_eq!(err_stage_partial.kind, BareMetalHotswapErrorKind::RevokedRangeReuse);
        assert_eq!(err_stage_partial.code, "E_BAREMETAL_REVOKED_RANGE_REUSE");

        // 3) Committing a pre-staged slot overlapping revoked v1 MUST fail closed in commit_hotswap!
        let err_commit_reuse = dispatcher
            .commit_hotswap(pre_staged_v3_reusing_v1)
            .expect_err("committing pre-staged slot overlapping revoked range must fail closed");
        assert_eq!(err_commit_reuse.kind, BareMetalHotswapErrorKind::RevokedRangeReuse);
        assert_eq!(err_commit_reuse.code, "E_BAREMETAL_REVOKED_RANGE_REUSE");

        // 4) Staging & committing gen 3 at fresh disjoint range 0x70_3000 succeeds cleanly!
        let ready_v3_fresh = dispatcher
            .mark_tlb_flushed_simulated(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_code_pages(&img_v3, 0x70_3000, 3)
                            .expect("stage fresh v3"),
                        Some(&cap_v3),
                    )
                    .expect("seal fresh v3"),
            )
            .expect("flush fresh v3");
        let receipt_v3 = dispatcher
            .commit_hotswap(ready_v3_fresh)
            .expect("commit fresh v3");
        assert_eq!(receipt_v3.new_active().generation(), 3);
        assert_eq!(receipt_v3.new_active().base_vaddr(), 0x70_3000);
        assert_eq!(dispatcher.revoked_slots().len(), 2);
    }

    #[test]
    fn l1_m1_load_admitted_npkg_v3_requires_code_bound_admitted_and_binds_capability() {
        use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
        use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
        use noble_verify_core::npkg_v3_core::{
            build_npkg_v3_bytes, verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes,
            NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3BuildInputs, NpkgV3BuildSymbol,
        };

        let fix = CodeBindFixture::get();
        let code = X86_ZERO_RET_FORMS[0];
        let spec_id = [0x44u8; 32];
        let contract_id = [0x55u8; 32];
        let abi_id = [0x66u8; 32];

        let ro_end: usize = 8192;
        let mut elf = vec![0u8; ro_end + code.len()];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[24..32].copy_from_slice(&(ro_end as u64).to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        elf[52..54].copy_from_slice(&64u16.to_le_bytes());
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf[56..58].copy_from_slice(&2u16.to_le_bytes());
        let p0 = 64usize;
        elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
        elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
        elf[p0 + 32..p0 + 40].copy_from_slice(&(ro_end as u64).to_le_bytes());
        elf[p0 + 40..p0 + 48].copy_from_slice(&(ro_end as u64).to_le_bytes());
        elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
        let p1 = p0 + 56;
        let clen = code.len() as u64;
        elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
        elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
        elf[p1 + 8..p1 + 16].copy_from_slice(&(ro_end as u64).to_le_bytes());
        elf[p1 + 16..p1 + 24].copy_from_slice(&(ro_end as u64).to_le_bytes());
        elf[p1 + 24..p1 + 32].copy_from_slice(&(ro_end as u64).to_le_bytes());
        elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
        elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
        elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
        elf[ro_end..ro_end + code.len()].copy_from_slice(code);

        let syms = [NpkgV3BuildSymbol {
            name: "k_bm_v3",
            exec_offset: 0,
            size_bytes: code.len() as u32,
            stack_bound_bytes: 32,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id,
            target_root: X86_ROOT,
            nld1_bytes: &fix.proof_for(code).nld1,
        }];
        let npkg_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: b"{}",
            payload_bytes: &elf,
            exec_text_bytes: code,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("build npkg v3");

        let structural = verify_npkg_v3_structural_bytes(&npkg_v3).expect("structural v3");
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(spec_id),
            expected_exec_text_blake3: Some(*structural.exec_text_blake3()),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        };
        let (expected_statements, symbol_bindings) =
            fix.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Baseline.as_str(), "k_bm_v3")]);
        let policy = NpkgV3AdmissionPolicy {
            base_checkpoint: &fix.checkpoint,
            limits: fix.limits,
            expected_statements: &expected_statements,
            symbol_bindings: &symbol_bindings,
            expected_symbol_spec_ids: None,
        };
        let admitted =
            verify_npkg_v3_and_admit(&npkg_v3, &auth, &policy).expect("admit code-bound v3");

        let cap = mint_admitted_capability("k_bm_v3", spec_id, *structural.artifact_blake3());
        let img = BareMetalAdmissionLoader::load_admitted_npkg_v3(&admitted, &cap)
            .expect("load_admitted_npkg_v3 succeeds");
        assert_eq!(img.code_bytes(), code);
        assert_eq!(img.spec_id(), &spec_id);
        assert_eq!(img.artifact_blake3(), structural.artifact_blake3());

        // Mismatched artifact capability fails closed!
        let bad_cap = mint_admitted_capability("k_bm_v3", spec_id, [0xeeu8; 32]);
        let err = BareMetalAdmissionLoader::load_admitted_npkg_v3(&admitted, &bad_cap)
            .expect_err("artifact digest mismatch must fail closed");
        assert_eq!(err.kind, BareMetalHotswapErrorKind::ArtifactDigestMismatch);

        // Mismatched spec_id capability fails closed!
        let bad_spec_cap =
            mint_admitted_capability("k_bm_v3", [0x99u8; 32], *structural.artifact_blake3());
        let err_spec = BareMetalAdmissionLoader::load_admitted_npkg_v3(&admitted, &bad_spec_cap)
            .expect_err("spec_id mismatch must fail closed");
        assert_eq!(err_spec.kind, BareMetalHotswapErrorKind::SpecIdMismatch);
    }

    #[test]
    fn f4_mark_tlb_flushed_requires_the_seal_witness_of_the_staged_bytes() {
        let spec_id = *blake3::hash(b"noble-bm-wx-f4").as_bytes();
        let code = [0x48u8, 0x31, 0xc0, 0xc3];
        let (img, cap) = load_fixture_image(spec_id, &code, b"payload-f4", "k_f4");
        let dispatcher = BareMetalWxDispatcher::new();
        let sealed = dispatcher
            .seal_rx_after_verify(
                dispatcher
                    .stage_verified_image(&img, 0x90_0000, 1)
                    .expect("stage"),
                Some(&cap),
            )
            .expect("seal");

        // A seal of other bytes of the same length is not a flush of these bytes.
        let other = simulated_seal(&[0x90u8, 0x90, 0x90, 0xc3]);
        let err = dispatcher
            .mark_tlb_flushed(sealed.clone(), other.icache_flush_witness())
            .expect_err("witness for other bytes must be refused");
        assert_eq!(
            err.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::BytesHashMismatch)
        );
        // Nor is a seal of a prefix.
        let prefix = simulated_seal(&code[..2]);
        let err = dispatcher
            .mark_tlb_flushed(sealed.clone(), prefix.icache_flush_witness())
            .expect_err("witness for a prefix must be refused");
        assert_eq!(
            err.kind,
            BareMetalHotswapErrorKind::WxCore(WxHotswapError::BytesHashMismatch)
        );

        let own = simulated_seal(sealed.code_bytes());
        let flushed = dispatcher
            .mark_tlb_flushed(sealed, own.icache_flush_witness())
            .expect("witness of the staged bytes");
        assert!(flushed.descriptor().tlb_flushed());
    }

    #[test]
    fn f5_fat_package_loads_only_the_host_architecture_code() {
        use noble_code_bind_fixture::{CodeBindFixture, X86_ZERO_RET_FORMS};
        use noble_verify_core::npkg_v3_core::{
            verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgExecArch,
            NpkgV3AdmissionPolicy, NpkgV3Auth,
        };

        let fix = CodeBindFixture::get();
        let x86 = X86_ZERO_RET_FORMS[0];
        let fat = fix.fat_npkg_v3(x86, "k_bm_fat");
        let structural = verify_npkg_v3_structural_bytes(&fat.bytes).expect("structural fat v3");
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*structural.spec_id()),
            expected_exec_text_blake3: Some(*structural.exec_text_blake3()),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        };
        let policy = NpkgV3AdmissionPolicy {
            base_checkpoint: &fix.checkpoint,
            limits: fix.limits,
            expected_statements: &fat.statements,
            symbol_bindings: &fat.bindings,
            expected_symbol_spec_ids: None,
        };
        let admitted =
            verify_npkg_v3_and_admit(&fat.bytes, &auth, &policy).expect("admit fat code-bound v3");
        let cap = mint_admitted_capability(
            "k_bm_fat",
            *structural.spec_id(),
            *structural.artifact_blake3(),
        );

        let img = BareMetalAdmissionLoader::load_admitted_npkg_v3(&admitted, &cap)
            .expect("load fat package");
        let native = structural.native_exec_image().expect("native image");
        assert_eq!(img.code_bytes(), &native[..]);
        assert_eq!(img.code_blake3(), blake3::hash(img.code_bytes()).as_bytes());
        assert_eq!(img.exec_text_blake3(), structural.exec_text_blake3());
        assert_ne!(img.code_blake3(), img.exec_text_blake3());
        if NpkgExecArch::native() == Some(NpkgExecArch::X86_64) {
            assert_eq!(&img.code_bytes()[..x86.len()], x86);
            assert!(img.code_bytes()[x86.len()..].iter().all(|&b| b == 0xCC));
        }

        // The native image is what gets staged, sealed, flushed and installed.
        let mut dispatcher = BareMetalWxDispatcher::new();
        let ready = dispatcher
            .mark_tlb_flushed_simulated(
                dispatcher
                    .seal_rx_after_verify(
                        dispatcher
                            .stage_verified_image(&img, 0xa0_0000, 1)
                            .expect("stage fat"),
                        Some(&cap),
                    )
                    .expect("seal fat"),
            )
            .expect("flush fat");
        assert_eq!(ready.code_bytes(), &native[..]);
        dispatcher.install_initial_active(ready).expect("install fat");
    }
}
