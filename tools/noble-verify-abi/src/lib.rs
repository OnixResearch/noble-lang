#![cfg_attr(not(feature = "std"), no_std)]
//! Single Verus-Verified Loader C-ABI Bridge (`noble-verify-abi`).
//!
//! Standalone crate outside the root workspace so root `#![forbid(unsafe_code)]` remains
//! 100% untouched. Isolates `unsafe` strictly to checked pointer-to-slice borrows and
//! caller-owned output writes at the `extern "C"` FFI boundary; all container, NFAT, ELF64,
//! NSTO trampoline, W^X base-table, and hot-swap subsumption logic is backed directly by
//! Verus-verified `noble-pcc-elf-core` and `noble-verify-core`.
//!
//! Bare-metal `#![no_std]` zero-alloc `staticlib` mode (`--no-default-features`, optional
//! `--features baremetal-panic-handler`) builds cleanly for `x86_64-unknown-none`,
//! `aarch64-unknown-none`, `riscv64gc-unknown-none-elf`, and `wasm32-unknown-none` backed
//! directly by Verus-verified `noble-pcc-elf-core` + pure `#![no_std]` BLAKE3.

pub mod admit_minimal_bridge;
pub mod baremetal_npkg;
#[cfg(all(feature = "std", unix))]
pub mod dogfood_crypto_complete;
#[cfg(all(feature = "std", unix))]
pub mod dogfood_crypto_ports;
#[cfg(all(feature = "std", unix))]
pub mod dogfood_fleet_crypto;
#[cfg(all(feature = "std", unix))]
pub mod dogfood_pqc_graph;
#[cfg(all(feature = "std", unix))]
pub mod dogfood_runtime;
#[cfg(all(feature = "std", unix))]
pub mod dogfood_sqlite_index;
#[cfg(all(feature = "std", unix))]
pub mod dogfood_stdlib;
#[cfg(feature = "std")]
mod manifest_elf;
#[cfg(all(feature = "std", unix))]
pub mod os_exec_memory;
pub mod stdlib_cabi;

#[cfg(all(feature = "std", unix))]
pub use dogfood_crypto_complete::AdmittedCryptoCompleteRuntime;
#[cfg(all(feature = "std", unix))]
pub use dogfood_crypto_ports::{AdmittedNpkgHashKernel, AdmittedNpkgLmsVerifier};
#[cfg(all(feature = "std", unix))]
pub use dogfood_fleet_crypto::{
    AdmittedFleetCryptoRuntime, AgentEvalNativeVerdict, FleetAuditRecord,
};
#[cfg(all(feature = "std", unix))]
pub use dogfood_pqc_graph::{AdmittedPqcGraphRuntime, McpEgressVerdict};
#[cfg(all(feature = "std", unix))]
pub use dogfood_runtime::{AdmittedStoreWorldRuntime, AdmittedSymbolInfo, DogfoodRuntimeError};
#[cfg(all(feature = "std", unix))]
pub use dogfood_sqlite_index::{
    encode_sqlite_varint, DeltaIndexRecord, DnsParseVerdict, DogfoodSqliteDeltaIndex,
    Http1ParseVerdict, E_SQLITE_WAL_CORRUPT,
};
#[cfg(all(feature = "std", unix))]
pub use dogfood_stdlib::{
    AdmittedStdlibRuntime, Asn1DerVerdict, CborCanonVerdict, JsonValidateVerdict,
    RisingTideGateInput, Utf8ValidateVerdict,
};
#[cfg(all(feature = "std", unix))]
pub use os_exec_memory::OsExecMemoryPort;

pub use admit_minimal_bridge::{
    decode_minimal_base_checkpoint_wire, encode_minimal_base_checkpoint_wire,
    noble_verify_abi_admit_npkg_v3_minimal, NobleMinimalAdmitOut, NobleMinimalExpectedStmtDesc,
    NOBLE_MINIMAL_AUTH_HSS_L2_V3, NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC,
    NOBLE_MINIMAL_AUTH_LMS_V3,
};
pub use noble_pcc_self::{canonical_admit_core, canonical_verify_v3_envelope};

/// Canonical Verus-backed `#![no_std]` `.npkg` v3 admitter C-ABI entry point.
///
/// Delegates directly to [`noble_verify_abi_admit_npkg_v3_minimal`] ->
/// `noble_pcc_self::canonical_admit_core`.
#[no_mangle]
pub unsafe extern "C" fn noble_verify_abi_canonical_admit_core(
    npkg_ptr: *const u8,
    npkg_len: usize,
    base_checkpoint_ptr: *const u8,
    base_checkpoint_len: usize,
    auth_mode: u32,
    expected_spec_id_32: *const u8,
    expected_exec_text_blake3_32: *const u8,
    expected_artifact_blake3_32: *const u8,
    pubkey_ptr: *const u8,
    pubkey_len: usize,
    sig_ptr: *const u8,
    sig_len: usize,
    expected_stmts_ptr: *const NobleMinimalExpectedStmtDesc,
    expected_stmts_count: usize,
    out: *mut NobleMinimalAdmitOut,
) -> i32 {
    unsafe {
        noble_verify_abi_admit_npkg_v3_minimal(
            npkg_ptr,
            npkg_len,
            base_checkpoint_ptr,
            base_checkpoint_len,
            auth_mode,
            expected_spec_id_32,
            expected_exec_text_blake3_32,
            expected_artifact_blake3_32,
            pubkey_ptr,
            pubkey_len,
            sig_ptr,
            sig_len,
            expected_stmts_ptr,
            expected_stmts_count,
            out,
        )
    }
}

use core::ffi::c_char;
use core::mem::size_of;
#[cfg(feature = "std")]
use core::panic::AssertUnwindSafe;
use core::slice;
#[cfg(feature = "std")]
use std::collections::BTreeMap;
#[cfg(feature = "std")]
use std::sync::{Arc, Mutex, OnceLock};

#[cfg(feature = "std")]
use noble_pcc_elf_core::elf64_loader::{read_u32_le, read_u64_le};
#[cfg(feature = "std")]
use noble_pcc_elf_core::store_link_core::{
    check_nsto_hotswap_subsumption, validate_nsto_zero_padding_gap, NstoEntryRecord,
    NSTO_CODE_ALIGN, NSTO_DEP_RECORD_BYTES, NSTO_ENTRY_RECORD_BYTES, NSTO_HEADER_BYTES,
};
use noble_pcc_elf_core::store_link_core::{
    validate_base_table_disjoint_wx, NstoBaseRegion, NstoCoreError, NSTO_MAX_BASE_SLOTS,
};
#[cfg(feature = "std")]
use noble_verify_core::store_linked::{parse_and_verify_nsto_with_pins, NSTO_MAX_FILE_BYTES};
#[cfg(feature = "std")]
use noble_verify_core::{
    ct_root_eq, parse_and_verify_nsto, verify_npkg_structural_bytes, BaseCheckpointRoots,
    BaseEnvCheckpoint, BinaryDeltaKernelReport, DeltaVerifyPolicy, KernelCheckLimits,
    NoStdLeanKernel, NpkgCoreErrorKind, NpkgCoreIsaProfile, NpkgElfKind, NpkgStructuralView,
    NstoArtifact, NstoErrorKind, E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL,
    E_DELTA_FORBIDDEN_AXIOM, E_DELTA_INVALID_FLAGS, E_DELTA_INVALID_INDEX, E_DELTA_INVALID_MAGIC,
    E_DELTA_PAYLOAD_HASH_MISMATCH, E_DELTA_SHADOWS_BASE_DECL, E_DELTA_TRAILING_BYTES,
    E_DELTA_TRUNCATED, E_DELTA_UNSUPPORTED_VERSION, E_KERNEL_TYPE_MISMATCH, E_KERNEL_UNKNOWN_CONST,
    MAX_DELTA_WIRE_BYTES, NPKG_MAX_FILE_BYTES, NPKG_MAX_METADATA_BYTES, NSTO_TABLE_DIGEST_DOMAIN,
};

#[cfg(not(feature = "std"))]
const NPKG_MAX_FILE_BYTES: u64 = baremetal_npkg::BAREMETAL_NPKG_MAX_FILE_BYTES;
#[cfg(not(feature = "std"))]
const NPKG_MAX_METADATA_BYTES: u64 = 16 * 1024 * 1024;
#[cfg(not(feature = "std"))]
const NSTO_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-nsto-base-table/v1\0";

#[cfg(all(not(feature = "std"), not(test), feature = "baremetal-panic-handler"))]
#[panic_handler]
fn baremetal_panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}

pub const NOBLE_VERIFY_ABI_VERSION: u32 = 1;
#[cfg(feature = "std")]
const MAX_MANIFEST_JSON_BYTES: usize = 1024 * 1024;
#[cfg(feature = "std")]
const MAX_LOOKUP_SYM_BYTES: usize = 256;
#[cfg(feature = "std")]
const MAX_NLD1_BASE_NDJSON_BYTES: usize = 64 * 1024 * 1024;
#[cfg(feature = "std")]
const MAX_CACHED_BASE_CHECKPOINTS: usize = 16;

#[repr(i32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiStatus {
    Ok = 0,

    // Boundary / argument validation errors
    NullArg = -1,
    LenOverflow = -2,
    InvalidArg = -3,
    InternalPanic = -4,

    // `.npkg` v1/v2 core structural & NFAT errors
    NpkgTooShort = -101,
    NpkgTooLarge = -102,
    NpkgBadMagic = -103,
    NpkgBadVersion = -104,
    NpkgUnknownFlags = -105,
    NpkgNonZeroReserved = -106,
    NpkgFlagMismatch = -107,
    NpkgLengthMismatch = -108,
    NpkgHeaderHashMismatch = -109,
    NpkgBadSymtab = -110,
    NpkgSectionOob = -111,
    NpkgUnaligned = -112,
    NpkgOverlap = -113,
    NpkgPaddingTamper = -114,
    NpkgSectionHashMismatch = -115,
    NpkgArtifactHashMismatch = -116,
    NpkgBadSymbol = -117,
    NpkgSymbolForged = -118,
    NpkgDuplicateSymbol = -119,
    NpkgUnknownIsa = -120,
    NpkgInvalidFat = -121,
    NpkgDuplicateIsa = -122,
    NpkgSliceHashMismatch = -123,
    NpkgSpecIdMismatch = -124,
    NpkgExecTextHashMismatch = -125,
    NpkgLmsSignatureInvalid = -126,
    NpkgLegacyUnreplayedRetired = -127,
    NpkgV3MissingEmbeddedNld1 = -128,
    NpkgV3UnverifiedForbidden = -129,
    ReleaseDevKeyForbidden = -130,
    ReleaseUnreplayedForbiddenByDefault = -131,
    NpkgV3ProofTampered = -132,
    NpkgV3ArtifactBindingMismatch = -133,
    NpkgV3UnboundStatement = -134,
    /// Consumer statements were supplied without per-symbol code bindings (audit C1/C2).
    NpkgV3BindingRequired = -135,
    /// A symbol's exact bytes differ from the code definition its theorem is about.
    NpkgV3CodeBindingMismatch = -136,
    /// The theorem's statement does not reach the bound code definition.
    NpkgV3CodeNotReferenced = -137,
    /// The definitions behind the statement differ from the consumer's pinned meaning digest.
    NpkgV3MeaningClosureMismatch = -138,
    /// Keyless replay with no exec-text or artifact pin authenticates nothing (audit H1).
    NpkgV3Unauthenticated = -139,

    // `.npkg` hosted manifest, metadata, witness & ELF64 binding errors
    NpkgPinnedSpecV1Rejected = -150,
    NpkgPinnedSpecInvalid = -151,
    NpkgPinnedSpecMissing = -152,
    NpkgPinOffsetMismatch = -153,
    NpkgPinMismatch = -154,
    NpkgTargetIsaRequired = -155,
    NpkgIsaSliceNotFound = -156,
    NpkgUnpinnedSymbol = -157,
    NpkgWitnessMissing = -158,
    NpkgUnexpectedWitness = -159,
    NpkgWitnessHashMismatch = -160,
    NpkgWitnessInvalid = -161,
    NpkgManifestDuplicateKey = -162,
    NpkgMetadataDuplicateKey = -163,
    NpkgWitnessDuplicateKey = -164,
    NpkgMetadataIdMismatch = -165,
    NpkgInvalidMetadata = -166,
    NpkgElfHeader = -167,
    NpkgElfInvalid = -168,
    NpkgExecTextMismatch = -169,
    NpkgSymtabMismatch = -170,
    NpkgUnsupportedElfKind = -171,
    NpkgPinnedStmtMismatch = -172,

    // `NSTO` v1 container, trampoline, base-table & hot-swap subsumption errors
    NstoTruncated = -201,
    NstoBadMagic = -202,
    NstoBadVersion = -203,
    NstoBadFlags = -204,
    NstoUnsupportedIsa = -205,
    NstoBadEntryCount = -206,
    NstoBadDepCount = -207,
    NstoBadTrampolineStride = -208,
    NstoLayoutOverflow = -209,
    NstoBadCodeOffset = -210,
    NstoCodeTooShort = -211,
    NstoTrailingBytes = -212,
    NstoFileTooLarge = -213,
    NstoA64Unaligned = -214,
    NstoDirtyHeaderGap = -215,
    NstoEntryOob = -216,
    NstoBadSlotIndex = -217,
    NstoBodyInTrampolines = -218,
    NstoEmptyBody = -219,
    NstoBodyOob = -220,
    NstoBodyOverlapOrUnsorted = -221,
    NstoGapTooLarge = -222,
    NstoBadReserved = -223,
    NstoDuplicateContractId = -224,
    NstoTrampolineOob = -225,
    NstoIndirectGadgetForbidden = -226,
    NstoBadTrampolineTarget = -227,
    NstoBadTrampolinePad = -228,
    NstoTrampolineDispOverflow = -229,
    NstoUnverifiedGapBytes = -230,
    NstoBaseTableFull = -231,
    NstoNullOrEmptyBase = -232,
    NstoUnalignedBase = -233,
    NstoBaseOverflow = -234,
    NstoBaseOverlap = -235,
    NstoHotswapEntryShrink = -236,
    NstoHotswapContractMismatch = -237,
    NstoHotswapCapEscalation = -238,
    NstoHotswapStackWidened = -239,
    NstoHotswapIsaMismatch = -240,
    NstoArtifactPinMismatch = -241,
    NstoCodePinMismatch = -242,
    NstoIsaMismatch = -243,

    // `NLD1` binary Merkle-delta `#![no_std]` CIC proof replay errors
    Nld1TooLarge = -301,
    Nld1InvalidMagic = -302,
    Nld1UnsupportedVersion = -303,
    Nld1InvalidFlags = -304,
    Nld1Truncated = -305,
    Nld1TrailingBytes = -306,
    Nld1PayloadHashMismatch = -307,
    Nld1BaseClosureMismatch = -308,
    Nld1ShadowsBaseDecl = -309,
    Nld1DuplicateDecl = -310,
    Nld1ForbiddenAxiom = -311,
    Nld1InvalidIndex = -312,
    Nld1MissingSymbolDelta = -313,
    Nld1BaseInvalid = -314,
    Nld1KernelTypeMismatch = -315,
    Nld1KernelUnknownConst = -316,
    Nld1KernelRejected = -317,
    Nld1DeltaPinMismatch = -318,
    Nld1BasePinMismatch = -319,

    // Verified C-ABI Stdlib (`stdlib_cabi`) errors
    StdlibJsonSyntax = -401,
    StdlibJsonDuplicateKey = -402,
    StdlibJsonDepthExceeded = -403,
    StdlibJsonInvalidEscape = -404,
    StdlibJsonTrailingGarbage = -405,
    StdlibInvalidUtf8 = -406,
    StdlibDnsInvalid = -407,
    StdlibAsn1DerInvalid = -408,
    StdlibMcpLen = -409,
    StdlibMcpForbiddenChar = -410,
    StdlibMcpTraversal = -411,
    StdlibMcpMethodDenied = -412,
}

impl AbiStatus {
    pub const fn as_i32(self) -> i32 {
        self as i32
    }

    #[cfg(feature = "std")]
    pub const fn from_npkg_core_kind(kind: NpkgCoreErrorKind) -> Self {
        match kind {
            NpkgCoreErrorKind::TooShort => Self::NpkgTooShort,
            NpkgCoreErrorKind::TooLarge => Self::NpkgTooLarge,
            NpkgCoreErrorKind::BadMagic => Self::NpkgBadMagic,
            NpkgCoreErrorKind::BadVersion => Self::NpkgBadVersion,
            NpkgCoreErrorKind::UnknownFlags => Self::NpkgUnknownFlags,
            NpkgCoreErrorKind::NonZeroReserved => Self::NpkgNonZeroReserved,
            NpkgCoreErrorKind::FlagMismatch => Self::NpkgFlagMismatch,
            NpkgCoreErrorKind::LengthMismatch => Self::NpkgLengthMismatch,
            NpkgCoreErrorKind::HeaderHashMismatch => Self::NpkgHeaderHashMismatch,
            NpkgCoreErrorKind::BadSymtab => Self::NpkgBadSymtab,
            NpkgCoreErrorKind::SectionOob => Self::NpkgSectionOob,
            NpkgCoreErrorKind::Unaligned => Self::NpkgUnaligned,
            NpkgCoreErrorKind::Overlap => Self::NpkgOverlap,
            NpkgCoreErrorKind::PaddingTamper => Self::NpkgPaddingTamper,
            NpkgCoreErrorKind::SectionHashMismatch => Self::NpkgSectionHashMismatch,
            NpkgCoreErrorKind::ArtifactHashMismatch => Self::NpkgArtifactHashMismatch,
            NpkgCoreErrorKind::BadSymbol => Self::NpkgBadSymbol,
            NpkgCoreErrorKind::SymbolForged => Self::NpkgSymbolForged,
            NpkgCoreErrorKind::DuplicateSymbol => Self::NpkgDuplicateSymbol,
            NpkgCoreErrorKind::UnknownIsa => Self::NpkgUnknownIsa,
            NpkgCoreErrorKind::InvalidFat => Self::NpkgInvalidFat,
            NpkgCoreErrorKind::DuplicateIsaProfile => Self::NpkgDuplicateIsa,
            NpkgCoreErrorKind::SliceHashMismatch => Self::NpkgSliceHashMismatch,
            NpkgCoreErrorKind::SpecIdMismatch => Self::NpkgSpecIdMismatch,
            NpkgCoreErrorKind::ExecTextHashMismatch => Self::NpkgExecTextHashMismatch,
            NpkgCoreErrorKind::LmsSignatureInvalid => Self::NpkgLmsSignatureInvalid,
        }
    }

    #[cfg(feature = "std")]
    pub const fn from_nsto_kind(kind: NstoErrorKind) -> Self {
        match kind {
            NstoErrorKind::TruncatedHeader => Self::NstoTruncated,
            NstoErrorKind::BadMagic => Self::NstoBadMagic,
            NstoErrorKind::UnsupportedVersion => Self::NstoBadVersion,
            NstoErrorKind::NonZeroFlags => Self::NstoBadFlags,
            NstoErrorKind::UnsupportedIsa => Self::NstoUnsupportedIsa,
            NstoErrorKind::ZeroEntries | NstoErrorKind::EntryCountExceedsMax => {
                Self::NstoBadEntryCount
            }
            NstoErrorKind::DepCountExceedsMax => Self::NstoBadDepCount,
            NstoErrorKind::BadTrampolineStride => Self::NstoBadTrampolineStride,
            NstoErrorKind::LayoutOverflow => Self::NstoLayoutOverflow,
            NstoErrorKind::CodeOffsetMismatch => Self::NstoBadCodeOffset,
            NstoErrorKind::CodeTooShortForTrampolines => Self::NstoCodeTooShort,
            NstoErrorKind::TotalLenMismatch => Self::NstoTrailingBytes,
            NstoErrorKind::FileTooLarge => Self::NstoFileTooLarge,
            NstoErrorKind::BadCodeAlignment | NstoErrorKind::BadBodyAlignment => {
                Self::NstoA64Unaligned
            }
            NstoErrorKind::NonZeroPaddingByte => Self::NstoDirtyHeaderGap,
            NstoErrorKind::EntryOutOfBounds => Self::NstoEntryOob,
            NstoErrorKind::SlotIndexMismatch => Self::NstoBadSlotIndex,
            NstoErrorKind::BodyBeforeTrampolines => Self::NstoBodyInTrampolines,
            NstoErrorKind::EmptyBody => Self::NstoEmptyBody,
            NstoErrorKind::BodyOutOfBounds => Self::NstoBodyOob,
            NstoErrorKind::BodyOrderOrOverlap => Self::NstoBodyOverlapOrUnsorted,
            NstoErrorKind::BodyGapExceedsMax => Self::NstoGapTooLarge,
            NstoErrorKind::NonZeroEntryReserved => Self::NstoBadReserved,
            NstoErrorKind::DuplicateContractId => Self::NstoDuplicateContractId,
            NstoErrorKind::TrampolineOutOfBounds => Self::NstoTrampolineOob,
            NstoErrorKind::BadTrampolineOpcode => Self::NstoIndirectGadgetForbidden,
            NstoErrorKind::TrampolineTargetMismatch => Self::NstoBadTrampolineTarget,
            NstoErrorKind::BadTrampolinePadding => Self::NstoBadTrampolinePad,
            NstoErrorKind::TrampolineDisplacementOverflow => Self::NstoTrampolineDispOverflow,
            NstoErrorKind::UnverifiedGapByte => Self::NstoUnverifiedGapBytes,
            NstoErrorKind::BaseTableExceedsMax => Self::NstoBaseTableFull,
            NstoErrorKind::NullOrEmptyBaseRegion => Self::NstoNullOrEmptyBase,
            NstoErrorKind::UnalignedBaseAddress => Self::NstoUnalignedBase,
            NstoErrorKind::BaseRegionOverflow => Self::NstoBaseOverflow,
            NstoErrorKind::BaseRegionsOverlap => Self::NstoBaseOverlap,
            NstoErrorKind::InvalidBaseSlotIndex
            | NstoErrorKind::InvalidEntrySlotIndex
            | NstoErrorKind::SlotAddressOverflow
            | NstoErrorKind::BuildInvalid => Self::InvalidArg,
            NstoErrorKind::HotswapEntryCountShrank => Self::NstoHotswapEntryShrink,
            NstoErrorKind::HotswapContractMismatch => Self::NstoHotswapContractMismatch,
            NstoErrorKind::HotswapCapEscalation => Self::NstoHotswapCapEscalation,
            NstoErrorKind::HotswapStackWidened => Self::NstoHotswapStackWidened,
            NstoErrorKind::HotswapIsaMismatch => Self::NstoHotswapIsaMismatch,
            NstoErrorKind::ArtifactPinMismatch => Self::NstoArtifactPinMismatch,
            NstoErrorKind::CodePinMismatch => Self::NstoCodePinMismatch,
            NstoErrorKind::IsaPinMismatch => Self::NstoIsaMismatch,
        }
    }

    pub const fn from_nsto_core(err: NstoCoreError) -> Self {
        match err {
            NstoCoreError::TruncatedHeader => Self::NstoTruncated,
            NstoCoreError::BadMagic => Self::NstoBadMagic,
            NstoCoreError::UnsupportedVersion => Self::NstoBadVersion,
            NstoCoreError::NonZeroFlags => Self::NstoBadFlags,
            NstoCoreError::UnsupportedIsa => Self::NstoUnsupportedIsa,
            NstoCoreError::ZeroEntries | NstoCoreError::EntryCountExceedsMax => {
                Self::NstoBadEntryCount
            }
            NstoCoreError::DepCountExceedsMax => Self::NstoBadDepCount,
            NstoCoreError::BadTrampolineStride => Self::NstoBadTrampolineStride,
            NstoCoreError::LayoutOverflow => Self::NstoLayoutOverflow,
            NstoCoreError::CodeOffsetMismatch => Self::NstoBadCodeOffset,
            NstoCoreError::CodeTooShortForTrampolines => Self::NstoCodeTooShort,
            NstoCoreError::TotalLenMismatch => Self::NstoTrailingBytes,
            NstoCoreError::FileTooLarge => Self::NstoFileTooLarge,
            NstoCoreError::BadCodeAlignment | NstoCoreError::BadBodyAlignment => {
                Self::NstoA64Unaligned
            }
            NstoCoreError::NonZeroPaddingByte => Self::NstoDirtyHeaderGap,
            NstoCoreError::EntryOutOfBounds => Self::NstoEntryOob,
            NstoCoreError::SlotIndexMismatch => Self::NstoBadSlotIndex,
            NstoCoreError::BodyBeforeTrampolines => Self::NstoBodyInTrampolines,
            NstoCoreError::EmptyBody => Self::NstoEmptyBody,
            NstoCoreError::BodyOutOfBounds => Self::NstoBodyOob,
            NstoCoreError::BodyOrderOrOverlap => Self::NstoBodyOverlapOrUnsorted,
            NstoCoreError::BodyGapExceedsMax => Self::NstoGapTooLarge,
            NstoCoreError::NonZeroEntryReserved => Self::NstoBadReserved,
            NstoCoreError::DuplicateContractId => Self::NstoDuplicateContractId,
            NstoCoreError::TrampolineOutOfBounds => Self::NstoTrampolineOob,
            NstoCoreError::BadTrampolineOpcode => Self::NstoIndirectGadgetForbidden,
            NstoCoreError::TrampolineTargetMismatch => Self::NstoBadTrampolineTarget,
            NstoCoreError::BadTrampolinePadding => Self::NstoBadTrampolinePad,
            NstoCoreError::TrampolineDisplacementOverflow => Self::NstoTrampolineDispOverflow,
            NstoCoreError::UnverifiedGapByte => Self::NstoUnverifiedGapBytes,
            NstoCoreError::BaseTableExceedsMax => Self::NstoBaseTableFull,
            NstoCoreError::NullOrEmptyBaseRegion => Self::NstoNullOrEmptyBase,
            NstoCoreError::UnalignedBaseAddress => Self::NstoUnalignedBase,
            NstoCoreError::BaseRegionOverflow => Self::NstoBaseOverflow,
            NstoCoreError::BaseRegionsOverlap => Self::NstoBaseOverlap,
            NstoCoreError::InvalidBaseSlotIndex
            | NstoCoreError::InvalidEntrySlotIndex
            | NstoCoreError::SlotAddressOverflow => Self::InvalidArg,
            NstoCoreError::HotswapEntryCountShrank => Self::NstoHotswapEntryShrink,
            NstoCoreError::HotswapContractMismatch => Self::NstoHotswapContractMismatch,
            NstoCoreError::HotswapCapEscalation => Self::NstoHotswapCapEscalation,
            NstoCoreError::HotswapStackWidened => Self::NstoHotswapStackWidened,
        }
    }

    #[cfg(feature = "std")]
    pub fn from_nld1_error_code(code: &str) -> Self {
        if code == E_DELTA_INVALID_MAGIC {
            Self::Nld1InvalidMagic
        } else if code == E_DELTA_UNSUPPORTED_VERSION {
            Self::Nld1UnsupportedVersion
        } else if code == E_DELTA_INVALID_FLAGS {
            Self::Nld1InvalidFlags
        } else if code == E_DELTA_TRUNCATED {
            Self::Nld1Truncated
        } else if code == E_DELTA_TRAILING_BYTES {
            Self::Nld1TrailingBytes
        } else if code == E_DELTA_PAYLOAD_HASH_MISMATCH {
            Self::Nld1PayloadHashMismatch
        } else if code == E_DELTA_BASE_CLOSURE_MISMATCH {
            Self::Nld1BaseClosureMismatch
        } else if code == E_DELTA_SHADOWS_BASE_DECL {
            Self::Nld1ShadowsBaseDecl
        } else if code == E_DELTA_DUPLICATE_DECL {
            Self::Nld1DuplicateDecl
        } else if code == E_DELTA_FORBIDDEN_AXIOM {
            Self::Nld1ForbiddenAxiom
        } else if code == E_DELTA_INVALID_INDEX {
            Self::Nld1InvalidIndex
        } else if code == E_KERNEL_TYPE_MISMATCH {
            Self::Nld1KernelTypeMismatch
        } else if code == E_KERNEL_UNKNOWN_CONST {
            Self::Nld1KernelUnknownConst
        } else {
            Self::Nld1KernelRejected
        }
    }

    pub const fn status_cstr_bytes(code: i32) -> &'static [u8] {
        match code {
            0 => b"OK\0",
            -1 => b"E_ABI_NULL_ARG\0",
            -2 => b"E_ABI_LEN_OVERFLOW\0",
            -3 => b"E_ABI_INVALID_ARG\0",
            -4 => b"E_ABI_INTERNAL_PANIC\0",
            -101 => b"E_NPKG_TOO_SHORT\0",
            -102 => b"E_NPKG_TOO_LARGE\0",
            -103 => b"E_NPKG_BAD_MAGIC\0",
            -104 => b"E_NPKG_BAD_VERSION\0",
            -105 => b"E_NPKG_UNKNOWN_FLAGS\0",
            -106 => b"E_NPKG_NONZERO_RESERVED\0",
            -107 => b"E_NPKG_FLAG_MISMATCH\0",
            -108 => b"E_NPKG_LENGTH_MISMATCH\0",
            -109 => b"E_NPKG_HEADER_HASH_MISMATCH\0",
            -110 => b"E_NPKG_BAD_SYMTAB\0",
            -111 => b"E_NPKG_SECTION_OOB\0",
            -112 => b"E_NPKG_UNALIGNED_SECTION\0",
            -113 => b"E_NPKG_OVERLAP\0",
            -114 => b"E_NPKG_PADDING_TAMPER\0",
            -115 => b"E_NPKG_SECTION_HASH_MISMATCH\0",
            -116 => b"E_NPKG_PIN_MISMATCH\0",
            -117 => b"E_NPKG_BAD_SYMBOL\0",
            -118 => b"E_NPKG_SYMBOL_FORGED\0",
            -119 => b"E_NPKG_DUPLICATE_SYMBOL\0",
            -120 => b"E_NPKG_UNKNOWN_ISA\0",
            -121 => b"E_NPKG_INVALID_FAT\0",
            -122 => b"E_NPKG_DUPLICATE_ISA\0",
            -123 => b"E_NPKG_SLICE_HASH_MISMATCH\0",
            -124 => b"E_NPKG_PIN_MISMATCH\0",
            -125 => b"E_NPKG_EXEC_TEXT_HASH_MISMATCH\0",
            -126 => b"E_NPKG_LMS_SIGNATURE_INVALID\0",
            -127 => b"E_NPKG_LEGACY_UNREPLAYED_RETIRED\0",
            -128 => b"E_NPKG_V3_MISSING_EMBEDDED_NLD1\0",
            -129 => b"E_NPKG_V3_UNVERIFIED_FORBIDDEN\0",
            -130 => b"E_RELEASE_DEV_KEY_FORBIDDEN\0",
            -131 => b"E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT\0",
            -132 => b"E_NPKG_V3_PROOF_TAMPERED\0",
            -133 => b"E_NPKG_V3_ARTIFACT_BINDING_MISMATCH\0",
            -134 => b"E_NPKG_V3_UNBOUND_STATEMENT\0",
            -135 => b"E_NPKG_V3_BINDING_REQUIRED\0",
            -136 => b"E_NPKG_V3_CODE_BINDING_MISMATCH\0",
            -137 => b"E_NPKG_V3_CODE_NOT_REFERENCED\0",
            -138 => b"E_NPKG_V3_MEANING_CLOSURE_MISMATCH\0",
            -139 => b"E_NPKG_V3_UNAUTHENTICATED\0",
            -150 => b"E_NPKG_PINNED_SPEC_V1_REJECTED\0",
            -151 => b"E_NPKG_PINNED_SPEC_INVALID\0",
            -152 => b"E_NPKG_PINNED_SPEC_MISSING\0",
            -153 => b"E_NPKG_PIN_OFFSET_MISMATCH\0",
            -154 => b"E_NPKG_PIN_MISMATCH\0",
            -155 => b"E_NPKG_TARGET_ISA_REQUIRED\0",
            -156 => b"E_NPKG_ISA_SLICE_NOT_FOUND\0",
            -157 => b"E_NPKG_UNPINNED_SYMBOL\0",
            -158 => b"E_NPKG_WITNESS_MISSING\0",
            -159 => b"E_NPKG_UNEXPECTED_WITNESS\0",
            -160 => b"E_NPKG_WITNESS_HASH_MISMATCH\0",
            -161 => b"E_NPKG_WITNESS_INVALID\0",
            -162 => b"E_NPKG_MANIFEST_DUPLICATE_KEY\0",
            -163 => b"E_NPKG_METADATA_DUPLICATE_KEY\0",
            -164 => b"E_NPKG_WITNESS_DUPLICATE_KEY\0",
            -165 => b"E_NPKG_METADATA_ID_MISMATCH\0",
            -166 => b"E_NPKG_INVALID_METADATA\0",
            -167 => b"E_NPKG_ELF_HEADER\0",
            -168 => b"E_NPKG_ELF_INVALID\0",
            -169 => b"E_NPKG_EXEC_TEXT_MISMATCH\0",
            -170 => b"E_NPKG_SYMTAB_MISMATCH\0",
            -171 => b"E_NPKG_UNSUPPORTED_ELF_KIND\0",
            -172 => b"E_NPKG_PINNED_STMT_MISMATCH\0",
            -201 => b"E_NSTO_TRUNCATED\0",
            -202 => b"E_NSTO_BAD_MAGIC\0",
            -203 => b"E_NSTO_BAD_VERSION\0",
            -204 => b"E_NSTO_BAD_FLAGS\0",
            -205 => b"E_NSTO_UNSUPPORTED_ISA\0",
            -206 => b"E_NSTO_BAD_ENTRY_COUNT\0",
            -207 => b"E_NSTO_BAD_DEP_COUNT\0",
            -208 => b"E_NSTO_BAD_TRAMPOLINE_STRIDE\0",
            -209 => b"E_NSTO_LAYOUT_OVERFLOW\0",
            -210 => b"E_NSTO_BAD_CODE_OFFSET\0",
            -211 => b"E_NSTO_CODE_TOO_SHORT\0",
            -212 => b"E_NSTO_TRAILING_BYTES\0",
            -213 => b"E_NSTO_FILE_TOO_LARGE\0",
            -214 => b"E_NSTO_A64_UNALIGNED\0",
            -215 => b"E_NSTO_DIRTY_HEADER_GAP\0",
            -216 => b"E_NSTO_ENTRY_OOB\0",
            -217 => b"E_NSTO_BAD_SLOT_INDEX\0",
            -218 => b"E_NSTO_BODY_IN_TRAMPOLINES\0",
            -219 => b"E_NSTO_EMPTY_BODY\0",
            -220 => b"E_NSTO_BODY_OOB\0",
            -221 => b"E_NSTO_BODY_OVERLAP_OR_UNSORTED\0",
            -222 => b"E_NSTO_GAP_TOO_LARGE\0",
            -223 => b"E_NSTO_BAD_RESERVED\0",
            -224 => b"E_NSTO_DUPLICATE_CONTRACT_ID\0",
            -225 => b"E_NSTO_TRAMPOLINE_OOB\0",
            -226 => b"E_NSTO_INDIRECT_GADGET_FORBIDDEN\0",
            -227 => b"E_NSTO_BAD_TRAMPOLINE_TARGET\0",
            -228 => b"E_NSTO_BAD_TRAMPOLINE_PAD\0",
            -229 => b"E_NSTO_TRAMPOLINE_DISP_OVERFLOW\0",
            -230 => b"E_NSTO_UNVERIFIED_GAP_BYTES\0",
            -231 => b"E_NSTO_BASE_TABLE_FULL\0",
            -232 => b"E_NSTO_NULL_OR_EMPTY_BASE\0",
            -233 => b"E_NSTO_UNALIGNED_BASE\0",
            -234 => b"E_NSTO_BASE_OVERFLOW\0",
            -235 => b"E_NSTO_BASE_OVERLAP\0",
            -236 => b"E_NSTO_HOTSWAP_ENTRY_SHRINK\0",
            -237 => b"E_NSTO_HOTSWAP_CONTRACT_MISMATCH\0",
            -238 => b"E_NSTO_HOTSWAP_CAP_ESCALATION\0",
            -239 => b"E_NSTO_HOTSWAP_STACK_WIDENED\0",
            -240 => b"E_NSTO_HOTSWAP_ISA_MISMATCH\0",
            -241 => b"E_NSTO_ARTIFACT_PIN_MISMATCH\0",
            -242 => b"E_NSTO_CODE_PIN_MISMATCH\0",
            -243 => b"E_NSTO_ISA_MISMATCH\0",
            -301 => b"E_NLD1_TOO_LARGE\0",
            -302 => b"E_DELTA_INVALID_MAGIC\0",
            -303 => b"E_DELTA_UNSUPPORTED_VERSION\0",
            -304 => b"E_DELTA_INVALID_FLAGS\0",
            -305 => b"E_DELTA_TRUNCATED\0",
            -306 => b"E_DELTA_TRAILING_BYTES\0",
            -307 => b"E_DELTA_PAYLOAD_HASH_MISMATCH\0",
            -308 => b"E_DELTA_BASE_CLOSURE_MISMATCH\0",
            -309 => b"E_DELTA_SHADOWS_BASE_DECL\0",
            -310 => b"E_DELTA_DUPLICATE_DECL\0",
            -311 => b"E_DELTA_FORBIDDEN_AXIOM\0",
            -312 => b"E_DELTA_INVALID_INDEX\0",
            -313 => b"E_NLD1_MISSING_SYMBOL_DELTA\0",
            -314 => b"E_NLD1_BASE_INVALID\0",
            -315 => b"E_KERNEL_TYPE_MISMATCH\0",
            -316 => b"E_KERNEL_UNKNOWN_CONST\0",
            -317 => b"E_NLD1_KERNEL_REJECTED\0",
            -318 => b"E_NLD1_DELTA_PIN_MISMATCH\0",
            -319 => b"E_NLD1_BASE_PIN_MISMATCH\0",
            -401 => b"E_STDLIB_JSON_SYNTAX\0",
            -402 => b"E_STDLIB_JSON_DUPLICATE_KEY\0",
            -403 => b"E_STDLIB_JSON_DEPTH_EXCEEDED\0",
            -404 => b"E_STDLIB_JSON_INVALID_ESCAPE\0",
            -405 => b"E_STDLIB_JSON_TRAILING_GARBAGE\0",
            -406 => b"E_STDLIB_INVALID_UTF8\0",
            -407 => b"E_STDLIB_DNS_INVALID\0",
            -408 => b"E_STDLIB_ASN1_DER_INVALID\0",
            -409 => b"E_STDLIB_MCP_LEN\0",
            -410 => b"E_STDLIB_MCP_FORBIDDEN_CHAR\0",
            -411 => b"E_STDLIB_MCP_TRAVERSAL\0",
            -412 => b"E_STDLIB_MCP_METHOD_DENIED\0",
            _ => b"E_ABI_UNKNOWN_STATUS\0",
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleNpkgVerifyOut {
    pub version: u32,
    pub flags: u32,
    pub elf_kind: u32,
    pub is_fat_multi_isa: u32,
    pub sym_count: u32,
    pub fat_slice_count: u32,
    pub selected_isa_wire_id: u32,
    pub reserved: u32,
    pub symtab_off: u64,
    pub metadata_off: u64,
    pub metadata_len: u64,
    pub payload_off: u64,
    pub payload_len: u64,
    pub exec_text_off: u64,
    pub exec_text_len: u64,
    pub witness_off: u64,
    pub witness_len: u64,
    pub approval_off: u64,
    pub approval_len: u64,
    pub total_file_len: u64,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub npkg_blake3: [u8; 32],
}

impl NobleNpkgVerifyOut {
    pub const fn zeroed() -> Self {
        Self {
            version: 0,
            flags: 0,
            elf_kind: 0,
            is_fat_multi_isa: 0,
            sym_count: 0,
            fat_slice_count: 0,
            selected_isa_wire_id: 0,
            reserved: 0,
            symtab_off: 0,
            metadata_off: 0,
            metadata_len: 0,
            payload_off: 0,
            payload_len: 0,
            exec_text_off: 0,
            exec_text_len: 0,
            witness_off: 0,
            witness_len: 0,
            approval_off: 0,
            approval_len: 0,
            total_file_len: 0,
            spec_id: [0u8; 32],
            contract_id: [0u8; 32],
            abi_id: [0u8; 32],
            artifact_blake3: [0u8; 32],
            exec_text_blake3: [0u8; 32],
            npkg_blake3: [0u8; 32],
        }
    }

    #[cfg(feature = "std")]
    fn from_view(
        view: &NpkgStructuralView<'_>,
        selected_isa_wire_id: u32,
        npkg_blake3: [u8; 32],
    ) -> Self {
        let elf_kind = match view.elf_kind() {
            NpkgElfKind::Exec => 0u32,
            NpkgElfKind::Dyn => 1u32,
        };
        Self {
            version: view.version(),
            flags: view.flags(),
            elf_kind,
            is_fat_multi_isa: if view.is_fat_multi_isa() { 1u32 } else { 0u32 },
            sym_count: view.symtab_count(),
            fat_slice_count: view.fat_slices().len() as u32,
            selected_isa_wire_id,
            reserved: 0u32,
            symtab_off: view.symtab_off(),
            metadata_off: view.metadata_off(),
            metadata_len: view.metadata_len(),
            payload_off: view.payload_off(),
            payload_len: view.payload_len(),
            exec_text_off: view.exec_text_off(),
            exec_text_len: view.exec_text_len(),
            witness_off: view.witness_off(),
            witness_len: view.witness_len(),
            approval_off: view.approval_off(),
            approval_len: view.approval_len(),
            total_file_len: view.total_file_len(),
            spec_id: *view.spec_id(),
            contract_id: *view.contract_id(),
            abi_id: *view.abi_id(),
            artifact_blake3: *view.artifact_blake3(),
            exec_text_blake3: *view.exec_text_blake3(),
            npkg_blake3,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleNpkgNld1VerifyOut {
    /// 1 only when consumer statements AND code bindings bound every symbol
    /// (`noble_stdlib_admit_npkg_v3`). `noble_abi_verify_npkg_nld1` and
    /// `noble_abi_verify_npkg_v3` take neither, so they always write 0 (audit F2).
    pub admitted: u32,
    pub npkg_version: u32,
    pub npkg_flags: u32,
    pub sym_count: u32,
    pub base_decl_count: u32,
    pub delta_checked_decls: u32,
    pub delta_checked_theorems: u32,
    pub delta_checked_defs: u32,
    pub exec_text_off: u64,
    pub exec_text_len: u64,
    pub steps_used: u64,
    pub delta_wire_bytes: u64,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub npkg_blake3: [u8; 32],
    pub base_closure_blake3: [u8; 32],
    pub delta_payload_blake3: [u8; 32],
}

impl NobleNpkgNld1VerifyOut {
    pub const fn zeroed() -> Self {
        Self {
            admitted: 0,
            npkg_version: 0,
            npkg_flags: 0,
            sym_count: 0,
            base_decl_count: 0,
            delta_checked_decls: 0,
            delta_checked_theorems: 0,
            delta_checked_defs: 0,
            exec_text_off: 0,
            exec_text_len: 0,
            steps_used: 0,
            delta_wire_bytes: 0,
            spec_id: [0u8; 32],
            contract_id: [0u8; 32],
            abi_id: [0u8; 32],
            exec_text_blake3: [0u8; 32],
            npkg_blake3: [0u8; 32],
            base_closure_blake3: [0u8; 32],
            delta_payload_blake3: [0u8; 32],
        }
    }

    /// Summary of a v1/v2 container plus a replayed sidecar `NLD1` delta. The delta proves a
    /// theorem the producer named (`target_root`), checked against no consumer statement and
    /// bound to no code bytes, so this is never admission: `admitted` is 0 (audit F2).
    #[cfg(feature = "std")]
    fn from_verified(
        view: &NpkgStructuralView<'_>,
        npkg_blake3: [u8; 32],
        report: &BinaryDeltaKernelReport,
    ) -> Result<Self, AbiStatus> {
        Ok(Self {
            admitted: 0u32,
            npkg_version: view.version(),
            npkg_flags: view.flags(),
            sym_count: view.symtab_count(),
            base_decl_count: u32::try_from(report.base_decl_count())
                .map_err(|_| AbiStatus::LenOverflow)?,
            delta_checked_decls: u32::try_from(report.delta_checked_decls())
                .map_err(|_| AbiStatus::LenOverflow)?,
            delta_checked_theorems: u32::try_from(report.delta_checked_theorems())
                .map_err(|_| AbiStatus::LenOverflow)?,
            delta_checked_defs: u32::try_from(report.delta_checked_defs())
                .map_err(|_| AbiStatus::LenOverflow)?,
            exec_text_off: view.exec_text_off(),
            exec_text_len: view.exec_text_len(),
            steps_used: report.steps_used(),
            delta_wire_bytes: u64::try_from(report.delta_wire_bytes())
                .map_err(|_| AbiStatus::LenOverflow)?,
            spec_id: *view.spec_id(),
            contract_id: *view.contract_id(),
            abi_id: *view.abi_id(),
            exec_text_blake3: *view.exec_text_blake3(),
            npkg_blake3,
            base_closure_blake3: report.base_closure_blake3(),
            delta_payload_blake3: report.delta_payload_blake3(),
        })
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleNstoVerifyOut {
    pub version: u32,
    pub isa_wire_id: u32,
    pub entry_count: u32,
    pub dep_count: u32,
    pub trampoline_stride: u32,
    pub reserved: u32,
    pub code_offset: u64,
    pub code_len: u64,
    pub trampoline_end: u64,
    pub artifact_blake3: [u8; 32],
    pub code_blake3: [u8; 32],
}

impl NobleNstoVerifyOut {
    pub const fn zeroed() -> Self {
        Self {
            version: 0,
            isa_wire_id: 0,
            entry_count: 0,
            dep_count: 0,
            trampoline_stride: 0,
            reserved: 0,
            code_offset: 0,
            code_len: 0,
            trampoline_end: 0,
            artifact_blake3: [0u8; 32],
            code_blake3: [0u8; 32],
        }
    }

    #[cfg(feature = "std")]
    fn from_artifact(art: &NstoArtifact) -> Self {
        Self {
            version: art.version(),
            isa_wire_id: art.isa().wire_id(),
            entry_count: art.entry_count(),
            dep_count: art.dep_count(),
            trampoline_stride: art.trampoline_stride(),
            reserved: 0u32,
            code_offset: art.code_offset(),
            code_len: art.code_len(),
            trampoline_end: art.trampoline_end(),
            artifact_blake3: art.artifact_blake3(),
            code_blake3: art.code_blake3(),
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleBaseTableSlotDesc {
    pub dep_idx: u32,
    pub entry_count: u32,
    pub isa_wire_id: u32,
    pub reserved: u32,
    pub base_addr: u64,
    pub code_len: u64,
    pub generation: u64,
    pub artifact_blake3: [u8; 32],
    pub code_blake3: [u8; 32],
}

// Compile-time layout assertions matching `include/noble_verify_abi.h` on 64-bit LP64/LLP64.
const _: () = assert!(size_of::<NobleNpkgVerifyOut>() == 32 + 96 + 192);
const _: () = assert!(size_of::<NobleNpkgNld1VerifyOut>() == 32 + 32 + 224);
const _: () = assert!(size_of::<NobleNstoVerifyOut>() == 24 + 24 + 64);
const _: () = assert!(size_of::<NobleBaseTableSlotDesc>() == 16 + 24 + 64);
const _: () = assert!(NPKG_MAX_METADATA_BYTES <= NPKG_MAX_FILE_BYTES);
const _: () = assert!(NSTO_MAX_BASE_SLOTS == 64);

fn check_ptr_range(addr: usize, byte_len: usize) -> Result<(), AbiStatus> {
    if byte_len > isize::MAX as usize {
        return Err(AbiStatus::LenOverflow);
    }
    if addr.checked_add(byte_len).is_none() {
        return Err(AbiStatus::LenOverflow);
    }
    Ok(())
}

unsafe fn borrow_required_bytes<'a>(
    ptr: *const u8,
    len: usize,
    max_len: usize,
    too_large_err: AbiStatus,
) -> Result<&'a [u8], AbiStatus> {
    if ptr.is_null() {
        return Err(AbiStatus::NullArg);
    }
    if len > max_len {
        return Err(too_large_err);
    }
    check_ptr_range(ptr as usize, len)?;
    Ok(unsafe { slice::from_raw_parts(ptr, len) })
}

#[cfg(feature = "std")]
unsafe fn borrow_optional_bytes<'a>(
    ptr: *const u8,
    len: usize,
    max_len: usize,
) -> Result<Option<&'a [u8]>, AbiStatus> {
    if ptr.is_null() {
        if len != 0 {
            return Err(AbiStatus::NullArg);
        }
        return Ok(None);
    }
    if len == 0 {
        return Ok(None);
    }
    if len > max_len {
        return Err(AbiStatus::LenOverflow);
    }
    check_ptr_range(ptr as usize, len)?;
    Ok(Some(unsafe { slice::from_raw_parts(ptr, len) }))
}

#[cfg(feature = "std")]
unsafe fn borrow_optional_pin32(ptr: *const u8) -> Result<Option<[u8; 32]>, AbiStatus> {
    if ptr.is_null() {
        return Ok(None);
    }
    check_ptr_range(ptr as usize, 32)?;
    let raw = unsafe { slice::from_raw_parts(ptr, 32) };
    let mut out = [0u8; 32];
    out.copy_from_slice(raw);
    Ok(Some(out))
}

unsafe fn write_optional_out<T: Copy>(ptr: *mut T, value: T) -> Result<(), AbiStatus> {
    if ptr.is_null() {
        return Ok(());
    }
    check_ptr_range(ptr as usize, size_of::<T>())?;
    unsafe {
        // Use unaligned write so FFI callers passing byte-backed buffers (e.g., JS Uint8Array)
        // never trigger alignment UB.
        ptr.write_unaligned(value);
    }
    Ok(())
}

fn run_abi_boundary<F>(f: F) -> i32
where
    F: FnOnce() -> Result<(), AbiStatus>,
{
    #[cfg(feature = "std")]
    {
        match std::panic::catch_unwind(AssertUnwindSafe(f)) {
            Ok(Ok(())) => AbiStatus::Ok.as_i32(),
            Ok(Err(code)) => code.as_i32(),
            Err(_) => AbiStatus::InternalPanic.as_i32(),
        }
    }
    #[cfg(not(feature = "std"))]
    {
        match f() {
            Ok(()) => AbiStatus::Ok.as_i32(),
            Err(code) => code.as_i32(),
        }
    }
}

#[no_mangle]
pub extern "C" fn noble_verify_abi_version() -> u32 {
    NOBLE_VERIFY_ABI_VERSION
}

#[no_mangle]
pub extern "C" fn noble_verify_abi_status_code(status: i32) -> *const c_char {
    AbiStatus::status_cstr_bytes(status).as_ptr() as *const c_char
}

/// Zero-alloc `#![no_std]` bare-metal `.npkg` v1/v2 verifier backed directly by
/// Verus-verified `noble_pcc_elf_core::npkg_header_core` + pure BLAKE3 (`r[DSHELL-C99-01]`).
#[no_mangle]
pub unsafe extern "C" fn noble_baremetal_verify_npkg_abi(
    npkg_ptr: *const u8,
    npkg_len: usize,
    out: *mut NobleNpkgVerifyOut,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                let _ = write_optional_out(out, NobleNpkgVerifyOut::zeroed());
            }
        }
        let npkg_bytes = unsafe {
            borrow_required_bytes(
                npkg_ptr,
                npkg_len,
                NPKG_MAX_FILE_BYTES as usize,
                AbiStatus::NpkgTooLarge,
            )
        }?;
        let summary = baremetal_npkg::verify_npkg_baremetal(npkg_bytes)?;
        unsafe { write_optional_out(out, summary) }?;
        Ok(())
    })
}

/// Zero-alloc `#![no_std]` pure BLAKE3-256 helper for freestanding bare-metal targets.
#[no_mangle]
pub unsafe extern "C" fn noble_baremetal_blake3_abi(
    data_ptr: *const u8,
    data_len: usize,
    out_digest_32: *mut u8,
) -> i32 {
    run_abi_boundary(|| {
        if out_digest_32.is_null() {
            return Err(AbiStatus::NullArg);
        }
        check_ptr_range(out_digest_32 as usize, 32)?;
        let out_slice = unsafe { slice::from_raw_parts_mut(out_digest_32, 32) };
        out_slice.fill(0u8);
        let input: &[u8] = if data_len == 0 {
            &[]
        } else {
            unsafe {
                borrow_required_bytes(
                    data_ptr,
                    data_len,
                    NPKG_MAX_FILE_BYTES as usize,
                    AbiStatus::LenOverflow,
                )
            }?
        };
        let digest = blake3::hash(input);
        out_slice.copy_from_slice(digest.as_bytes());
        Ok(())
    })
}

#[cfg(feature = "std")]
fn verify_npkg_v2_inner(
    npkg_bytes: &[u8],
    manifest_bytes: Option<&[u8]>,
    target_isa_wire_id: u32,
    expected_spec_id: Option<[u8; 32]>,
    expected_exec_text_blake3: Option<[u8; 32]>,
    expected_artifact_blake3: Option<[u8; 32]>,
    lookup_sym: Option<&str>,
) -> Result<NobleNpkgVerifyOut, AbiStatus> {
    let target_isa = if target_isa_wire_id == 0 {
        None
    } else {
        Some(NpkgCoreIsaProfile::from_wire_id(target_isa_wire_id).ok_or(AbiStatus::NpkgUnknownIsa)?)
    };

    // Fail closed when neither a pinned manifest nor any cryptographic content pin is supplied
    // (use `noble_baremetal_verify_npkg_abi` explicitly for structural-only container inspection).
    if manifest_bytes.is_none()
        && expected_spec_id.is_none()
        && expected_exec_text_blake3.is_none()
        && expected_artifact_blake3.is_none()
    {
        return Err(AbiStatus::InvalidArg);
    }

    let view = verify_npkg_structural_bytes(npkg_bytes)
        .map_err(|e| AbiStatus::from_npkg_core_kind(e.kind))?;

    if let Some(exp_spec) = expected_spec_id {
        if !ct_root_eq(view.spec_id(), &exp_spec) {
            return Err(AbiStatus::NpkgSpecIdMismatch);
        }
    }
    if let Some(exp_exec) = expected_exec_text_blake3 {
        if !ct_root_eq(view.exec_text_blake3(), &exp_exec) {
            return Err(AbiStatus::NpkgExecTextHashMismatch);
        }
    }
    if let Some(exp_art) = expected_artifact_blake3 {
        if !ct_root_eq(view.artifact_blake3(), &exp_art) {
            return Err(AbiStatus::NpkgArtifactHashMismatch);
        }
    }

    let selected_isa_wire_id = if let Some(m_bytes) = manifest_bytes {
        manifest_elf::verify_hosted_manifest_and_elf(&view, m_bytes, target_isa, lookup_sym)?
    } else {
        let sel_id = if let Some(profile) = target_isa {
            if view.is_fat_multi_isa()
                && !view
                    .fat_slices()
                    .iter()
                    .any(|s| s.isa_profile() == profile)
            {
                return Err(AbiStatus::NpkgIsaSliceNotFound);
            }
            profile.wire_id()
        } else {
            0u32
        };
        if let Some(sym_name) = lookup_sym {
            let found = view.symbols().iter().any(|s| {
                s.name() == sym_name
                    && match target_isa {
                        None => true,
                        Some(p) => s.isa() == p.as_str(),
                    }
            });
            if !found {
                return Err(AbiStatus::NpkgUnpinnedSymbol);
            }
        }
        sel_id
    };

    let npkg_blake3 = *blake3::hash(npkg_bytes).as_bytes();
    Ok(NobleNpkgVerifyOut::from_view(
        &view,
        selected_isa_wire_id,
        npkg_blake3,
    ))
}

#[cfg(feature = "std")]
#[no_mangle]
pub unsafe extern "C" fn noble_verify_npkg_v2_abi(
    npkg_ptr: *const u8,
    npkg_len: usize,
    manifest_ptr: *const u8,
    manifest_len: usize,
    target_isa_wire_id: u32,
    expected_spec_id_32: *const u8,
    expected_exec_text_blake3_32: *const u8,
    expected_artifact_blake3_32: *const u8,
    lookup_sym_ptr: *const u8,
    lookup_sym_len: usize,
    out: *mut NobleNpkgVerifyOut,
) -> i32 {
    let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        if !out.is_null() {
            unsafe {
                let _ = write_optional_out(out, NobleNpkgVerifyOut::zeroed());
            }
        }
        let npkg_bytes = unsafe {
            borrow_required_bytes(
                npkg_ptr,
                npkg_len,
                NPKG_MAX_FILE_BYTES as usize,
                AbiStatus::NpkgTooLarge,
            )
        }?;
        let manifest_bytes =
            unsafe { borrow_optional_bytes(manifest_ptr, manifest_len, MAX_MANIFEST_JSON_BYTES) }?;
        let exp_spec = unsafe { borrow_optional_pin32(expected_spec_id_32) }?;
        let exp_exec = unsafe { borrow_optional_pin32(expected_exec_text_blake3_32) }?;
        let exp_art = unsafe { borrow_optional_pin32(expected_artifact_blake3_32) }?;
        let lookup_sym_raw =
            unsafe { borrow_optional_bytes(lookup_sym_ptr, lookup_sym_len, MAX_LOOKUP_SYM_BYTES) }?;
        let lookup_sym = match lookup_sym_raw {
            None => None,
            Some(b) => Some(core::str::from_utf8(b).map_err(|_| AbiStatus::InvalidArg)?),
        };

        let summary = verify_npkg_v2_inner(
            npkg_bytes,
            manifest_bytes,
            target_isa_wire_id,
            exp_spec,
            exp_exec,
            exp_art,
            lookup_sym,
        )?;
        unsafe { write_optional_out(out, summary) }?;
        Ok::<(), AbiStatus>(())
    }));

    match res {
        Ok(Ok(())) => AbiStatus::Ok.as_i32(),
        Ok(Err(code)) => code.as_i32(),
        Err(_) => AbiStatus::InternalPanic.as_i32(),
    }
}

#[cfg(feature = "std")]
fn cached_base_checkpoint(base_ndjson: &[u8]) -> Result<Arc<BaseEnvCheckpoint>, AbiStatus> {
    if base_ndjson.is_empty() {
        return Err(AbiStatus::Nld1BaseInvalid);
    }
    let key = *blake3::hash(base_ndjson).as_bytes();
    static CACHE: OnceLock<Mutex<BTreeMap<[u8; 32], Arc<BaseEnvCheckpoint>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(hit) = guard.get(&key) {
            return Ok(Arc::clone(hit));
        }
    }
    let kernel = NoStdLeanKernel::new();
    let limits = KernelCheckLimits::default_nostd();
    let ckpt = kernel
        .checkpoint_base_env(
            base_ndjson,
            BaseCheckpointRoots::AllDeclsInDag,
            MAX_NLD1_BASE_NDJSON_BYTES,
            &limits,
        )
        .map_err(|_| AbiStatus::Nld1BaseInvalid)?;
    let arc = Arc::new(ckpt);
    if let Ok(mut guard) = cache.lock() {
        if guard.len() >= MAX_CACHED_BASE_CHECKPOINTS {
            if let Some(oldest_key) = guard.keys().next().copied() {
                guard.remove(&oldest_key);
            }
        }
        guard.insert(key, Arc::clone(&arc));
    }
    Ok(arc)
}

#[cfg(feature = "std")]
enum WitnessNld1Commitment {
    None,
    Nld1WireBlake3([u8; 32]),
    DeltaPayloadBlake3([u8; 32]),
    Invalid,
}

#[cfg(feature = "std")]
fn decode_hex_32(raw: &str) -> Option<[u8; 32]> {
    if raw.len() != 64 {
        return None;
    }
    let bytes = raw.as_bytes();
    let mut out = [0u8; 32];
    for idx in 0..32 {
        let hi = match bytes[idx * 2] {
            b'0'..=b'9' => bytes[idx * 2] - b'0',
            b'a'..=b'f' => bytes[idx * 2] - b'a' + 10,
            b'A'..=b'F' => bytes[idx * 2] - b'A' + 10,
            _ => return None,
        };
        let lo = match bytes[idx * 2 + 1] {
            b'0'..=b'9' => bytes[idx * 2 + 1] - b'0',
            b'a'..=b'f' => bytes[idx * 2 + 1] - b'a' + 10,
            b'A'..=b'F' => bytes[idx * 2 + 1] - b'A' + 10,
            _ => return None,
        };
        out[idx] = (hi << 4) | lo;
    }
    Some(out)
}

#[cfg(feature = "std")]
fn find_json_string_field<'a>(bytes: &'a [u8], quoted_key: &[u8]) -> Option<Option<&'a str>> {
    let mut pos = 0usize;
    while pos + quoted_key.len() <= bytes.len() {
        if &bytes[pos..pos + quoted_key.len()] == quoted_key {
            let mut cur = pos + quoted_key.len();
            while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                cur += 1;
            }
            if cur < bytes.len() && bytes[cur] == b':' {
                cur += 1;
                while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                    cur += 1;
                }
                if cur >= bytes.len() || bytes[cur] != b'"' {
                    return Some(None);
                }
                cur += 1;
                let start = cur;
                while cur < bytes.len() && bytes[cur] != b'"' {
                    if bytes[cur] == b'\\' {
                        return Some(None);
                    }
                    cur += 1;
                }
                if cur >= bytes.len() {
                    return Some(None);
                }
                return Some(core::str::from_utf8(&bytes[start..cur]).ok());
            }
        }
        pos += 1;
    }
    None
}

#[cfg(feature = "std")]
fn extract_witness_nld1_commitment(witness_slice: &[u8]) -> WitnessNld1Commitment {
    if witness_slice.is_empty() {
        return WitnessNld1Commitment::None;
    }
    if witness_slice.len() == 32 {
        let mut digest = [0u8; 32];
        digest.copy_from_slice(witness_slice);
        return WitnessNld1Commitment::Nld1WireBlake3(digest);
    }
    if let Some(opt_str) = find_json_string_field(witness_slice, b"\"nld1_blake3\"") {
        let Some(digest) = opt_str.and_then(decode_hex_32) else {
            return WitnessNld1Commitment::Invalid;
        };
        return WitnessNld1Commitment::Nld1WireBlake3(digest);
    }
    if let Some(opt_str) = find_json_string_field(witness_slice, b"\"delta_payload_blake3\"") {
        let Some(digest) = opt_str.and_then(decode_hex_32) else {
            return WitnessNld1Commitment::Invalid;
        };
        return WitnessNld1Commitment::DeltaPayloadBlake3(digest);
    }
    WitnessNld1Commitment::None
}

#[cfg(feature = "std")]
fn verify_npkg_nld1_inner(
    npkg_bytes: &[u8],
    base_ndjson: &[u8],
    nld1_bytes: &[u8],
    target_root: &str,
    expected_spec_id: Option<[u8; 32]>,
    expected_exec_text_blake3: Option<[u8; 32]>,
    expected_base_closure_blake3: Option<[u8; 32]>,
    expected_delta_payload_blake3: Option<[u8; 32]>,
) -> Result<NobleNpkgNld1VerifyOut, AbiStatus> {
    if target_root.trim().is_empty() || target_root != target_root.trim() {
        return Err(AbiStatus::Nld1MissingSymbolDelta);
    }
    if nld1_bytes.is_empty() {
        return Err(AbiStatus::Nld1MissingSymbolDelta);
    }

    // 1. Verify `.npkg` structural integrity + optional content pins FIRST.
    let view = verify_npkg_structural_bytes(npkg_bytes)
        .map_err(|e| AbiStatus::from_npkg_core_kind(e.kind))?;

    if let Some(exp_spec) = expected_spec_id {
        if !ct_root_eq(view.spec_id(), &exp_spec) {
            return Err(AbiStatus::NpkgSpecIdMismatch);
        }
    }
    if let Some(exp_exec) = expected_exec_text_blake3 {
        if !ct_root_eq(view.exec_text_blake3(), &exp_exec) {
            return Err(AbiStatus::NpkgExecTextHashMismatch);
        }
    }

    // 2. Verify or reuse sealed `#![no_std]` BaseEnvCheckpoint.
    let checkpoint = cached_base_checkpoint(base_ndjson)?;
    if let Some(exp_base) = expected_base_closure_blake3 {
        if !ct_root_eq(&checkpoint.closure_blake3(), &exp_base) {
            return Err(AbiStatus::Nld1BasePinMismatch);
        }
    }
    // Fail closed if `target_root` is already in base (cannot bypass missing symbol delta!).
    if checkpoint.base_decl_names().contains(target_root) {
        return Err(AbiStatus::Nld1MissingSymbolDelta);
    }

    // 3. Independently decode and CIC-typecheck the `NLD1` binary Merkle-delta export.
    let kernel = NoStdLeanKernel::new();
    let policy = DeltaVerifyPolicy::for_target_root(target_root);
    let report = kernel
        .verify_binary_delta_export(&checkpoint, nld1_bytes, &policy)
        .map_err(|e| AbiStatus::from_nld1_error_code(e.code))?;

    // Must actually prove at least one new delta declaration + theorem (reject empty deltas).
    if report.delta_checked_decls() == 0 || report.delta_checked_theorems() == 0 {
        return Err(AbiStatus::Nld1MissingSymbolDelta);
    }
    if let Some(exp_delta) = expected_delta_payload_blake3 {
        if !ct_root_eq(&report.delta_payload_blake3(), &exp_delta) {
            return Err(AbiStatus::Nld1DeltaPinMismatch);
        }
    }

    // 4. Cryptographically bind `nld1_bytes` to `npkg_bytes` so an unrelated trivial `NLD1`
    //    can NEVER pair with an arbitrary `.npkg`: require EITHER an authenticated `.npkg`
    //    witness-section commitment (`nld1_blake3` / `delta_payload_blake3`) matching this
    //    exact `NLD1` OR caller-supplied pins binding BOTH the `.npkg` AND `NLD1` delta!
    let nld1_wire_blake3 = *blake3::hash(nld1_bytes).as_bytes();
    let witness_bound = match extract_witness_nld1_commitment(view.witness_slice()) {
        WitnessNld1Commitment::Nld1WireBlake3(expected) => {
            if !ct_root_eq(&nld1_wire_blake3, &expected) {
                return Err(AbiStatus::Nld1DeltaPinMismatch);
            }
            true
        }
        WitnessNld1Commitment::DeltaPayloadBlake3(expected) => {
            if !ct_root_eq(&report.delta_payload_blake3(), &expected) {
                return Err(AbiStatus::Nld1DeltaPinMismatch);
            }
            true
        }
        WitnessNld1Commitment::Invalid => return Err(AbiStatus::Nld1DeltaPinMismatch),
        WitnessNld1Commitment::None => false,
    };
    let caller_pinned_both = expected_delta_payload_blake3.is_some()
        && (expected_spec_id.is_some() || expected_exec_text_blake3.is_some());
    if !witness_bound && !caller_pinned_both {
        return Err(AbiStatus::Nld1DeltaPinMismatch);
    }

    let npkg_blake3 = *blake3::hash(npkg_bytes).as_bytes();
    NobleNpkgNld1VerifyOut::from_verified(&view, npkg_blake3, &report)
}

#[cfg(feature = "std")]
#[no_mangle]
pub unsafe extern "C" fn noble_abi_verify_npkg_nld1(
    npkg_ptr: *const u8,
    npkg_len: usize,
    base_ndjson_ptr: *const u8,
    base_ndjson_len: usize,
    nld1_ptr: *const u8,
    nld1_len: usize,
    target_root_ptr: *const u8,
    target_root_len: usize,
    expected_spec_id_32: *const u8,
    expected_exec_text_blake3_32: *const u8,
    expected_base_closure_blake3_32: *const u8,
    expected_delta_payload_blake3_32: *const u8,
    out: *mut NobleNpkgNld1VerifyOut,
) -> i32 {
    let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        if !out.is_null() {
            unsafe {
                let _ = write_optional_out(out, NobleNpkgNld1VerifyOut::zeroed());
            }
        }
        let npkg_bytes = unsafe {
            borrow_required_bytes(
                npkg_ptr,
                npkg_len,
                NPKG_MAX_FILE_BYTES as usize,
                AbiStatus::NpkgTooLarge,
            )
        }?;
        let base_ndjson = unsafe {
            borrow_required_bytes(
                base_ndjson_ptr,
                base_ndjson_len,
                MAX_NLD1_BASE_NDJSON_BYTES,
                AbiStatus::Nld1TooLarge,
            )
        }?;
        let nld1_bytes = unsafe {
            borrow_required_bytes(
                nld1_ptr,
                nld1_len,
                MAX_DELTA_WIRE_BYTES,
                AbiStatus::Nld1TooLarge,
            )
        }?;
        let target_root_raw = unsafe {
            borrow_required_bytes(
                target_root_ptr,
                target_root_len,
                MAX_LOOKUP_SYM_BYTES,
                AbiStatus::InvalidArg,
            )
        }?;
        let target_root = core::str::from_utf8(target_root_raw).map_err(|_| AbiStatus::InvalidArg)?;
        let exp_spec = unsafe { borrow_optional_pin32(expected_spec_id_32) }?;
        let exp_exec = unsafe { borrow_optional_pin32(expected_exec_text_blake3_32) }?;
        let exp_base = unsafe { borrow_optional_pin32(expected_base_closure_blake3_32) }?;
        let exp_delta = unsafe { borrow_optional_pin32(expected_delta_payload_blake3_32) }?;

        let summary = verify_npkg_nld1_inner(
            npkg_bytes,
            base_ndjson,
            nld1_bytes,
            target_root,
            exp_spec,
            exp_exec,
            exp_base,
            exp_delta,
        )?;
        unsafe { write_optional_out(out, summary) }?;
        Ok::<(), AbiStatus>(())
    }));

    match res {
        Ok(Ok(())) => AbiStatus::Ok.as_i32(),
        Ok(Err(code)) => code.as_i32(),
        Err(_) => AbiStatus::InternalPanic.as_i32(),
    }
}

#[cfg(feature = "std")]
fn map_npkg_v3_err_to_abi(kind: noble_verify_core::npkg_v3_core::NpkgV3ErrorKind) -> AbiStatus {
    use noble_verify_core::npkg_v3_core::NpkgV3ErrorKind;
    match kind {
        NpkgV3ErrorKind::LegacyUnreplayedRetired => AbiStatus::NpkgLegacyUnreplayedRetired,
        NpkgV3ErrorKind::MissingEmbeddedNld1 => AbiStatus::NpkgV3MissingEmbeddedNld1,
        NpkgV3ErrorKind::UnverifiedForbidden => AbiStatus::NpkgV3UnverifiedForbidden,
        NpkgV3ErrorKind::ProofTampered => AbiStatus::NpkgV3ProofTampered,
        NpkgV3ErrorKind::ArtifactBindingMismatch => AbiStatus::NpkgV3ArtifactBindingMismatch,
        NpkgV3ErrorKind::UnboundStatement => AbiStatus::NpkgV3UnboundStatement,
        NpkgV3ErrorKind::BindingRequired => AbiStatus::NpkgV3BindingRequired,
        NpkgV3ErrorKind::CodeBindingMismatch => AbiStatus::NpkgV3CodeBindingMismatch,
        NpkgV3ErrorKind::CodeNotReferenced => AbiStatus::NpkgV3CodeNotReferenced,
        NpkgV3ErrorKind::MeaningClosureMismatch => AbiStatus::NpkgV3MeaningClosureMismatch,
        NpkgV3ErrorKind::SpecIdMismatch => AbiStatus::NpkgSpecIdMismatch,
        NpkgV3ErrorKind::ReplayFailed => AbiStatus::Nld1KernelRejected,
        NpkgV3ErrorKind::LmsSignatureInvalid => AbiStatus::NpkgLmsSignatureInvalid,
        NpkgV3ErrorKind::Unauthenticated => AbiStatus::NpkgV3Unauthenticated,
        NpkgV3ErrorKind::DevKeyForbidden => AbiStatus::ReleaseDevKeyForbidden,
        NpkgV3ErrorKind::UnreplayedForbiddenByDefault => {
            AbiStatus::ReleaseUnreplayedForbiddenByDefault
        }
        NpkgV3ErrorKind::StructuralInvalid => AbiStatus::NpkgBadVersion,
        // No exported symbol for the requested machine architecture (audit F5).
        NpkgV3ErrorKind::ExecArchAbsent => AbiStatus::NpkgIsaSliceNotFound,
        // Integrity-only `*CodeNonEmpty` predicate cannot satisfy ISA-refinement admission (audit P1-2).
        NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement => AbiStatus::NpkgV3UnboundStatement,
    }
}

#[cfg(feature = "std")]
enum ParsedV3PqcAuth {
    Lms(noble_verify_core::LmsPublicKey, noble_verify_core::LmsSignature),
    Hss(
        noble_verify_core::pqc_lms::HssPublicKey,
        noble_verify_core::pqc_lms::HssSignature,
    ),
}

/// Production `.npkg` v3 C-ABI verifier with UNCONDITIONAL `#![no_std]` `NoStdLeanKernel`
/// CIC replay of 100% of embedded `NLD1` proof deltas before `mprotect(RX)` (`r[NPKGV3-LOADER-01]`).
/// Supports both 1-level LMS (56B pubkey) and 2-level HSS (60B pubkey).
#[cfg(feature = "std")]
#[no_mangle]
pub unsafe extern "C" fn noble_abi_verify_npkg_v3(
    npkg_ptr: *const u8,
    npkg_len: usize,
    base_ndjson_ptr: *const u8,
    base_ndjson_len: usize,
    expected_spec_id_32: *const u8,
    expected_exec_text_blake3_32: *const u8,
    lms_pubkey_ptr: *const u8,
    lms_pubkey_len: usize,
    lms_sig_ptr: *const u8,
    lms_sig_len: usize,
    require_prod_key_custody: u32,
    out: *mut NobleNpkgNld1VerifyOut,
) -> i32 {
    let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        if !out.is_null() {
            unsafe {
                let _ = write_optional_out(out, NobleNpkgNld1VerifyOut::zeroed());
            }
        }
        let npkg_bytes = unsafe {
            borrow_required_bytes(
                npkg_ptr,
                npkg_len,
                NPKG_MAX_FILE_BYTES as usize,
                AbiStatus::NpkgTooLarge,
            )
        }?;
        let base_ndjson = unsafe {
            borrow_required_bytes(
                base_ndjson_ptr,
                base_ndjson_len,
                MAX_NLD1_BASE_NDJSON_BYTES,
                AbiStatus::Nld1TooLarge,
            )
        }?;
        // Reject legacy v1/v2 containers first so callers consistently receive
        // `E_NPKG_LEGACY_UNREPLAYED_RETIRED`.
        noble_verify_core::npkg_v3_core::reject_legacy_v1_v2_container(npkg_bytes)
            .map_err(|e| map_npkg_v3_err_to_abi(e.kind))?;

        let exp_spec = unsafe { borrow_optional_pin32(expected_spec_id_32) }?;
        let exp_exec = unsafe { borrow_optional_pin32(expected_exec_text_blake3_32) }?;

        let custody = if require_prod_key_custody != 0 {
            noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::ProductionRelease
        } else {
            noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::DevTestOnly
        };

        let parsed_pqc = if !lms_pubkey_ptr.is_null() || !lms_sig_ptr.is_null() {
            let pk_bytes = unsafe {
                borrow_required_bytes(lms_pubkey_ptr, lms_pubkey_len, 256, AbiStatus::InvalidArg)
            }?;
            let sig_bytes = unsafe {
                borrow_required_bytes(lms_sig_ptr, lms_sig_len, 16_384, AbiStatus::InvalidArg)
            }?;
            if pk_bytes.len() == noble_verify_core::pqc_lms::HSS_PUBKEY_BYTES {
                let pk = noble_verify_core::pqc_lms::HssPublicKey::from_bytes(pk_bytes)
                    .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                let sig = noble_verify_core::pqc_lms::HssSignature::from_bytes(sig_bytes)
                    .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                Some(ParsedV3PqcAuth::Hss(pk, sig))
            } else {
                let pk = noble_verify_core::LmsPublicKey::from_bytes(pk_bytes)
                    .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                let sig = noble_verify_core::LmsSignature::from_bytes(sig_bytes)
                    .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                Some(ParsedV3PqcAuth::Lms(pk, sig))
            }
        } else {
            None
        };

        if parsed_pqc.is_none() && exp_spec.is_none() && exp_exec.is_none() {
            return Err(AbiStatus::InvalidArg);
        }

        let checkpoint = cached_base_checkpoint(base_ndjson)?;

        let auth = match parsed_pqc.as_ref() {
            Some(ParsedV3PqcAuth::Lms(pk, sig)) => {
                noble_verify_core::npkg_v3_core::NpkgV3Auth::PinnedLmsSignatureV3 {
                    pubkey: pk,
                    signature: sig,
                    custody,
                }
            }
            Some(ParsedV3PqcAuth::Hss(pk, sig)) => {
                noble_verify_core::npkg_v3_core::NpkgV3Auth::PinnedHssSignatureV3 {
                    pubkey: pk,
                    signature: sig,
                    custody,
                }
            }
            None => noble_verify_core::npkg_v3_core::NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: exp_spec,
                expected_exec_text_blake3: exp_exec,
                expected_artifact_blake3: None,
            },
        };
        let replay_policy = noble_verify_core::npkg_v3_core::NpkgV3ReplayPolicy {
            symbol_bindings: None,
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            limits: KernelCheckLimits::default_nostd(),
        };

        let view = noble_verify_core::npkg_v3_core::verify_npkg_v3_and_replay_nld1(
            npkg_bytes,
            &auth,
            &replay_policy,
        )
        .map_err(|e| map_npkg_v3_err_to_abi(e.kind))?;

        let s = view.structure();
        if let Some(es) = exp_spec {
            if !ct_root_eq(s.spec_id(), &es) {
                return Err(AbiStatus::NpkgSpecIdMismatch);
            }
        }
        if let Some(ee) = exp_exec {
            if !ct_root_eq(s.exec_text_blake3(), &ee) {
                return Err(AbiStatus::NpkgExecTextHashMismatch);
            }
        }

        let mut total_decls: u32 = 0;
        let mut total_thms: u32 = 0;
        let mut total_defs: u32 = 0;
        let mut total_steps: u64 = 0;
        for rec in view.replayed_symbols() {
            let rep = rec.kernel_report();
            total_decls = total_decls
                .saturating_add(u32::try_from(rep.delta_checked_decls()).unwrap_or(u32::MAX));
            total_thms = total_thms
                .saturating_add(u32::try_from(rep.delta_checked_theorems()).unwrap_or(u32::MAX));
            total_defs = total_defs
                .saturating_add(u32::try_from(rep.delta_checked_defs()).unwrap_or(u32::MAX));
            total_steps = total_steps.saturating_add(rep.steps_used());
        }
        let summary = NobleNpkgNld1VerifyOut {
            // Strictly tied to `view.admitted()` (0 when `expected_statements` is None).
            admitted: u32::from(view.admitted()),
            npkg_version: s.version(),
            npkg_flags: s.flags(),
            sym_count: u32::try_from(view.replayed_symbol_count())
                .map_err(|_| AbiStatus::LenOverflow)?,
            base_decl_count: u32::try_from(checkpoint.base_decl_count())
                .map_err(|_| AbiStatus::LenOverflow)?,
            delta_checked_decls: total_decls,
            delta_checked_theorems: total_thms,
            delta_checked_defs: total_defs,
            exec_text_off: s.exec_text_off(),
            exec_text_len: s.exec_text_len(),
            steps_used: total_steps,
            delta_wire_bytes: s.proof_table_len(),
            spec_id: *s.spec_id(),
            contract_id: *s.contract_id(),
            abi_id: *s.abi_id(),
            exec_text_blake3: *s.exec_text_blake3(),
            npkg_blake3: *blake3::hash(npkg_bytes).as_bytes(),
            base_closure_blake3: checkpoint.closure_blake3(),
            delta_payload_blake3: *s.proof_table_blake3(),
        };
        unsafe { write_optional_out(out, summary) }?;
        Ok::<(), AbiStatus>(())
    }));

    match res {
        Ok(Ok(())) => AbiStatus::Ok.as_i32(),
        Ok(Err(code)) => code.as_i32(),
        Err(_) => AbiStatus::InternalPanic.as_i32(),
    }
}

#[cfg(feature = "std")]
fn classify_nsto_reject_status(bytes: &[u8], kind: NstoErrorKind) -> AbiStatus {
    // Runs strictly AFTER Verus `parse_and_verify_nsto` already rejected fail-closed.
    // Preserves canonical `E_NSTO_DIRTY_HEADER_GAP` error-code parity when a 16B-aligned
    // widened `[table_end..code_offset)` gap contains non-zero bytes.
    if kind == NstoErrorKind::CodeOffsetMismatch && bytes.len() >= NSTO_HEADER_BYTES {
        if let (Some(ec), Some(dc), Some(coff), Some(clen)) = (
            read_u32_le(bytes, 20),
            read_u32_le(bytes, 24),
            read_u64_le(bytes, 32),
            read_u64_le(bytes, 40),
        ) {
            let table_end = (NSTO_HEADER_BYTES as u64)
                .saturating_add((dc as u64).saturating_mul(NSTO_DEP_RECORD_BYTES as u64))
                .saturating_add((ec as u64).saturating_mul(NSTO_ENTRY_RECORD_BYTES as u64));
            if coff > table_end
                && coff <= bytes.len() as u64
                && (coff % (NSTO_CODE_ALIGN as u64)) == 0
                && coff.checked_add(clen) == Some(bytes.len() as u64)
            {
                if let (Ok(te), Ok(co)) = (usize::try_from(table_end), usize::try_from(coff)) {
                    if validate_nsto_zero_padding_gap(bytes, te, co).is_err() {
                        return AbiStatus::NstoDirtyHeaderGap;
                    }
                }
            }
        }
    }
    AbiStatus::from_nsto_kind(kind)
}

#[cfg(feature = "std")]
#[no_mangle]
pub unsafe extern "C" fn noble_verify_nsto_v1_abi(
    nsto_ptr: *const u8,
    nsto_len: usize,
    expected_artifact_blake3_32: *const u8,
    expected_code_blake3_32: *const u8,
    expected_isa_wire_id: u32,
    out: *mut NobleNstoVerifyOut,
) -> i32 {
    let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        if !out.is_null() {
            unsafe {
                let _ = write_optional_out(out, NobleNstoVerifyOut::zeroed());
            }
        }
        let nsto_bytes = unsafe {
            borrow_required_bytes(
                nsto_ptr,
                nsto_len,
                NSTO_MAX_FILE_BYTES as usize,
                AbiStatus::NstoFileTooLarge,
            )
        }?;
        let exp_art = unsafe { borrow_optional_pin32(expected_artifact_blake3_32) }?;
        let exp_code = unsafe { borrow_optional_pin32(expected_code_blake3_32) }?;
        let exp_isa = if expected_isa_wire_id == 0 {
            None
        } else {
            Some(expected_isa_wire_id)
        };

        let artifact = parse_and_verify_nsto_with_pins(
            nsto_bytes,
            exp_art.as_ref(),
            exp_code.as_ref(),
            exp_isa,
        )
        .map_err(|e| classify_nsto_reject_status(nsto_bytes, e.kind))?;

        unsafe { write_optional_out(out, NobleNstoVerifyOut::from_artifact(&artifact)) }?;
        Ok::<(), AbiStatus>(())
    }));

    match res {
        Ok(Ok(())) => AbiStatus::Ok.as_i32(),
        Ok(Err(code)) => code.as_i32(),
        Err(_) => AbiStatus::InternalPanic.as_i32(),
    }
}

#[cfg(feature = "std")]
#[no_mangle]
pub unsafe extern "C" fn noble_verify_hotswap_subsumption_abi(
    old_nsto_ptr: *const u8,
    old_nsto_len: usize,
    new_nsto_ptr: *const u8,
    new_nsto_len: usize,
    new_out: *mut NobleNstoVerifyOut,
) -> i32 {
    let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        if !new_out.is_null() {
            unsafe {
                let _ = write_optional_out(new_out, NobleNstoVerifyOut::zeroed());
            }
        }
        let old_bytes = unsafe {
            borrow_required_bytes(
                old_nsto_ptr,
                old_nsto_len,
                NSTO_MAX_FILE_BYTES as usize,
                AbiStatus::NstoFileTooLarge,
            )
        }?;
        let new_bytes = unsafe {
            borrow_required_bytes(
                new_nsto_ptr,
                new_nsto_len,
                NSTO_MAX_FILE_BYTES as usize,
                AbiStatus::NstoFileTooLarge,
            )
        }?;

        let old_art = parse_and_verify_nsto(old_bytes)
            .map_err(|e| classify_nsto_reject_status(old_bytes, e.kind))?;
        let new_art = parse_and_verify_nsto(new_bytes)
            .map_err(|e| classify_nsto_reject_status(new_bytes, e.kind))?;

        if new_art.isa() != old_art.isa() {
            return Err(AbiStatus::NstoHotswapIsaMismatch);
        }

        let old_core: Vec<NstoEntryRecord> =
            old_art.entries().iter().map(|e| e.core_record()).collect();
        let new_core: Vec<NstoEntryRecord> =
            new_art.entries().iter().map(|e| e.core_record()).collect();

        check_nsto_hotswap_subsumption(&new_core, &old_core)
            .map_err(AbiStatus::from_nsto_core)?;

        unsafe { write_optional_out(new_out, NobleNstoVerifyOut::from_artifact(&new_art)) }?;
        Ok::<(), AbiStatus>(())
    }));

    match res {
        Ok(Ok(())) => AbiStatus::Ok.as_i32(),
        Ok(Err(code)) => code.as_i32(),
        Err(_) => AbiStatus::InternalPanic.as_i32(),
    }
}

/// Zero-heap Verus W^X disjointness validation + canonical `ArtifactBaseTableCore` BLAKE3 digest.
/// Compiles cleanly in both hosted (`std`) and bare-metal `#![no_std]` modes.
#[no_mangle]
pub unsafe extern "C" fn noble_compute_base_table_blake3_abi(
    slots_ptr: *const NobleBaseTableSlotDesc,
    slot_count: usize,
    out_digest_32: *mut u8,
) -> i32 {
    run_abi_boundary(|| {
        if out_digest_32.is_null() {
            return Err(AbiStatus::NullArg);
        }
        check_ptr_range(out_digest_32 as usize, 32)?;
        let out_slice = unsafe { slice::from_raw_parts_mut(out_digest_32, 32) };
        out_slice.fill(0u8);

        if slot_count > NSTO_MAX_BASE_SLOTS {
            return Err(AbiStatus::NstoBaseTableFull);
        }
        // Copy slots into a properly aligned stack buffer via `read_unaligned` so callers
        // passing byte-aligned buffers never trigger alignment UB.
        let mut slot_buf = [NobleBaseTableSlotDesc {
            dep_idx: 0,
            entry_count: 0,
            isa_wire_id: 0,
            reserved: 0,
            base_addr: 0,
            code_len: 0,
            generation: 0,
            artifact_blake3: [0u8; 32],
            code_blake3: [0u8; 32],
        }; NSTO_MAX_BASE_SLOTS];
        if slot_count > 0 {
            if slots_ptr.is_null() {
                return Err(AbiStatus::NullArg);
            }
            let total_bytes = slot_count
                .checked_mul(size_of::<NobleBaseTableSlotDesc>())
                .ok_or(AbiStatus::LenOverflow)?;
            check_ptr_range(slots_ptr as usize, total_bytes)?;
            for (idx, dst) in slot_buf.iter_mut().take(slot_count).enumerate() {
                *dst = unsafe { slots_ptr.add(idx).read_unaligned() };
            }
        }
        let slots = &slot_buf[..slot_count];

        // Fixed stack-only array (zero heap allocation!) for Verus `validate_base_table_disjoint_wx`.
        let mut regions = [NstoBaseRegion {
            base_addr: 0,
            code_len: 0,
            entry_count: 0,
        }; NSTO_MAX_BASE_SLOTS];

        for (idx, slot) in slots.iter().enumerate() {
            let NobleBaseTableSlotDesc {
                dep_idx,
                entry_count,
                isa_wire_id,
                reserved,
                base_addr,
                code_len,
                generation: _,
                artifact_blake3: _,
                code_blake3: _,
            } = *slot;

            if reserved != 0 {
                return Err(AbiStatus::NstoBadReserved);
            }
            if dep_idx as usize != idx {
                return Err(AbiStatus::InvalidArg);
            }
            if isa_wire_id != noble_pcc_elf_core::store_link_core::NSTO_ISA_X86_64_BASELINE
                && isa_wire_id != noble_pcc_elf_core::store_link_core::NSTO_ISA_AARCH64_NEON
            {
                return Err(AbiStatus::NstoUnsupportedIsa);
            }
            regions[idx] = NstoBaseRegion {
                base_addr,
                code_len,
                entry_count,
            };
        }

        if slot_count > 0 {
            validate_base_table_disjoint_wx(&regions[..slot_count])
                .map_err(AbiStatus::from_nsto_core)?;
        }

        let mut hasher = blake3::Hasher::new();
        hasher.update(NSTO_TABLE_DIGEST_DOMAIN);
        hasher.update(&(slot_count as u32).to_le_bytes());
        for slot in slots {
            let NobleBaseTableSlotDesc {
                dep_idx,
                entry_count,
                isa_wire_id,
                reserved: _,
                base_addr,
                code_len,
                generation,
                artifact_blake3,
                code_blake3,
            } = *slot;
            hasher.update(&dep_idx.to_le_bytes());
            hasher.update(&base_addr.to_le_bytes());
            hasher.update(&code_len.to_le_bytes());
            hasher.update(&entry_count.to_le_bytes());
            hasher.update(&isa_wire_id.to_le_bytes());
            hasher.update(&generation.to_le_bytes());
            hasher.update(&artifact_blake3);
            hasher.update(&code_blake3);
        }
        out_slice.copy_from_slice(hasher.finalize().as_bytes());
        Ok(())
    })
}
