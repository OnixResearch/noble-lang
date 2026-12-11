#![no_std]
#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` zero-POSIX verification core (`noble-verify-core`).
//!
//! Designed to compile cleanly for bare-metal targets (`x86_64-unknown-none`,
//! `aarch64-unknown-none`) with ZERO OS, ZERO POSIX, ZERO `libc`, and ZERO `serde`:
//! - `pqc_lms`: NIST FIPS 202 (`keccak_f1600`, `sha3_384`, `sha3_512`, `shake256`) and
//!   NIST SP 800-208 / RFC 8554 1-level LMS (`H5` / `H10`) & 2-level HSS (`L = 2`) verification.
//! - `npkg_core`: Pure `&[u8]` `.npkg` v1 & v2 fat multi-ISA container integrity, flat symtab,
//!   `NFAT` directory, keyless BLAKE3 pin, and SP 800-208 LMS/HSS verification.

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod npkg_core;
pub mod ports;
pub mod pqc_lms;

pub use ports::{
    ArtifactByteSourcePort, HashKernelPort, LmsVerifierPort, MonotonicClockPort, NpkgVerifierPort,
    RustHashKernel, RustLmsVerifier, RustNpkgVerifier,
};

pub use npkg_core::{
    canonical_npkg_lms_signing_message, verify_npkg_container_bytes, verify_npkg_structural_bytes,
    NpkgAuthVerdict, NpkgContainerFormat, NpkgContainerView, NpkgCoreAuth, NpkgCoreError,
    NpkgCoreErrorKind, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NpkgFatSliceRecord,
    NpkgFlatSymbolEntry, NpkgLmsSigningInputs, NpkgStructuralView, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_APPROVAL, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_KNOWN_FLAGS_MASK,
    NPKG_LMS_SIGNING_DOMAIN, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_MAX_FILE_BYTES,
    NPKG_MAX_ISA_SLICES, NPKG_MAX_METADATA_BYTES, NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX, NPKG_VERSION, NPKG_VERSION_V2,
};
pub use pqc_lms::{
    canonical_approval_signing_message, canonical_receipt_signing_message,
    canonical_spec_manifest_signing_message, ct_root_eq, decode_hex, encode_hex, keccak_f1600,
    sha3_384, sha3_512, shake256, shake256_32, verify_hss_signature, verify_lms_signature,
    HssPublicKey, HssSignature, LmsError, LmsPublicKey, LmsSignature, LmsTreeHeight, PqcLmsError,
    VerifiedHssAudit, VerifiedLmsSignature, E_HSS_BAD_LEVELS, E_HSS_BAD_NSP,
    E_HSS_BAD_PUBKEY_LEN, E_HSS_BAD_SIG_LEN, E_HSS_HEIGHT_MISMATCH, E_LMS_BAD_HEX,
    E_LMS_BAD_PUBKEY_LEN, E_LMS_BAD_PUBKEY_TYPE, E_LMS_BAD_SIG_LEN, E_LMS_BAD_SIG_TYPE,
    E_LMS_MSG_TOO_LONG, E_LMS_OOB_LEAF, E_LMS_ROOT_MISMATCH, HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10,
    HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5, HSS_L2_H10_ALGORITHM_LABEL,
    HSS_L2_H10_SIGNATURE_BYTES, HSS_L2_H5_ALGORITHM_LABEL, HSS_L2_H5_SIGNATURE_BYTES,
    HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_ALGORITHM_LABEL, LMS_APPROVAL_SIGNING_DOMAIN, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
    LMS_H10_ALGORITHM_LABEL, LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT,
    LMS_MAX_LEAVES, LMS_MAX_MSG_BYTES, LMS_PUBKEY_BYTES, LMS_RECEIPT_SIGNING_DOMAIN,
    LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H5, LMS_SIGNATURE_BYTES, LMS_SIG_PREFIX_BYTES,
    LMS_SPEC_MANIFEST_DOMAIN, LMS_TREE_HEIGHT,
};
