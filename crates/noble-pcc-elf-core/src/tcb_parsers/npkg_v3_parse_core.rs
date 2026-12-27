//! Verus-verified `#![no_std]` `.npkg` v3 576-Byte Header, 7-Section Zero-Gap
//! Layout, Symbol-Table (`NpkgV3SymEntry`), `NDEP` Dependency-Table, `NARC`/`NFAT`
//! Multi-Arch Executable Directory, ELF64 Carrier, and Admission Policy/Binding Core.
//!
//! Shifts Noble's `noble-verify-core::npkg_v3_core` TCB invariants left into
//! Verus SMT proofs (`--no-cheating`):
//! - `.npkg` v3 512+64-byte header parsing, fail-closed rejection of retired `.npkg`
//!   v1/v2, `.unpkg`, `.nsto`, and unknown container formats, exact 7-section bounds
//!   & 4 KiB alignment, zero inter-section/trailing padding gaps, and 9-digest BLAKE3
//!   header+section parity
//!   ([`parse_npkg_v3_header_and_zero_gaps`] + [`verify_npkg_v3_header_layout_witness`]
//!   -> [`VerifiedNpkgV3HeaderLayoutWitness`]).
//! - `.npkg` v3 symbol-table entry (`NpkgV3SymEntry`), `NPTB` proof-entry geometry &
//!   digest binding, `NDEP\x01\x00\x00\x00` dependency-table parsing with pairwise
//!   duplicate & zero-digest rejection, `NARC\x01\x00\x00\x00` / `NFAT` multi-arch
//!   executable directory parsing with duplicate-arch rejection & non-overlapping
//!   exec slices, ISA-specific `exec_text` gap verification, ELF64 `ET_EXEC`/`ET_DYN`
//!   carrier validation, and symbol-in-exec-bounds verification
//!   ([`verify_npkg_v3_symtab_dep_and_arch_dir`] -> [`VerifiedNpkgV3SymtabDepWitness`]).
//! - `.npkg` v3 admission policy completeness & LMS/spec-binding verification rules
//!   (`expected_statements` non-empty & cardinality parity, `code_bindings` parity,
//!   dev-CI key custody firewall, authentication requirement, integrity-only refusal,
//!   host-ISA execution image presence, and `ProofProfile` quorum)
//!   ([`verify_npkg_v3_policy_and_binding`] -> [`VerifiedNpkgV3PolicyBindingWitness`]).
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` — zero `assume`/`admit`/
//! `external_body`, zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards,
//! and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::{blake3_hash_256, blake3_hash_domain_nul_payload};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::{spec_u32_le, spec_u64_le};
use crate::elf64_loader::{
    find_containing_pt_load, parse_elf64_header_for_isa, read_u32_le, read_u64_le,
    validate_dynamic_carrier_header_and_pt_loads, validate_isa_code_slice,
    validate_isa_entry_point, validate_pt_load_geometry, validate_pvh_physical_placement,
    validate_static_pvh_phdr_and_shdr, PtLoadEntry, TargetIsa, ELF64_PHENTSIZE, EM_AARCH64,
    EM_RISCV, EM_X86_64, ET_DYN, ET_EXEC, PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK, PT_INTERP, PT_LOAD,
    PT_TLS,
};
#[cfg(verus_keep_ghost)]
use crate::npkg_header_core::v3::{
    spec_bytes_all_zero, spec_ndep_magic_ok, spec_npkg_v3_magic_ok,
    spec_npkg_v3_proof_spans_ordered,
};
use crate::npkg_header_core::{
    parse_npkg_v3_dep_table_header, parse_npkg_v3_proof_table_header,
    validate_npkg_header_geometry, validate_npkg_v3_proof_bijection,
    validate_npkg_v3_proof_table_zero_gaps, validate_npkg_v3_section_layout,
    validate_single_executable_container_magic, verify_npkg_v3_custody_and_binding_counts,
    CoreNpkgCustodyProfile, NpkgV3CoreError, NpkgV3CustodyBindingError, NpkgV3ProofEntryGeom,
    NPKG_DEP_RECORD_BYTES, NPKG_DEP_TABLE_HEADER_BYTES, NPKG_MAX_DEPS, NPKG_PROOF_ALIGN_8,
    NPKG_PROOF_ENTRY_BYTES, NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_V3_DEPTH_SPEC_VERIFIED,
    NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
};
#[cfg(verus_keep_ghost)]
use crate::npkg_v3_seal_core::{
    spec_npkg_v3_symbol_in_exec_bounds, spec_seal_witness_digest, spec_seal_witness_exec_len,
};
use crate::npkg_v3_seal_core::{
    verify_npkg_v3_seal_preconditions, verify_npkg_v3_symbol_in_exec_bounds,
    verify_sealed_rx_digest_parity, VerifiedSealPreconditionWitness, MIN_SEAL_PAGE_SIZE,
};
use crate::ouroboros_binding_core::OuroborosBindingError;
use crate::pqc_lms_core::ct_eq_32;
use crate::tcb_parsers::nssa_parser_core::validate_utf8_bytes;

/// Base `.npkg` header size in bytes (`512`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_BASE_HEADER_BYTES: usize = 512usize;
/// Total `.npkg` v3 header size in bytes (`512` base + `64` extension = `576`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_HEADER_SIZE_USIZE: usize = 576usize;
/// Byte prefix covered by `header_blake3` (`480` bytes: `[0..480)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_HEADER_HASH_COVERED: usize = 480usize;
/// Maximum byte length of a NUL-padded `target_root` in an `NPTB` entry (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_TARGET_ROOT_MAX: usize = 64usize;
/// Mandatory page alignment for `payload` and `exec_text` sections (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_PAGE_SIZE: u64 = 4096u64;
/// Fixed byte size of one `.npkg` symbol-table entry (`128`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_SYMTAB_ENTRY_BYTES: usize = 128usize;
/// Fixed byte width of symbol name field in `NpkgV3SymEntry` (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_SYM_NAME_MAX: usize = 64usize;
/// Fixed byte width of symbol ISA field in `NpkgV3SymEntry` (`48`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_SYM_ISA_MAX: usize = 48usize;
/// Maximum symbol-table entries permitted in an `.npkg` v3 container (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_MAX_SYMBOLS: u32 = 4096u32;
/// Maximum metadata section byte length (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_MAX_METADATA_BYTES: u64 = 16u64 * 1024u64 * 1024u64;
/// Maximum `.npkg` v3 container file length (`256 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_MAX_FILE_BYTES: u64 = 256u64 * 1024u64 * 1024u64;
/// Maximum ELF64 `PT_LOAD` segments accepted inside an `.npkg` v3 carrier (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_MAX_ELF_PT_LOADS: usize = 64usize;

/// Section presence / layout header flags.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_FLAG_HAS_EXEC_TEXT: u32 = 1u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_FLAG_HAS_WITNESS: u32 = 2u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_FLAG_HAS_APPROVAL: u32 = 4u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_FLAG_ELF_EXEC: u32 = 8u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_FLAG_ELF_DYN: u32 = 16u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_FLAG_FAT_MULTI_ISA: u32 = 32u32;
/// Bitmask of all known `.npkg` v3 header flags (`0x3f | (1 << 6) = 0x7f`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_KNOWN_FLAGS_MASK: u32 = 0x7fu32;

/// Canonical `.npkg` ISA profile wire IDs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ISA_X86_AVX512VL: u32 = 1u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ISA_X86_AVX2: u32 = 2u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ISA_X86_BASELINE: u32 = 3u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ISA_AARCH64_NEON: u32 = 4u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ISA_WASM32: u32 = 5u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ISA_RISCV64: u32 = 6u32;

/// Canonical 8-byte `NARC\x01\x00\x00\x00` multi-arch executable directory magic.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NARC_MAGIC: [u8; 8] = [0x4eu8, 0x41u8, 0x52u8, 0x43u8, 1u8, 0u8, 0u8, 0u8];
/// Fixed `NARC` multi-arch directory header length (`16` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NARC_HEADER_BYTES: usize = 16usize;
/// Fixed `NARC` multi-arch directory entry length (`64` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NARC_ENTRY_BYTES: usize = 64usize;
/// Maximum architecture slices permitted in a `NARC` directory (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NARC_MAX_ARCHES: u32 = 16u32;

/// Canonical executable architecture IDs (`1 = x86_64`, `2 = aarch64`, `3 = riscv64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ARCH_X86_64: u8 = 1u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ARCH_AARCH64: u8 = 2u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_ARCH_RISCV64: u8 = 3u8;
/// Exact fixed byte length of the canonical `.npkg` v3 LMS signing message (`358` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_LMS_MSG_BYTES: usize = 358usize;

/// Closed `ProofProfile` quorum rank bounds (`1..=3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_PROFILE_MIN_RANK: u8 = 1u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_PROFILE_MAX_RANK: u8 = 3u8;

/// Zero-initialized `NpkgV3ProofEntryGeom` sentinel for fixed-capacity table buffers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_PROOF_ENTRY_GEOM_ZERO: NpkgV3ProofEntryGeom = NpkgV3ProofEntryGeom {
    nld1_off: 0u64,
    nld1_len: 0u64,
    stack_bound_bytes: 0u32,
    isa_wire_id: 0u32,
    verification_depth: 0u32,
};

/// Domain separators and pinned dev-CI LMS public key digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_EXT_HEADER_DIGEST_DOMAIN: &'static str = "noble-npkg-v3-ext-hdr/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_LMS_SIGNING_DOMAIN_V3: &'static str = "noble-lms-npkg/v3";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEV_CI_LMS_PUBKEY_BLAKE3_HEX: &'static str =
    "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    104, 176, 55, 189, 112, 173, 178, 247, 91, 101, 103, 104, 0, 245, 182, 179, 98, 56, 82, 252,
    131, 152, 65, 82, 118, 54, 140, 206, 112, 245, 74, 216,
];

/// Canonical fail-closed error code strings for `.npkg` v3 verification & admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_LEGACY_UNREPLAYED_RETIRED: &'static str = "E_NPKG_LEGACY_UNREPLAYED_RETIRED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_MISSING_EMBEDDED_NLD1: &'static str = "E_NPKG_V3_MISSING_EMBEDDED_NLD1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_UNVERIFIED_FORBIDDEN: &'static str = "E_NPKG_V3_UNVERIFIED_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_PROOF_TAMPERED: &'static str = "E_NPKG_V3_PROOF_TAMPERED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_ARTIFACT_BINDING_MISMATCH: &'static str = "E_NPKG_V3_ARTIFACT_BINDING_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_SPEC_ID_MISMATCH: &'static str = "E_NPKG_V3_SPEC_ID_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_REPLAY_FAILED: &'static str = "E_NPKG_V3_REPLAY_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_UNBOUND_STATEMENT: &'static str = "E_NPKG_V3_UNBOUND_STATEMENT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_BINDING_REQUIRED: &'static str = "E_NPKG_V3_BINDING_REQUIRED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_CODE_BINDING_MISMATCH: &'static str = "E_NPKG_V3_CODE_BINDING_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_CODE_NOT_REFERENCED: &'static str = "E_NPKG_V3_CODE_NOT_REFERENCED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_MEANING_CLOSURE_MISMATCH: &'static str = "E_NPKG_V3_MEANING_CLOSURE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_UNAUTHENTICATED: &'static str = "E_NPKG_V3_UNAUTHENTICATED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_LMS_SIGNATURE_INVALID: &'static str = "E_NPKG_V3_LMS_SIGNATURE_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_DEV_KEY_FORBIDDEN: &'static str = "E_RELEASE_DEV_KEY_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: &'static str =
    "E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_STRUCTURAL_INVALID: &'static str = "E_NPKG_V3_STRUCTURAL_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_EXEC_ARCH_ABSENT: &'static str = "E_NPKG_V3_EXEC_ARCH_ABSENT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT: &'static str =
    "E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT";

/// Closed fail-closed error kind enum for `.npkg` v3 parsing, structural validation,
/// symbol/dependency/directory verification, custody, and policy admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgV3ErrorKind {
    LegacyUnreplayedRetired,
    MissingEmbeddedNld1,
    UnverifiedForbidden,
    ProofTampered,
    ArtifactBindingMismatch,
    SpecIdMismatch,
    ReplayFailed,
    UnboundStatement,
    BindingRequired,
    CodeBindingMismatch,
    CodeNotReferenced,
    MeaningClosureMismatch,
    Unauthenticated,
    LmsSignatureInvalid,
    DevKeyForbidden,
    UnreplayedForbiddenByDefault,
    StructuralInvalid,
    ExecArchAbsent,
    IntegrityOnlyNotIsaRefinement,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgV3ErrorKind {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == NpkgV3ErrorKind::LegacyUnreplayedRetired
                    ==> res == E_NPKG_LEGACY_UNREPLAYED_RETIRED,
                self == NpkgV3ErrorKind::MissingEmbeddedNld1
                    ==> res == E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                self == NpkgV3ErrorKind::UnverifiedForbidden
                    ==> res == E_NPKG_V3_UNVERIFIED_FORBIDDEN,
                self == NpkgV3ErrorKind::ProofTampered ==> res == E_NPKG_V3_PROOF_TAMPERED,
                self == NpkgV3ErrorKind::ArtifactBindingMismatch
                    ==> res == E_NPKG_V3_ARTIFACT_BINDING_MISMATCH,
                self == NpkgV3ErrorKind::SpecIdMismatch ==> res == E_NPKG_V3_SPEC_ID_MISMATCH,
                self == NpkgV3ErrorKind::ReplayFailed ==> res == E_NPKG_V3_REPLAY_FAILED,
                self == NpkgV3ErrorKind::UnboundStatement ==> res == E_NPKG_V3_UNBOUND_STATEMENT,
                self == NpkgV3ErrorKind::BindingRequired ==> res == E_NPKG_V3_BINDING_REQUIRED,
                self == NpkgV3ErrorKind::CodeBindingMismatch
                    ==> res == E_NPKG_V3_CODE_BINDING_MISMATCH,
                self == NpkgV3ErrorKind::CodeNotReferenced
                    ==> res == E_NPKG_V3_CODE_NOT_REFERENCED,
                self == NpkgV3ErrorKind::MeaningClosureMismatch
                    ==> res == E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
                self == NpkgV3ErrorKind::Unauthenticated ==> res == E_NPKG_V3_UNAUTHENTICATED,
                self == NpkgV3ErrorKind::LmsSignatureInvalid
                    ==> res == E_NPKG_V3_LMS_SIGNATURE_INVALID,
                self == NpkgV3ErrorKind::DevKeyForbidden ==> res == E_RELEASE_DEV_KEY_FORBIDDEN,
                self == NpkgV3ErrorKind::UnreplayedForbiddenByDefault
                    ==> res == E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
                self == NpkgV3ErrorKind::StructuralInvalid ==> res == E_NPKG_V3_STRUCTURAL_INVALID,
                self == NpkgV3ErrorKind::ExecArchAbsent ==> res == E_NPKG_V3_EXEC_ARCH_ABSENT,
                self == NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement
                    ==> res == E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT,
        )
    )]
    pub const fn code(self) -> &'static str {
        match self {
            NpkgV3ErrorKind::LegacyUnreplayedRetired => E_NPKG_LEGACY_UNREPLAYED_RETIRED,
            NpkgV3ErrorKind::MissingEmbeddedNld1 => E_NPKG_V3_MISSING_EMBEDDED_NLD1,
            NpkgV3ErrorKind::UnverifiedForbidden => E_NPKG_V3_UNVERIFIED_FORBIDDEN,
            NpkgV3ErrorKind::ProofTampered => E_NPKG_V3_PROOF_TAMPERED,
            NpkgV3ErrorKind::ArtifactBindingMismatch => E_NPKG_V3_ARTIFACT_BINDING_MISMATCH,
            NpkgV3ErrorKind::SpecIdMismatch => E_NPKG_V3_SPEC_ID_MISMATCH,
            NpkgV3ErrorKind::ReplayFailed => E_NPKG_V3_REPLAY_FAILED,
            NpkgV3ErrorKind::UnboundStatement => E_NPKG_V3_UNBOUND_STATEMENT,
            NpkgV3ErrorKind::BindingRequired => E_NPKG_V3_BINDING_REQUIRED,
            NpkgV3ErrorKind::CodeBindingMismatch => E_NPKG_V3_CODE_BINDING_MISMATCH,
            NpkgV3ErrorKind::CodeNotReferenced => E_NPKG_V3_CODE_NOT_REFERENCED,
            NpkgV3ErrorKind::MeaningClosureMismatch => E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
            NpkgV3ErrorKind::Unauthenticated => E_NPKG_V3_UNAUTHENTICATED,
            NpkgV3ErrorKind::LmsSignatureInvalid => E_NPKG_V3_LMS_SIGNATURE_INVALID,
            NpkgV3ErrorKind::DevKeyForbidden => E_RELEASE_DEV_KEY_FORBIDDEN,
            NpkgV3ErrorKind::UnreplayedForbiddenByDefault => {
                E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT
            }
            NpkgV3ErrorKind::StructuralInvalid => E_NPKG_V3_STRUCTURAL_INVALID,
            NpkgV3ErrorKind::ExecArchAbsent => E_NPKG_V3_EXEC_ARCH_ABSENT,
            NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement => {
                E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT
            }
        }
    }
}

/// Closed semantic proof class distinguishing ISA refinement from integrity-only byte binding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofSemanticsClass {
    IsaRefinement,
    IntegrityByteBindingOnly,
}

/// Closed release key custody profile enforcing the dev-CI key firewall.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseKeyCustodyProfile {
    ProductionRelease,
    DevTestOnly,
}

/// Closed release admission mode forbidding unreplayed auth-only admission by default.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseAdmissionMode {
    RequireSpecVerifiedReplay,
    AllowUnreplayedAuthOnly,
}

/// Closed admission policy verification mode (eliminates boolean-flag soup).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgV3PolicyMode {
    CodeBound,
    FullIsaAdmit,
    IntegrityOnlyAdmit,
}

/// Closed provenance tag recording which admission gate minted a `SealPermit`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealPermitProvenance {
    Admitted,
    CodeBoundOnly,
    IntegrityBindingOnly,
}

/// Validated byte span `[off, off + len)` inside a container or carrier buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3SectionSpan {
    pub off: usize,
    pub len: usize,
}

/// Decoded `.npkg` v3 128-byte symbol-table entry (`NpkgV3SymEntry`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3SymEntry {
    pub name_len: usize,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub isa_len: usize,
    pub isa_wire_id: u32,
}

/// Validated half-open symbol span `[exec_off, exec_end)` inside `exec_text` with its ISA wire ID.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3SymExecSpan {
    pub exec_off: usize,
    pub exec_end: usize,
    pub isa_wire_id: u32,
}

/// Decoded `NDEP\x01\x00\x00\x00` 64-byte dependency entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3DepEntry {
    pub dep_artifact_blake3: [u8; 32],
    pub dep_abi_id: [u8; 32],
}

/// Decoded `NARC\x01\x00\x00\x00` 64-byte multi-arch executable directory entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NarcExecArchEntry {
    pub isa_wire_id: u32,
    pub offset: u64,
    pub len: u64,
    pub artifact_blake3: [u8; 32],
}

/// Parsed `.npkg` v3 576-byte header + validated 7-section spans and expected digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3HeaderParsed {
    pub version: u32,
    pub flags: u32,
    pub elf_kind_wire: u8,
    pub is_fat_multi_isa: bool,
    pub symtab_count: u32,
    pub verification_depth: u32,
    pub total_file_len: u64,
    pub proof_table_off: u64,
    pub proof_table_len: u64,
    pub proof_table_count: u32,
    pub proof_table_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub section_spans: [NpkgV3SectionSpan; 7],
    pub section_digests: [[u8; 32]; 7],
    pub zero_gaps_verified: bool,
    pub header_hashes_verified: bool,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_npkg_v3_header_layout_witness`].
///
/// Proves `.npkg` v3 magic/version/flags (rejecting `.unpkg`, `.nsto`, and v1/v2),
/// exact 576-byte header hash coverage, valid 7-section layout bounds, zero
/// inter-section/trailing padding gaps, and exact 7-section + artifact BLAKE3 parity.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::{
///     NpkgV3SectionSpan, VerifiedNpkgV3HeaderLayoutWitness,
/// };
/// let z = NpkgV3SectionSpan { off: 0, len: 0 };
/// let _forged = VerifiedNpkgV3HeaderLayoutWitness {
///     version: 3,
///     flags: 0x49,
///     elf_kind_wire: 0,
///     is_fat_multi_isa: false,
///     symtab_count: 1,
///     verification_depth: 3,
///     total_file_len: 4096,
///     proof_table_off: 576,
///     proof_table_len: 512,
///     proof_table_blake3: [0u8; 32],
///     section_spans: [z; 7],
///     zero_gaps_verified: true,
///     header_hashes_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness;
/// fn steal_zero_gaps(w: &VerifiedNpkgV3HeaderLayoutWitness) -> bool {
///     let VerifiedNpkgV3HeaderLayoutWitness { zero_gaps_verified, .. } = *w;
///     zero_gaps_verified
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgV3HeaderLayoutWitness {
    version: u32,
    flags: u32,
    elf_kind_wire: u8,
    is_fat_multi_isa: bool,
    symtab_count: u32,
    verification_depth: u32,
    total_file_len: u64,
    proof_table_off: u64,
    proof_table_len: u64,
    proof_table_blake3: [u8; 32],
    section_spans: [NpkgV3SectionSpan; 7],
    zero_gaps_verified: bool,
    header_hashes_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNpkgV3HeaderLayoutWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_version(*self)))]
    pub const fn version(&self) -> u32 {
        self.version
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_flags(*self)))]
    pub const fn flags(&self) -> u32 {
        self.flags
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_elf_kind(*self)))]
    pub const fn elf_kind_wire(&self) -> u8 {
        self.elf_kind_wire
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_is_fat(*self)))]
    pub const fn is_fat_multi_isa(&self) -> bool {
        self.is_fat_multi_isa
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_symtab_count(*self)))]
    pub const fn symtab_count(&self) -> u32 {
        self.symtab_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_depth(*self)))]
    pub const fn verification_depth(&self) -> u32 {
        self.verification_depth
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_total_len(*self)))]
    pub const fn total_file_len(&self) -> u64 {
        self.total_file_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_pt_off(*self)))]
    pub const fn proof_table_off(&self) -> u64 {
        self.proof_table_off
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_pt_len(*self)))]
    pub const fn proof_table_len(&self) -> u64 {
        self.proof_table_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_pt_blake3(*self)))]
    pub const fn proof_table_blake3(&self) -> [u8; 32] {
        self.proof_table_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_spans(*self)))]
    pub const fn section_spans(&self) -> [NpkgV3SectionSpan; 7] {
        self.section_spans
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_zero_gaps(*self)))]
    pub const fn zero_gaps_verified(&self) -> bool {
        self.zero_gaps_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_hdr_witness_hdr_hashes(*self)))]
    pub const fn header_hashes_verified(&self) -> bool {
        self.header_hashes_verified
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_npkg_v3_symtab_dep_and_arch_dir`].
///
/// Proves bounded non-empty symbol table, bounded `NDEP` dependency table count,
/// pairwise unique architecture slices, symbol-in-exec-bounds, non-overlapping exec
/// spans, and ISA-clean inter-symbol/trailing gaps across `exec_text`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness;
/// let _forged = VerifiedNpkgV3SymtabDepWitness {
///     symbol_count: 1,
///     dep_count: 0,
///     arch_slice_count: 1,
///     exec_text_len: 64,
///     all_symbols_in_bounds: true,
///     no_duplicate_symbols: true,
///     no_duplicate_arches: true,
///     exec_gaps_clean: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness;
/// fn steal_arch_count(w: &VerifiedNpkgV3SymtabDepWitness) -> usize {
///     let VerifiedNpkgV3SymtabDepWitness { arch_slice_count, .. } = *w;
///     arch_slice_count
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgV3SymtabDepWitness {
    symbol_count: usize,
    dep_count: usize,
    arch_slice_count: usize,
    exec_text_len: usize,
    all_symbols_in_bounds: bool,
    no_duplicate_symbols: bool,
    no_duplicate_arches: bool,
    exec_gaps_clean: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNpkgV3SymtabDepWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sym_witness_count(*self)))]
    pub const fn symbol_count(&self) -> usize {
        self.symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sym_witness_dep_count(*self)))]
    pub const fn dep_count(&self) -> usize {
        self.dep_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sym_witness_arch_count(*self)))]
    pub const fn arch_slice_count(&self) -> usize {
        self.arch_slice_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sym_witness_exec_len(*self)))]
    pub const fn exec_text_len(&self) -> usize {
        self.exec_text_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sym_witness_in_bounds(*self)))]
    pub const fn all_symbols_in_bounds(&self) -> bool {
        self.all_symbols_in_bounds
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sym_witness_no_dup_syms(*self)))]
    pub const fn no_duplicate_symbols(&self) -> bool {
        self.no_duplicate_symbols
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sym_witness_no_dup_arches(*self)))]
    pub const fn no_duplicate_arches(&self) -> bool {
        self.no_duplicate_arches
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sym_witness_gaps_clean(*self)))]
    pub const fn exec_gaps_clean(&self) -> bool {
        self.exec_gaps_clean
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_npkg_v3_policy_and_binding`].
///
/// Proves `.npkg` v3 container version, production dev-CI key custody firewall,
/// non-empty consumer `expected_statements` & `code_bindings` parity across all
/// exported symbols, authentication requirement, ISA-refinement purity, host-ISA
/// execution image presence (when required), and `ProofProfile` quorum rank.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness;
/// let _forged = VerifiedNpkgV3PolicyBindingWitness {
///     container_version: 3,
///     exec_symbol_count: 1,
///     stmt_count: 1,
///     code_binding_count: 1,
///     proof_profile_rank: 3,
///     host_arch_present: true,
///     authenticated: true,
///     dev_key_allowed: true,
///     isa_refinement_only: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness;
/// fn steal_authenticated(w: &VerifiedNpkgV3PolicyBindingWitness) -> bool {
///     let VerifiedNpkgV3PolicyBindingWitness { authenticated, .. } = *w;
///     authenticated
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgV3PolicyBindingWitness {
    container_version: u32,
    exec_symbol_count: usize,
    stmt_count: usize,
    code_binding_count: usize,
    proof_profile_rank: u8,
    host_arch_present: bool,
    authenticated: bool,
    dev_key_allowed: bool,
    isa_refinement_only: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNpkgV3PolicyBindingWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_version(*self)))]
    pub const fn container_version(&self) -> u32 {
        self.container_version
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_sym_count(*self)))]
    pub const fn exec_symbol_count(&self) -> usize {
        self.exec_symbol_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_stmt_count(*self)))]
    pub const fn stmt_count(&self) -> usize {
        self.stmt_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_bind_count(*self)))]
    pub const fn code_binding_count(&self) -> usize {
        self.code_binding_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_profile_rank(*self)))]
    pub const fn proof_profile_rank(&self) -> u8 {
        self.proof_profile_rank
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_host_arch(*self)))]
    pub const fn host_arch_present(&self) -> bool {
        self.host_arch_present
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_authenticated(*self)))]
    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_dev_key_allowed(*self)))]
    pub const fn dev_key_allowed(&self) -> bool {
        self.dev_key_allowed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_pol_witness_isa_refinement(*self)))]
    pub const fn isa_refinement_only(&self) -> bool {
        self.isa_refinement_only
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_hdr_witness_version(w: VerifiedNpkgV3HeaderLayoutWitness) -> u32 {
    w.version
}

pub closed spec fn spec_hdr_witness_flags(w: VerifiedNpkgV3HeaderLayoutWitness) -> u32 {
    w.flags
}

pub closed spec fn spec_hdr_witness_elf_kind(w: VerifiedNpkgV3HeaderLayoutWitness) -> u8 {
    w.elf_kind_wire
}

pub closed spec fn spec_hdr_witness_is_fat(w: VerifiedNpkgV3HeaderLayoutWitness) -> bool {
    w.is_fat_multi_isa
}

pub closed spec fn spec_hdr_witness_symtab_count(w: VerifiedNpkgV3HeaderLayoutWitness) -> u32 {
    w.symtab_count
}

pub closed spec fn spec_hdr_witness_depth(w: VerifiedNpkgV3HeaderLayoutWitness) -> u32 {
    w.verification_depth
}

pub closed spec fn spec_hdr_witness_total_len(w: VerifiedNpkgV3HeaderLayoutWitness) -> u64 {
    w.total_file_len
}

pub closed spec fn spec_hdr_witness_pt_off(w: VerifiedNpkgV3HeaderLayoutWitness) -> u64 {
    w.proof_table_off
}

pub closed spec fn spec_hdr_witness_pt_len(w: VerifiedNpkgV3HeaderLayoutWitness) -> u64 {
    w.proof_table_len
}

pub closed spec fn spec_hdr_witness_pt_blake3(w: VerifiedNpkgV3HeaderLayoutWitness) -> [u8; 32] {
    w.proof_table_blake3
}

pub closed spec fn spec_hdr_witness_spans(w: VerifiedNpkgV3HeaderLayoutWitness) -> [NpkgV3SectionSpan; 7] {
    w.section_spans
}

pub closed spec fn spec_hdr_witness_zero_gaps(w: VerifiedNpkgV3HeaderLayoutWitness) -> bool {
    w.zero_gaps_verified
}

pub closed spec fn spec_hdr_witness_hdr_hashes(w: VerifiedNpkgV3HeaderLayoutWitness) -> bool {
    w.header_hashes_verified
}

pub closed spec fn spec_sym_witness_count(w: VerifiedNpkgV3SymtabDepWitness) -> usize {
    w.symbol_count
}

pub closed spec fn spec_sym_witness_dep_count(w: VerifiedNpkgV3SymtabDepWitness) -> usize {
    w.dep_count
}

pub closed spec fn spec_sym_witness_arch_count(w: VerifiedNpkgV3SymtabDepWitness) -> usize {
    w.arch_slice_count
}

pub closed spec fn spec_sym_witness_exec_len(w: VerifiedNpkgV3SymtabDepWitness) -> usize {
    w.exec_text_len
}

pub closed spec fn spec_sym_witness_in_bounds(w: VerifiedNpkgV3SymtabDepWitness) -> bool {
    w.all_symbols_in_bounds
}

pub closed spec fn spec_sym_witness_no_dup_syms(w: VerifiedNpkgV3SymtabDepWitness) -> bool {
    w.no_duplicate_symbols
}

pub closed spec fn spec_sym_witness_no_dup_arches(w: VerifiedNpkgV3SymtabDepWitness) -> bool {
    w.no_duplicate_arches
}

pub closed spec fn spec_sym_witness_gaps_clean(w: VerifiedNpkgV3SymtabDepWitness) -> bool {
    w.exec_gaps_clean
}

pub closed spec fn spec_pol_witness_version(w: VerifiedNpkgV3PolicyBindingWitness) -> u32 {
    w.container_version
}

pub closed spec fn spec_pol_witness_sym_count(w: VerifiedNpkgV3PolicyBindingWitness) -> usize {
    w.exec_symbol_count
}

pub closed spec fn spec_pol_witness_stmt_count(w: VerifiedNpkgV3PolicyBindingWitness) -> usize {
    w.stmt_count
}

pub closed spec fn spec_pol_witness_bind_count(w: VerifiedNpkgV3PolicyBindingWitness) -> usize {
    w.code_binding_count
}

pub closed spec fn spec_pol_witness_profile_rank(w: VerifiedNpkgV3PolicyBindingWitness) -> u8 {
    w.proof_profile_rank
}

pub closed spec fn spec_pol_witness_host_arch(w: VerifiedNpkgV3PolicyBindingWitness) -> bool {
    w.host_arch_present
}

pub closed spec fn spec_pol_witness_authenticated(w: VerifiedNpkgV3PolicyBindingWitness) -> bool {
    w.authenticated
}

pub closed spec fn spec_pol_witness_dev_key_allowed(w: VerifiedNpkgV3PolicyBindingWitness) -> bool {
    w.dev_key_allowed
}

pub closed spec fn spec_pol_witness_isa_refinement(w: VerifiedNpkgV3PolicyBindingWitness) -> bool {
    w.isa_refinement_only
}

/// Pure spec predicate for retired legacy `.npkg` v1/v2 container header prefix.
pub open spec fn spec_is_legacy_v1_v2_npkg(bytes: Seq<u8>) -> bool {
    bytes.len() >= 12
        && bytes[0] == 0x4eu8
        && bytes[1] == 0x50u8
        && bytes[2] == 0x4bu8
        && bytes[3] == 0x47u8
        && bytes[5] == 0u8
        && bytes[6] == 0u8
        && bytes[7] == 0u8
        && (
            (bytes[4] == 1u8 && spec_u32_le(bytes, 8) == 1)
                || (bytes[4] == 2u8 && spec_u32_le(bytes, 8) == 2)
        )
}

/// Pure spec predicate for a valid `.npkg` ISA profile wire ID (`1..=6`).
pub open spec fn spec_is_valid_isa_wire_id(id: u32) -> bool {
    id >= NPKG_V3_ISA_X86_AVX512VL && id <= NPKG_V3_ISA_RISCV64
}

/// Pure spec predicate for `NARC\x01\x00\x00\x00` multi-arch executable directory magic.
pub open spec fn spec_narc_magic_ok(bytes: Seq<u8>) -> bool {
    bytes.len() >= NARC_HEADER_BYTES as int
        && bytes[0] == 0x4eu8
        && bytes[1] == 0x41u8
        && bytes[2] == 0x52u8
        && bytes[3] == 0x43u8
        && bytes[4] == 1u8
        && bytes[5] == 0u8
        && bytes[6] == 0u8
        && bytes[7] == 0u8
}

/// Pure spec predicate for pairwise distinctness of a `u32` sequence.
pub open spec fn spec_u32_seq_pairwise_distinct(s: Seq<u32>) -> bool {
    forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a < b < s.len() ==> s[a] != s[b]
}

/// Pure spec predicate that every byte in `buf[lo..hi]` is valid padding for `isa_wire_id`.
pub open spec fn spec_v3_exec_gap_valid(
    buf: Seq<u8>,
    lo: int,
    hi: int,
    isa_wire_id: u32,
) -> bool {
    0 <= lo <= hi <= buf.len()
        && (
            spec_bytes_all_zero(buf, lo, hi)
                || (
                    (isa_wire_id == NPKG_V3_ISA_X86_AVX512VL
                        || isa_wire_id == NPKG_V3_ISA_X86_AVX2
                        || isa_wire_id == NPKG_V3_ISA_X86_BASELINE)
                        && (forall|k: int|
                            lo <= k < hi ==> (
                                #[trigger] buf[k] == 0u8
                                    || buf[k] == 0x90u8
                                    || buf[k] == 0xccu8
                            ))
                )
                || (
                    isa_wire_id == NPKG_V3_ISA_AARCH64_NEON
                        && lo % 4 == 0
                        && (hi - lo) % 4 == 0
                        && (forall|k: int|
                            lo <= k && k + 4 <= hi && (k - lo) % 4 == 0 ==> (
                                (#[trigger] buf[k] == 0u8
                                    && buf[k + 1] == 0u8
                                    && buf[k + 2] == 0u8
                                    && buf[k + 3] == 0u8)
                                    || (buf[k] == 0x1fu8
                                        && buf[k + 1] == 0x20u8
                                        && buf[k + 2] == 0x03u8
                                        && buf[k + 3] == 0xd5u8)
                            ))
                )
                || (
                    isa_wire_id == NPKG_V3_ISA_RISCV64
                        && lo % 4 == 0
                        && (hi - lo) % 4 == 0
                        && (forall|k: int|
                            lo <= k && k + 4 <= hi && (k - lo) % 4 == 0 ==> (
                                (#[trigger] buf[k] == 0u8
                                    && buf[k + 1] == 0u8
                                    && buf[k + 2] == 0u8
                                    && buf[k + 3] == 0u8)
                                    || (buf[k] == 0x13u8
                                        && buf[k + 1] == 0u8
                                        && buf[k + 2] == 0u8
                                        && buf[k + 3] == 0u8)
                            ))
                )
        )
}

/// Pure spec predicate for a 32-byte digest being non-zero.
pub open spec fn spec_digest_nonzero(d: [u8; 32]) -> bool {
    exists|k: int| 0 <= k < 32 && #[trigger] d@[k] != 0u8
}

/// Pure spec mapping from `.npkg` ISA profile wire ID to native execution architecture ID.
pub open spec fn spec_arch_id_of_isa_wire(isa_wire_id: u32) -> Option<u8> {
    if isa_wire_id == NPKG_V3_ISA_X86_AVX512VL
        || isa_wire_id == NPKG_V3_ISA_X86_AVX2
        || isa_wire_id == NPKG_V3_ISA_X86_BASELINE
    {
        Some(NPKG_V3_ARCH_X86_64)
    } else if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
        Some(NPKG_V3_ARCH_AARCH64)
    } else if isa_wire_id == NPKG_V3_ISA_RISCV64 {
        Some(NPKG_V3_ARCH_RISCV64)
    } else {
        None
    }
}

/// Pure spec predicate for complete `.npkg` v3 admission policy & binding validity.
pub open spec fn spec_npkg_v3_policy_binding_valid(
    container_version: u32,
    custody: ReleaseKeyCustodyProfile,
    is_dev_ci_key: bool,
    is_authenticated: bool,
    require_authenticated: bool,
    has_integrity_only_const: bool,
    require_isa_refinement: bool,
    host_arch_present: bool,
    require_host_arch: bool,
    exec_symbol_count: usize,
    stmt_count: usize,
    code_binding_count: usize,
    replayed_count: usize,
    proof_profile_rank: u8,
    required_profile_rank: u8,
) -> bool {
    container_version == NPKG_VERSION_V3
        && (custody == ReleaseKeyCustodyProfile::ProductionRelease ==> !is_dev_ci_key)
        && (require_authenticated ==> is_authenticated)
        && (require_isa_refinement ==> !has_integrity_only_const)
        && (require_host_arch ==> host_arch_present)
        && exec_symbol_count > 0usize
        && stmt_count >= exec_symbol_count
        && code_binding_count >= exec_symbol_count
        && replayed_count == exec_symbol_count
        && proof_profile_rank >= NPKG_V3_PROFILE_MIN_RANK
        && proof_profile_rank <= NPKG_V3_PROFILE_MAX_RANK
        && required_profile_rank >= NPKG_V3_PROFILE_MIN_RANK
        && required_profile_rank <= NPKG_V3_PROFILE_MAX_RANK
        && proof_profile_rank >= required_profile_rank
}

/// Constructive refutation: `.unpkg`, `.nsto`, and legacy `.npkg` v1/v2 prefixes
/// never satisfy [`spec_npkg_v3_magic_ok`], and v1/v2 prefixes satisfy [`spec_is_legacy_v1_v2_npkg`].
pub proof fn lemma_legacy_and_unpkg_rejected(
    unpkg: Seq<u8>,
    nsto: Seq<u8>,
    v1: Seq<u8>,
    v2: Seq<u8>,
)
    requires
        unpkg.len() >= 8 && unpkg[0] == 0x55u8 && unpkg[1] == 0x4eu8 && unpkg[2] == 0x50u8 && unpkg[3] == 0x4bu8,
        nsto.len() >= 8 && nsto[0] == 0x4eu8 && nsto[1] == 0x53u8 && nsto[2] == 0x54u8 && nsto[3] == 0x4fu8,
        v1.len() >= 12 && v1[0] == 0x4eu8 && v1[1] == 0x50u8 && v1[2] == 0x4bu8 && v1[3] == 0x47u8
            && v1[4] == 1u8 && v1[5] == 0u8 && v1[6] == 0u8 && v1[7] == 0u8
            && spec_u32_le(v1, 8) == 1,
        v2.len() >= 12 && v2[0] == 0x4eu8 && v2[1] == 0x50u8 && v2[2] == 0x4bu8 && v2[3] == 0x47u8
            && v2[4] == 2u8 && v2[5] == 0u8 && v2[6] == 0u8 && v2[7] == 0u8
            && spec_u32_le(v2, 8) == 2,
    ensures
        !spec_npkg_v3_magic_ok(unpkg),
        !spec_npkg_v3_magic_ok(nsto),
        !spec_npkg_v3_magic_ok(v1),
        !spec_npkg_v3_magic_ok(v2),
        spec_is_legacy_v1_v2_npkg(v1),
        spec_is_legacy_v1_v2_npkg(v2),
{
}

/// Constructive refutation: any single non-zero byte inside an inter-section or trailing
/// gap `[lo, hi)` falsifies `spec_bytes_all_zero`.
pub proof fn lemma_nonzero_section_gap_rejected(buf: Seq<u8>, lo: int, hi: int, bad_idx: int)
    requires
        0 <= lo <= bad_idx < hi <= buf.len(),
        buf[bad_idx] != 0u8,
    ensures
        !spec_bytes_all_zero(buf, lo, hi),
{
}

/// Constructive refutation: any duplicate ISA wire ID at indices `a < b` falsifies
/// `spec_u32_seq_pairwise_distinct`.
pub proof fn lemma_duplicate_arch_rejected(arches: Seq<u32>, a: int, b: int)
    requires
        0 <= a < b < arches.len(),
        arches[a] == arches[b],
    ensures
        !spec_u32_seq_pairwise_distinct(arches),
{
}

/// Constructive refutation: dev-CI keys under `ProductionRelease` never satisfy
/// [`spec_npkg_v3_policy_binding_valid`].
pub proof fn lemma_policy_dev_key_in_prod_rejected(
    container_version: u32,
    is_authenticated: bool,
    require_authenticated: bool,
    has_integrity_only_const: bool,
    require_isa_refinement: bool,
    host_arch_present: bool,
    require_host_arch: bool,
    exec_symbol_count: usize,
    stmt_count: usize,
    code_binding_count: usize,
    replayed_count: usize,
    proof_profile_rank: u8,
    required_profile_rank: u8,
)
    ensures
        !spec_npkg_v3_policy_binding_valid(
            container_version,
            ReleaseKeyCustodyProfile::ProductionRelease,
            true,
            is_authenticated,
            require_authenticated,
            has_integrity_only_const,
            require_isa_refinement,
            host_arch_present,
            require_host_arch,
            exec_symbol_count,
            stmt_count,
            code_binding_count,
            replayed_count,
            proof_profile_rank,
            required_profile_rank,
        ),
{
}

/// Constructive refutation: unauthenticated admission, empty statements, insufficient
/// code bindings, integrity-only statements under ISA refinement, or absent host arch
/// never satisfy [`spec_npkg_v3_policy_binding_valid`].
pub proof fn lemma_policy_incomplete_or_unauth_rejected(
    container_version: u32,
    custody: ReleaseKeyCustodyProfile,
    is_dev_ci_key: bool,
    is_authenticated: bool,
    require_authenticated: bool,
    has_integrity_only_const: bool,
    require_isa_refinement: bool,
    host_arch_present: bool,
    require_host_arch: bool,
    exec_symbol_count: usize,
    stmt_count: usize,
    code_binding_count: usize,
    replayed_count: usize,
    proof_profile_rank: u8,
    required_profile_rank: u8,
)
    requires
        (require_authenticated && !is_authenticated)
            || (require_isa_refinement && has_integrity_only_const)
            || (require_host_arch && !host_arch_present)
            || exec_symbol_count == 0usize
            || stmt_count < exec_symbol_count
            || code_binding_count < exec_symbol_count
            || replayed_count != exec_symbol_count
            || proof_profile_rank < required_profile_rank,
    ensures
        !spec_npkg_v3_policy_binding_valid(
            container_version,
            custody,
            is_dev_ci_key,
            is_authenticated,
            require_authenticated,
            has_integrity_only_const,
            require_isa_refinement,
            host_arch_present,
            require_host_arch,
            exec_symbol_count,
            stmt_count,
            code_binding_count,
            replayed_count,
            proof_profile_rank,
            required_profile_rank,
        ),
{
}

} // verus!

/// Reads an exact 32-byte array starting at `off` in `bytes`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(out) =>
                    (off as int) + 32 <= bytes@.len()
                        && (forall|k: int| 0 <= k < 32 ==> #[trigger] out@[k] == bytes@[off as int + k]),
                None => (off as int) + 32 > bytes@.len(),
            },
    )
)]
pub fn read_bytes_32(bytes: &[u8], off: usize) -> Option<[u8; 32]> {
    let n = bytes.len();
    if n < 32usize || off > n - 32usize {
        return None;
    }
    let mut out = [0u8; 32];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == bytes@.len(),
            0usize <= i <= 32usize,
            n >= 32usize,
            off <= n - 32usize,
            forall|k: int| 0 <= k < i as int ==> #[trigger] out@[k] == bytes@[off as int + k],
        decreases 32usize - i,
    ))]
    while i < 32usize {
        out[i] = bytes[off + i];
        i = i + 1usize;
    }
    Some(out)
}

/// Checks whether a 32-byte digest is non-zero (`res <==> exists k: d[k] != 0`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_digest_nonzero(*d),
    )
)]
pub fn is_nonzero_digest_32(d: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 32usize,
            forall|k: int| 0 <= k < i as int ==> #[trigger] d@[k] == 0u8,
        decreases 32usize - i,
    ))]
    while i < 32usize {
        if d[i] != 0u8 {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Checks that every byte in `buf[lo..hi]` is identically `0x00`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            lo <= hi,
            hi <= buf@.len(),
        ensures
            res.is_ok() <==> spec_bytes_all_zero(buf@, lo as int, hi as int),
            res.is_err() ==> res == Err(NpkgV3ErrorKind::ProofTampered),
    )
)]
pub fn check_zero_gap_bytes(buf: &[u8], lo: usize, hi: usize) -> Result<(), NpkgV3ErrorKind> {
    let mut k: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= k <= hi <= buf@.len(),
            spec_bytes_all_zero(buf@, lo as int, k as int),
        decreases hi - k,
    ))]
    while k < hi {
        if buf[k] != 0u8 {
            return Err(NpkgV3ErrorKind::ProofTampered);
        }
        k = k + 1usize;
    }
    Ok(())
}

/// Maps `NpkgV3CoreError` to canonical `NpkgV3ErrorKind`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            e == NpkgV3CoreError::UnverifiedDepthForbidden
                ==> res == NpkgV3ErrorKind::UnverifiedForbidden,
            (e == NpkgV3CoreError::MissingProofTableFlag
                || e == NpkgV3CoreError::MissingEmbeddedNld1
                || e == NpkgV3CoreError::ProofCountMismatch
                || e == NpkgV3CoreError::EmptyNld1Blob)
                ==> res == NpkgV3ErrorKind::MissingEmbeddedNld1,
            e == NpkgV3CoreError::ProofPaddingTamper ==> res == NpkgV3ErrorKind::ProofTampered,
    )
)]
pub const fn map_npkg_v3_core_error(e: NpkgV3CoreError) -> NpkgV3ErrorKind {
    match e {
        NpkgV3CoreError::UnverifiedDepthForbidden => NpkgV3ErrorKind::UnverifiedForbidden,
        NpkgV3CoreError::MissingProofTableFlag
        | NpkgV3CoreError::MissingEmbeddedNld1
        | NpkgV3CoreError::ProofCountMismatch
        | NpkgV3CoreError::EmptyNld1Blob => NpkgV3ErrorKind::MissingEmbeddedNld1,
        NpkgV3CoreError::ProofPaddingTamper => NpkgV3ErrorKind::ProofTampered,
        NpkgV3CoreError::BadVersion
        | NpkgV3CoreError::BadProofEntrySize
        | NpkgV3CoreError::ProofTableUnaligned
        | NpkgV3CoreError::ProofTableOverflow
        | NpkgV3CoreError::ProofTableExceedsFile
        | NpkgV3CoreError::ProofTableOverlap
        | NpkgV3CoreError::SectionGeometryInvalid
        | NpkgV3CoreError::TruncatedProofTableHeader
        | NpkgV3CoreError::BadProofTableMagic
        | NpkgV3CoreError::NonZeroProofTableReserved
        | NpkgV3CoreError::ProofDirectoryExceedsSection
        | NpkgV3CoreError::ProofEntryCountExceedsMax
        | NpkgV3CoreError::Nld1BlobUnaligned
        | NpkgV3CoreError::Nld1BlobOverflow
        | NpkgV3CoreError::Nld1BlobExceedsSection
        | NpkgV3CoreError::Nld1BlobOverlapOrUnsorted
        | NpkgV3CoreError::ProofStackBoundMismatch
        | NpkgV3CoreError::ProofIsaWireIdMismatch
        | NpkgV3CoreError::Riscv64SliceInvalid
        | NpkgV3CoreError::Riscv64CodeMisaligned
        | NpkgV3CoreError::SecondaryContainerForbidden
        | NpkgV3CoreError::TruncatedDepTableHeader
        | NpkgV3CoreError::BadDepTableMagic
        | NpkgV3CoreError::NonZeroDepTableReserved
        | NpkgV3CoreError::DepCountExceedsMax
        | NpkgV3CoreError::DepTableLenMismatch => NpkgV3ErrorKind::StructuralInvalid,
    }
}

/// Maps `OuroborosBindingError` to canonical `NpkgV3ErrorKind`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            e == OuroborosBindingError::NonNpkgV3Container
                ==> res == NpkgV3ErrorKind::StructuralInvalid,
            e == OuroborosBindingError::CodeDefNotReferenced
                ==> res == NpkgV3ErrorKind::CodeNotReferenced,
            e == OuroborosBindingError::MeaningClosureMismatch
                ==> res == NpkgV3ErrorKind::MeaningClosureMismatch,
            e == OuroborosBindingError::DevKeyNotRejected
                ==> res == NpkgV3ErrorKind::DevKeyForbidden,
    )
)]
pub const fn map_ouroboros_binding_error(e: OuroborosBindingError) -> NpkgV3ErrorKind {
    match e {
        OuroborosBindingError::NonNpkgV3Container => NpkgV3ErrorKind::StructuralInvalid,
        OuroborosBindingError::CodeDefNotReferenced => NpkgV3ErrorKind::CodeNotReferenced,
        OuroborosBindingError::MeaningClosureMismatch => NpkgV3ErrorKind::MeaningClosureMismatch,
        OuroborosBindingError::DevKeyNotRejected => NpkgV3ErrorKind::DevKeyForbidden,
        OuroborosBindingError::EmptyShippedCode
        | OuroborosBindingError::CodeBytesMismatch
        | OuroborosBindingError::UnanchoredCircularBootstrap
        | OuroborosBindingError::GenerationNotMonotone
        | OuroborosBindingError::SpecIdMismatch
        | OuroborosBindingError::StackWidened
        | OuroborosBindingError::StackExceedsAbiCap
        | OuroborosBindingError::CtLevelDowngraded
        | OuroborosBindingError::CtLevelBelowMinimum
        | OuroborosBindingError::StepBoundRegressed
        | OuroborosBindingError::NotSelfAdmitted
        | OuroborosBindingError::Stage0NonZeroRc
        | OuroborosBindingError::VerusSelfNonZeroRc
        | OuroborosBindingError::X86NonZeroRc
        | OuroborosBindingError::WasmNonZeroRc
        | OuroborosBindingError::CrossIsaDigestDivergence
        | OuroborosBindingError::ManifestMinNodesZero
        | OuroborosBindingError::ManifestInsufficientNodes
        | OuroborosBindingError::ManifestNodeCountMismatch
        | OuroborosBindingError::ManifestNodesNotAdmitted
        | OuroborosBindingError::ManifestMerkleRootMismatch => NpkgV3ErrorKind::CodeBindingMismatch,
    }
}

/// Maps `NpkgV3CustodyBindingError` to canonical `NpkgV3ErrorKind`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            e == NpkgV3CustodyBindingError::LegacyContainerRetired
                ==> res == NpkgV3ErrorKind::LegacyUnreplayedRetired,
            e == NpkgV3CustodyBindingError::UnsupportedFutureVersion
                ==> res == NpkgV3ErrorKind::StructuralInvalid,
            e == NpkgV3CustodyBindingError::DevKeyForbiddenInProduction
                ==> res == NpkgV3ErrorKind::DevKeyForbidden,
            e == NpkgV3CustodyBindingError::EmptyExecSymbols
                ==> res == NpkgV3ErrorKind::MissingEmbeddedNld1,
            e == NpkgV3CustodyBindingError::InsufficientStatements
                ==> res == NpkgV3ErrorKind::UnboundStatement,
            e == NpkgV3CustodyBindingError::InsufficientCodeBindings
                ==> res == NpkgV3ErrorKind::BindingRequired,
    )
)]
pub const fn map_custody_binding_error(e: NpkgV3CustodyBindingError) -> NpkgV3ErrorKind {
    match e {
        NpkgV3CustodyBindingError::LegacyContainerRetired => {
            NpkgV3ErrorKind::LegacyUnreplayedRetired
        }
        NpkgV3CustodyBindingError::UnsupportedFutureVersion => NpkgV3ErrorKind::StructuralInvalid,
        NpkgV3CustodyBindingError::DevKeyForbiddenInProduction => NpkgV3ErrorKind::DevKeyForbidden,
        NpkgV3CustodyBindingError::EmptyExecSymbols => NpkgV3ErrorKind::MissingEmbeddedNld1,
        NpkgV3CustodyBindingError::InsufficientStatements => NpkgV3ErrorKind::UnboundStatement,
        NpkgV3CustodyBindingError::InsufficientCodeBindings => NpkgV3ErrorKind::BindingRequired,
    }
}

/// Verus-verified legacy `.npkg` v1/v2 container refusal (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> !spec_is_legacy_v1_v2_npkg(bytes@),
            res.is_err() ==> res == Err(NpkgV3ErrorKind::LegacyUnreplayedRetired),
    )
)]
pub fn reject_legacy_v1_v2_npkg(bytes: &[u8]) -> Result<(), NpkgV3ErrorKind> {
    if bytes.len() >= 12usize {
        let ver = match read_u32_le(bytes, 8usize) {
            Some(v) => v,
            None => 0u32,
        };
        let prefix_npkg = bytes[0] == 0x4eu8
            && bytes[1] == 0x50u8
            && bytes[2] == 0x4bu8
            && bytes[3] == 0x47u8
            && bytes[5] == 0u8
            && bytes[6] == 0u8
            && bytes[7] == 0u8;
        if prefix_npkg && ((bytes[4] == 1u8 && ver == 1u32) || (bytes[4] == 2u8 && ver == 2u32)) {
            return Err(NpkgV3ErrorKind::LegacyUnreplayedRetired);
        }
    }
    Ok(())
}

/// Checks a single section span `(off, len)` against file length `file_len` and `min_off`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(sp) =>
                    (len == 0u64 ==> (off == 0u64 && sp.off == 0usize && sp.len == 0usize))
                        && (len > 0u64 ==> (
                            sp.off as u64 == off
                                && sp.len as u64 == len
                                && sp.off >= min_off
                                && (sp.off as int) + (sp.len as int) <= file_len as int
                        )),
                Err(e) => e == NpkgV3ErrorKind::StructuralInvalid,
            },
    )
)]
fn validate_section_span(
    off: u64,
    len: u64,
    min_off: usize,
    file_len: usize,
) -> Result<NpkgV3SectionSpan, NpkgV3ErrorKind> {
    if len == 0u64 {
        if off != 0u64 {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        return Ok(NpkgV3SectionSpan {
            off: 0usize,
            len: 0usize,
        });
    }
    if off > usize::MAX as u64 || len > usize::MAX as u64 {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let s = off as usize;
    let l = len as usize;
    if s < min_off {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let end = match s.checked_add(l) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if end > file_len {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    Ok(NpkgV3SectionSpan { off: s, len: l })
}

/// Sorts `count` active section regions by `(off, len)` in ascending order, checks pairwise
/// non-overlap, and verifies that every inter-section and trailing gap in `raw` is all `0x00`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            1usize <= count <= 8usize,
            forall|k: int| 0 <= k < count as int ==>
                (#[trigger] regions@[k].off as int) + (regions@[k].len as int) <= raw@.len(),
        ensures
            match res {
                Ok(()) => true,
                Err(e) =>
                    e == NpkgV3ErrorKind::StructuralInvalid
                        || e == NpkgV3ErrorKind::ProofTampered,
            },
    )
)]
fn sort_and_verify_zero_section_gaps(
    raw: &[u8],
    regions: &mut [NpkgV3SectionSpan; 8],
    count: usize,
) -> Result<(), NpkgV3ErrorKind> {
    let mut i: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1usize <= count <= 8usize,
            1usize <= i <= count,
            forall|k: int| 0 <= k < count as int ==>
                (#[trigger] regions@[k].off as int) + (regions@[k].len as int) <= raw@.len(),
            forall|a: int, b: int| #![trigger regions@[a], regions@[b]]
                0 <= a < b < i as int ==> regions@[a].off <= regions@[b].off,
        decreases count - i,
    ))]
    while i < count {
        let key = regions[i];
        let mut j: usize = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1usize <= count <= 8usize,
                1usize <= i < count,
                0usize <= j <= i,
                (key.off as int) + (key.len as int) <= raw@.len(),
                forall|k: int| 0 <= k < count as int ==>
                    (#[trigger] regions@[k].off as int) + (regions@[k].len as int) <= raw@.len(),
                forall|a: int, b: int| #![trigger regions@[a], regions@[b]]
                    0 <= a < b < j as int ==> regions@[a].off <= regions@[b].off,
                forall|a: int, b: int| #![trigger regions@[a], regions@[b]]
                    (j as int) <= a && a < b && b <= (i as int)
                        ==> regions@[a].off <= regions@[b].off,
                forall|a: int, b: int| #![trigger regions@[a], regions@[b]]
                    0 <= a && a < (j as int) && (j as int) < b && b <= (i as int)
                        ==> regions@[a].off <= regions@[b].off,
                forall|k: int| (j as int) < k && k <= (i as int)
                    ==> key.off < #[trigger] regions@[k].off,
            decreases j,
        ))]
        while j > 0usize && regions[j - 1usize].off > key.off {
            regions[j] = regions[j - 1usize];
            j = j - 1usize;
        }
        regions[j] = key;
        i = i + 1usize;
    }

    let raw_len = raw.len();
    let mut cur: usize = 0usize;
    let mut idx: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            raw_len == raw@.len(),
            1usize <= count <= 8usize,
            0usize <= idx <= count,
            cur <= raw_len,
            forall|k: int| 0 <= k < count as int ==>
                (#[trigger] regions@[k].off as int) + (regions@[k].len as int) <= raw_len as int,
        decreases count - idx,
    ))]
    while idx < count {
        let sp = regions[idx];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((regions@[idx as int].off as int) + (regions@[idx as int].len as int) <= raw_len as int);
        }
        if sp.off < cur {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        check_zero_gap_bytes(raw, cur, sp.off)?;
        cur = sp.off + sp.len;
        idx = idx + 1usize;
    }
    check_zero_gap_bytes(raw, cur, raw_len)?;
    Ok(())
}

/// Internal decoded 576-byte `.npkg` v3 raw header fields (keeps SMT proof context small).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RawV3HeaderFields {
    version: u32,
    flags: u32,
    artifact_blake3: [u8; 32],
    symtab_off: u64,
    symtab_count: u32,
    symtab_entry_size: u32,
    metadata_off: u64,
    metadata_len: u64,
    payload_off: u64,
    payload_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    witness_off: u64,
    witness_len: u64,
    approval_off: u64,
    approval_len: u64,
    total_file_len: u64,
    reserved_zero: u64,
    symtab_blake3: [u8; 32],
    metadata_blake3: [u8; 32],
    payload_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    witness_blake3: [u8; 32],
    approval_blake3: [u8; 32],
    slot_448: [u8; 32],
    header_blake3: [u8; 32],
    proof_table_off: u64,
    proof_table_len: u64,
    proof_table_count: u32,
    proof_table_entry_size: u32,
    verification_depth: u32,
    ext_reserved: u32,
    proof_table_blake3: [u8; 32],
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            raw@.len() >= NPKG_V3_HEADER_SIZE_USIZE as int,
        ensures
            res.is_ok(),
    )
)]
fn decode_npkg_v3_raw_header_fields(raw: &[u8]) -> Result<RawV3HeaderFields, NpkgV3ErrorKind> {
    let version = match read_u32_le(raw, 8usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let flags = match read_u32_le(raw, 12usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let artifact_blake3 = match read_bytes_32(raw, 112usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let symtab_off = match read_u64_le(raw, 144usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let symtab_count = match read_u32_le(raw, 152usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let symtab_entry_size = match read_u32_le(raw, 156usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let metadata_off = match read_u64_le(raw, 160usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let metadata_len = match read_u64_le(raw, 168usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let payload_off = match read_u64_le(raw, 176usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let payload_len = match read_u64_le(raw, 184usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let exec_text_off = match read_u64_le(raw, 192usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let exec_text_len = match read_u64_le(raw, 200usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let witness_off = match read_u64_le(raw, 208usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let witness_len = match read_u64_le(raw, 216usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let approval_off = match read_u64_le(raw, 224usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let approval_len = match read_u64_le(raw, 232usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let total_file_len = match read_u64_le(raw, 240usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let reserved_zero = match read_u64_le(raw, 248usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let symtab_blake3 = match read_bytes_32(raw, 256usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let metadata_blake3 = match read_bytes_32(raw, 288usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let payload_blake3 = match read_bytes_32(raw, 320usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let exec_text_blake3 = match read_bytes_32(raw, 352usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let witness_blake3 = match read_bytes_32(raw, 384usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let approval_blake3 = match read_bytes_32(raw, 416usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let slot_448 = match read_bytes_32(raw, 448usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let header_blake3 = match read_bytes_32(raw, 480usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let proof_table_off = match read_u64_le(raw, 512usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let proof_table_len = match read_u64_le(raw, 520usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let proof_table_count = match read_u32_le(raw, 528usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let proof_table_entry_size = match read_u32_le(raw, 532usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let verification_depth = match read_u32_le(raw, 536usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let ext_reserved = match read_u32_le(raw, 540usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let proof_table_blake3 = match read_bytes_32(raw, 544usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    Ok(RawV3HeaderFields {
        version,
        flags,
        artifact_blake3,
        symtab_off,
        symtab_count,
        symtab_entry_size,
        metadata_off,
        metadata_len,
        payload_off,
        payload_len,
        exec_text_off,
        exec_text_len,
        witness_off,
        witness_len,
        approval_off,
        approval_len,
        total_file_len,
        reserved_zero,
        symtab_blake3,
        metadata_blake3,
        payload_blake3,
        exec_text_blake3,
        witness_blake3,
        approval_blake3,
        slot_448,
        header_blake3,
        proof_table_off,
        proof_table_len,
        proof_table_count,
        proof_table_entry_size,
        verification_depth,
        ext_reserved,
        proof_table_blake3,
    })
}

/// Parses and validates the 576-byte `.npkg` v3 header, rejects legacy v1/v2, `.unpkg`,
/// `.nsto`, and unknown magics fail-closed, checks header+extension BLAKE3 coverage,
/// validates all 7 section bounds & 4 KiB alignment via `validate_npkg_v3_section_layout`,
/// and proves zero inter-section/trailing padding gaps across the entire container.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(p) =>
                    raw@.len() >= NPKG_V3_HEADER_SIZE_USIZE as int
                        && raw@.len() <= NPKG_V3_MAX_FILE_BYTES as int
                        && !spec_is_legacy_v1_v2_npkg(raw@)
                        && spec_npkg_v3_magic_ok(raw@)
                        && p.version == NPKG_VERSION_V3
                        && p.verification_depth == NPKG_V3_DEPTH_SPEC_VERIFIED
                        && p.symtab_count > 0u32
                        && p.symtab_count <= NPKG_V3_MAX_SYMBOLS
                        && p.proof_table_count == p.symtab_count
                        && p.total_file_len as int == raw@.len()
                        && (p.elf_kind_wire == 0u8 || p.elf_kind_wire == 1u8)
                        && p.zero_gaps_verified
                        && p.header_hashes_verified
                        && (forall|k: int| 0 <= k < 7 ==>
                            (#[trigger] p.section_spans@[k].off as int)
                                + (p.section_spans@[k].len as int) <= raw@.len()),
                Err(_) => true,
            },
    )
)]
pub fn parse_npkg_v3_header_and_zero_gaps(
    raw: &[u8],
    ext_hdr_digest: &[u8; 32],
    hdr_prefix_digest: &[u8; 32],
) -> Result<NpkgV3HeaderParsed, NpkgV3ErrorKind> {
    reject_legacy_v1_v2_npkg(raw)?;
    if raw.len() < NPKG_V3_HEADER_SIZE_USIZE {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let fl = raw.len() as u64;
    if fl > NPKG_V3_MAX_FILE_BYTES {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if validate_single_executable_container_magic(raw).is_err() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let f = decode_npkg_v3_raw_header_fields(raw)?;

    if f.version != NPKG_VERSION_V3
        || (f.flags & !NPKG_V3_KNOWN_FLAGS_MASK) != 0u32
        || f.reserved_zero != 0u64
        || f.ext_reserved != 0u32
        || f.total_file_len != fl
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }

    if !ct_eq_32(ext_hdr_digest, &f.slot_448) || !ct_eq_32(hdr_prefix_digest, &f.header_blake3) {
        return Err(NpkgV3ErrorKind::ProofTampered);
    }

    let is_exec = (f.flags & NPKG_V3_FLAG_ELF_EXEC) != 0u32;
    let is_dyn = (f.flags & NPKG_V3_FLAG_ELF_DYN) != 0u32;
    let elf_kind_wire = if is_exec && !is_dyn {
        0u8
    } else if !is_exec && is_dyn {
        1u8
    } else {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    };

    if f.symtab_entry_size as usize != NPKG_V3_SYMTAB_ENTRY_BYTES
        || f.symtab_count == 0u32
        || f.symtab_count > NPKG_V3_MAX_SYMBOLS
        || f.metadata_len == 0u64
        || f.metadata_len > NPKG_V3_MAX_METADATA_BYTES
        || f.payload_len == 0u64
        || (f.payload_off % NPKG_V3_PAGE_SIZE) != 0u64
        || f.exec_text_len == 0u64
        || (f.exec_text_off % NPKG_V3_PAGE_SIZE) != 0u64
        || ((f.flags & NPKG_V3_FLAG_HAS_EXEC_TEXT) != 0u32) != (f.exec_text_len > 0u64)
        || ((f.flags & NPKG_V3_FLAG_HAS_WITNESS) != 0u32) != (f.witness_len > 0u64)
        || ((f.flags & NPKG_V3_FLAG_HAS_APPROVAL) != 0u32) != (f.approval_len > 0u64)
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }

    if let Err(e) = validate_npkg_v3_section_layout(
        f.version,
        f.flags,
        f.verification_depth,
        fl,
        f.symtab_count,
        f.payload_off,
        f.payload_len,
        f.exec_text_off,
        f.exec_text_len,
        f.proof_table_off,
        f.proof_table_len,
        f.proof_table_count,
        f.proof_table_entry_size,
    ) {
        return Err(map_npkg_v3_core_error(e));
    }

    let symtab_len = (f.symtab_count as u64) * (NPKG_V3_SYMTAB_ENTRY_BYTES as u64);
    let sp0 = validate_section_span(
        f.symtab_off,
        symtab_len,
        NPKG_V3_HEADER_SIZE_USIZE,
        raw.len(),
    )?;
    let sp1 = validate_section_span(
        f.metadata_off,
        f.metadata_len,
        NPKG_V3_HEADER_SIZE_USIZE,
        raw.len(),
    )?;
    let sp2 = validate_section_span(
        f.exec_text_off,
        f.exec_text_len,
        NPKG_V3_HEADER_SIZE_USIZE,
        raw.len(),
    )?;
    let sp3 = validate_section_span(
        f.payload_off,
        f.payload_len,
        NPKG_V3_HEADER_SIZE_USIZE,
        raw.len(),
    )?;
    let sp4 = validate_section_span(
        f.witness_off,
        f.witness_len,
        NPKG_V3_HEADER_SIZE_USIZE,
        raw.len(),
    )?;
    let sp5 = validate_section_span(
        f.approval_off,
        f.approval_len,
        NPKG_V3_HEADER_SIZE_USIZE,
        raw.len(),
    )?;
    let sp6 = validate_section_span(
        f.proof_table_off,
        f.proof_table_len,
        NPKG_V3_HEADER_SIZE_USIZE,
        raw.len(),
    )?;

    let spans = [sp0, sp1, sp2, sp3, sp4, sp5, sp6];
    let z = NpkgV3SectionSpan {
        off: 0usize,
        len: 0usize,
    };
    let mut regions = [z; 8];
    regions[0] = NpkgV3SectionSpan {
        off: 0usize,
        len: NPKG_V3_HEADER_SIZE_USIZE,
    };
    let mut rcount: usize = 1usize;
    let mut si: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= si <= 7usize,
            1usize <= rcount <= si + 1usize,
            raw@.len() >= NPKG_V3_HEADER_SIZE_USIZE as int,
            forall|k: int| 0 <= k < 7 ==>
                (#[trigger] spans@[k].off as int) + (spans@[k].len as int) <= raw@.len(),
            forall|k: int| 0 <= k < rcount as int ==>
                (#[trigger] regions@[k].off as int) + (regions@[k].len as int) <= raw@.len(),
        decreases 7usize - si,
    ))]
    while si < 7usize {
        if spans[si].len > 0usize {
            regions[rcount] = spans[si];
            rcount = rcount + 1usize;
        }
        si = si + 1usize;
    }
    sort_and_verify_zero_section_gaps(raw, &mut regions, rcount)?;

    let is_fat_multi_isa = (f.flags & NPKG_V3_FLAG_FAT_MULTI_ISA) != 0u32;
    Ok(NpkgV3HeaderParsed {
        version: f.version,
        flags: f.flags,
        elf_kind_wire,
        is_fat_multi_isa,
        symtab_count: f.symtab_count,
        verification_depth: f.verification_depth,
        total_file_len: f.total_file_len,
        proof_table_off: f.proof_table_off,
        proof_table_len: f.proof_table_len,
        proof_table_count: f.proof_table_count,
        proof_table_blake3: f.proof_table_blake3,
        artifact_blake3: f.artifact_blake3,
        section_spans: spans,
        section_digests: [
            f.symtab_blake3,
            f.metadata_blake3,
            f.exec_text_blake3,
            f.payload_blake3,
            f.witness_blake3,
            f.approval_blake3,
            f.proof_table_blake3,
        ],
        zero_gaps_verified: true,
        header_hashes_verified: true,
    })
}

/// Verifies all 7 section BLAKE3 digests + `artifact_blake3 == payload_blake3` and mints
/// the non-forgeable [`VerifiedNpkgV3HeaderLayoutWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    parsed.version == NPKG_VERSION_V3
                        && parsed.verification_depth == NPKG_V3_DEPTH_SPEC_VERIFIED
                        && parsed.zero_gaps_verified
                        && parsed.header_hashes_verified
                        && (forall|k: int| 0 <= k < 7 ==>
                            #[trigger] section_digests@[k]@ == parsed.section_digests@[k]@)
                        && parsed.artifact_blake3@ == parsed.section_digests@[3]@
                        && spec_hdr_witness_version(w) == parsed.version
                        && spec_hdr_witness_flags(w) == parsed.flags
                        && spec_hdr_witness_elf_kind(w) == parsed.elf_kind_wire
                        && spec_hdr_witness_is_fat(w) == parsed.is_fat_multi_isa
                        && spec_hdr_witness_symtab_count(w) == parsed.symtab_count
                        && spec_hdr_witness_depth(w) == parsed.verification_depth
                        && spec_hdr_witness_total_len(w) == parsed.total_file_len
                        && spec_hdr_witness_pt_off(w) == parsed.proof_table_off
                        && spec_hdr_witness_pt_len(w) == parsed.proof_table_len
                        && spec_hdr_witness_spans(w) == parsed.section_spans
                        && spec_hdr_witness_zero_gaps(w)
                        && spec_hdr_witness_hdr_hashes(w),
                Err(e) =>
                    e == NpkgV3ErrorKind::StructuralInvalid
                        || e == NpkgV3ErrorKind::ProofTampered,
            },
    )
)]
pub fn verify_npkg_v3_header_layout_witness(
    parsed: &NpkgV3HeaderParsed,
    section_digests: &[[u8; 32]; 7],
) -> Result<VerifiedNpkgV3HeaderLayoutWitness, NpkgV3ErrorKind> {
    if parsed.version != NPKG_VERSION_V3
        || parsed.verification_depth != NPKG_V3_DEPTH_SPEC_VERIFIED
        || parsed.symtab_count == 0u32
        || parsed.symtab_count > NPKG_V3_MAX_SYMBOLS
        || parsed.proof_table_count != parsed.symtab_count
        || !parsed.zero_gaps_verified
        || !parsed.header_hashes_verified
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 7usize,
            forall|k: int| 0 <= k < i as int ==>
                #[trigger] section_digests@[k]@ == parsed.section_digests@[k]@,
        decreases 7usize - i,
    ))]
    while i < 7usize {
        if !ct_eq_32(&section_digests[i], &parsed.section_digests[i]) {
            return Err(NpkgV3ErrorKind::ProofTampered);
        }
        i = i + 1usize;
    }
    if !ct_eq_32(&parsed.artifact_blake3, &parsed.section_digests[3]) {
        return Err(NpkgV3ErrorKind::ProofTampered);
    }
    Ok(VerifiedNpkgV3HeaderLayoutWitness {
        version: parsed.version,
        flags: parsed.flags,
        elf_kind_wire: parsed.elf_kind_wire,
        is_fat_multi_isa: parsed.is_fat_multi_isa,
        symtab_count: parsed.symtab_count,
        verification_depth: parsed.verification_depth,
        total_file_len: parsed.total_file_len,
        proof_table_off: parsed.proof_table_off,
        proof_table_len: parsed.proof_table_len,
        proof_table_blake3: parsed.proof_table_blake3,
        section_spans: parsed.section_spans,
        zero_gaps_verified: parsed.zero_gaps_verified,
        header_hashes_verified: parsed.header_hashes_verified,
    })
}

/// Computes the canonical domain-separated BLAKE3-256 digest of the 64-byte `.npkg` v3
/// extension header: `BLAKE3("noble-npkg-v3-ext-hdr/v1" || 0x00 || ext[0..64])`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_v3_ext_header_blake3(ext: &[u8; 64]) -> [u8; 32] {
    let dom: [u8; 24] = [
        0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6eu8, 0x70u8, 0x6bu8, 0x67u8, 0x2du8,
        0x76u8, 0x33u8, 0x2du8, 0x65u8, 0x78u8, 0x74u8, 0x2du8, 0x68u8, 0x64u8, 0x72u8, 0x2fu8,
        0x76u8, 0x31u8,
    ];
    blake3_hash_domain_nul_payload(&dom, ext)
}

/// One-shot Verus-verified `.npkg` v3 576-byte header parser, legacy/secondary container
/// refuser, 7-section zero-gap validator, and 9-digest BLAKE3 verifier minting
/// [`VerifiedNpkgV3HeaderLayoutWitness`] directly from raw container bytes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    raw@.len() >= NPKG_V3_HEADER_SIZE_USIZE as int
                        && raw@.len() <= NPKG_V3_MAX_FILE_BYTES as int
                        && !spec_is_legacy_v1_v2_npkg(raw@)
                        && spec_npkg_v3_magic_ok(raw@)
                        && spec_hdr_witness_version(w) == NPKG_VERSION_V3
                        && spec_hdr_witness_depth(w) == NPKG_V3_DEPTH_SPEC_VERIFIED
                        && spec_hdr_witness_zero_gaps(w)
                        && spec_hdr_witness_hdr_hashes(w)
                        && (forall|k: int| 0 <= k < 7 ==>
                            (#[trigger] spec_hdr_witness_spans(w)@[k].off as int)
                                + (spec_hdr_witness_spans(w)@[k].len as int) <= raw@.len()),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_header_and_sections_from_bytes(
    raw: &[u8],
) -> Result<VerifiedNpkgV3HeaderLayoutWitness, NpkgV3ErrorKind> {
    reject_legacy_v1_v2_npkg(raw)?;
    if raw.len() < NPKG_V3_HEADER_SIZE_USIZE {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut ext = [0u8; 64];
    let mut ei: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= ei <= 64usize,
            raw@.len() >= NPKG_V3_HEADER_SIZE_USIZE as int,
        decreases 64usize - ei,
    ))]
    while ei < 64usize {
        ext[ei] = raw[NPKG_V3_BASE_HEADER_BYTES + ei];
        ei = ei + 1usize;
    }
    let ext_dig = compute_v3_ext_header_blake3(&ext);
    let hdr_dig = blake3_hash_256(&raw[0..NPKG_V3_HEADER_HASH_COVERED]);
    let parsed = parse_npkg_v3_header_and_zero_gaps(raw, &ext_dig, &hdr_dig)?;
    let mut digs = [[0u8; 32]; 7];
    let mut i: usize = 0usize;
    let _raw_len = raw.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            _raw_len == raw@.len(),
            0usize <= i <= 7usize,
            forall|k: int| 0 <= k < 7 ==>
                (#[trigger] parsed.section_spans@[k].off as int)
                    + (parsed.section_spans@[k].len as int) <= _raw_len as int,
        decreases 7usize - i,
    ))]
    while i < 7usize {
        let sp = parsed.section_spans[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((parsed.section_spans@[i as int].off as int)
                + (parsed.section_spans@[i as int].len as int) <= _raw_len as int);
        }
        digs[i] = blake3_hash_256(&raw[sp.off..sp.off + sp.len]);
        i = i + 1usize;
    }
    verify_npkg_v3_header_layout_witness(&parsed, &digs)
}

/// Validates a non-empty NUL-padded UTF-8 byte field: finds the first `0x00` (`> 0`),
/// enforces that all trailing padding bytes are `0x00`, and validates UTF-8 on `slice[..nul]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(nul) =>
                    0usize < nul
                        && (nul as int) < slice@.len()
                        && (forall|k: int| 0 <= k < nul as int ==> #[trigger] slice@[k] != 0u8)
                        && spec_bytes_all_zero(slice@, nul as int, slice@.len() as int),
                Err(e) => e == NpkgV3ErrorKind::StructuralInvalid,
            },
    )
)]
pub fn decode_nul_padded_utf8_len(slice: &[u8]) -> Result<usize, NpkgV3ErrorKind> {
    let mut nul: usize = 0usize;
    let mut found: bool = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= nul <= slice@.len(),
            !found ==> (forall|k: int| 0 <= k < nul as int ==> #[trigger] slice@[k] != 0u8),
            found ==> (
                (nul as int) < slice@.len()
                    && slice@[nul as int] == 0u8
                    && (forall|k: int| 0 <= k < nul as int ==> #[trigger] slice@[k] != 0u8)
            ),
        decreases slice@.len() - nul,
    ))]
    while nul < slice.len() {
        if slice[nul] == 0u8 {
            found = true;
            break;
        }
        nul = nul + 1usize;
    }
    if !found || nul == 0usize {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut k: usize = nul;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            nul <= k <= slice@.len(),
            spec_bytes_all_zero(slice@, nul as int, k as int),
        decreases slice@.len() - k,
    ))]
    while k < slice.len() {
        if slice[k] != 0u8 {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        k = k + 1usize;
    }
    if validate_utf8_bytes(&slice[0..nul]).is_err() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    Ok(nul)
}

/// Parses and validates one 128-byte `.npkg` v3 symbol-table entry (`NpkgV3SymEntry`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(sym) =>
                    entry@.len() == NPKG_V3_SYMTAB_ENTRY_BYTES as int
                        && 0usize < sym.name_len && sym.name_len < NPKG_V3_SYM_NAME_MAX
                        && 0usize < sym.isa_len && sym.isa_len < NPKG_V3_SYM_ISA_MAX
                        && sym.size_bytes > 0u32
                        && spec_is_valid_isa_wire_id(sym.isa_wire_id)
                        && spec_npkg_v3_symbol_in_exec_bounds(
                            sym.exec_offset as usize,
                            sym.size_bytes as usize,
                            exec_text_len as usize,
                        ),
                Err(e) => e == NpkgV3ErrorKind::StructuralInvalid,
            },
    )
)]
pub fn parse_npkg_v3_sym_entry(
    entry: &[u8],
    total_file_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    isa_wire_id: u32,
) -> Result<NpkgV3SymEntry, NpkgV3ErrorKind> {
    if entry.len() != NPKG_V3_SYMTAB_ENTRY_BYTES {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if isa_wire_id < NPKG_V3_ISA_X86_AVX512VL || isa_wire_id > NPKG_V3_ISA_RISCV64 {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if exec_text_len > usize::MAX as u64 {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let name_len = decode_nul_padded_utf8_len(&entry[0..NPKG_V3_SYM_NAME_MAX])?;
    let exec_offset = match read_u32_le(entry, 64usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let size_bytes = match read_u32_le(entry, 68usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let stack_bound_bytes = match read_u32_le(entry, 72usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let reserved = match read_u32_le(entry, 76usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if reserved != 0u32 || size_bytes == 0u32 {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if validate_npkg_header_geometry(
        total_file_len,
        NPKG_V3_HEADER_SIZE,
        exec_text_off,
        exec_text_len,
        exec_offset as u64,
        size_bytes as u64,
    )
    .is_err()
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if verify_npkg_v3_symbol_in_exec_bounds(
        exec_offset as usize,
        size_bytes as usize,
        exec_text_len as usize,
    )
    .is_err()
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let isa_len = decode_nul_padded_utf8_len(&entry[80..80 + NPKG_V3_SYM_ISA_MAX])?;
    if isa_wire_id == NPKG_V3_ISA_RISCV64 {
        if validate_isa_code_slice(
            TargetIsa::Riscv64,
            exec_offset as u64,
            size_bytes as u64,
            exec_text_len,
        )
        .is_err()
        {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
    } else if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
        if validate_isa_code_slice(
            TargetIsa::Aarch64,
            exec_offset as u64,
            size_bytes as u64,
            exec_text_len,
        )
        .is_err()
        {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
    }
    Ok(NpkgV3SymEntry {
        name_len,
        exec_offset,
        size_bytes,
        stack_bound_bytes,
        isa_len,
        isa_wire_id,
    })
}

/// Parses one 256-byte `NPTB` proof-table directory entry geometry and validates its
/// reserved zero word and NUL-padded UTF-8 `target_root`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_g, tr_len)) =>
                    entry@.len() == 256
                        && 0usize < tr_len
                        && tr_len < NPKG_V3_TARGET_ROOT_MAX,
                Err(e) => e == NpkgV3ErrorKind::StructuralInvalid,
            },
    )
)]
pub fn parse_npkg_v3_proof_entry_geom(
    entry: &[u8],
) -> Result<(NpkgV3ProofEntryGeom, usize), NpkgV3ErrorKind> {
    if entry.len() != 256usize {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let nld1_off = match read_u64_le(entry, 160usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let nld1_len = match read_u64_le(entry, 168usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let stack_bound_bytes = match read_u32_le(entry, 176usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let isa_wire_id = match read_u32_le(entry, 180usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let verification_depth = match read_u32_le(entry, 184usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let reserved = match read_u32_le(entry, 188usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if reserved != 0u32 {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let tr_len = decode_nul_padded_utf8_len(&entry[192..256])?;
    Ok((
        NpkgV3ProofEntryGeom {
            nld1_off,
            nld1_len,
            stack_bound_bytes,
            isa_wire_id,
            verification_depth,
        },
        tr_len,
    ))
}

/// Parses the entire `NPTB` proof-table directory into `(out_geom, out_tr_lens)`,
/// proves 1-to-1 bijection with `(sym_stack_bounds, sym_isa_wire_ids)`, and verifies
/// zero-padding across every inter-`NLD1` and trailing gap inside `pt`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(n) =>
                    n > 0usize
                        && n == sym_stack_bounds@.len()
                        && n == sym_isa_wire_ids@.len()
                        && n == final(out_geom)@.len()
                        && n == final(out_tr_lens)@.len()
                        && (forall|k: int| 0 <= k < n as int ==> (
                            #[trigger] final(out_geom)@[k].nld1_len > 0u64
                                && (final(out_geom)@[k].nld1_off as int)
                                    + (final(out_geom)@[k].nld1_len as int) <= pt@.len()
                        ))
                        && (forall|k: int| 0 <= k < n as int ==> (
                            0usize < #[trigger] final(out_tr_lens)@[k]
                                && final(out_tr_lens)@[k] < NPKG_V3_TARGET_ROOT_MAX
                        )),
                Err(_) => true,
            },
    )
)]
pub fn parse_and_verify_npkg_v3_proof_table_dir(
    pt: &[u8],
    sym_stack_bounds: &[u32],
    sym_isa_wire_ids: &[u32],
    out_geom: &mut [NpkgV3ProofEntryGeom],
    out_tr_lens: &mut [usize],
) -> Result<usize, NpkgV3ErrorKind> {
    let n = sym_stack_bounds.len();
    if n == 0usize
        || n != sym_isa_wire_ids.len()
        || n > NPKG_V3_MAX_SYMBOLS as usize
        || n != out_geom.len()
        || n != out_tr_lens.len()
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let ph = match parse_npkg_v3_proof_table_header(pt, n as u32) {
        Ok(h) => h,
        Err(e) => return Err(map_npkg_v3_core_error(e)),
    };
    let hdr_b = NPKG_PROOF_TABLE_HEADER_BYTES as usize;
    let ent_b = NPKG_PROOF_ENTRY_BYTES as usize;
    let pt_len = pt.len();
    let _dir_end_u = ph.dir_end as usize;
    let mut pos: usize = hdr_b;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pt_len == pt@.len(),
            0usize <= i <= n,
            n <= NPKG_V3_MAX_SYMBOLS as usize,
            n == out_geom@.len(),
            n == out_tr_lens@.len(),
            hdr_b == NPKG_PROOF_TABLE_HEADER_BYTES as usize,
            ent_b == NPKG_PROOF_ENTRY_BYTES as usize,
            _dir_end_u as int == ph.dir_end as int,
            _dir_end_u <= pt_len,
            pos as int == (hdr_b as int) + (i as int) * (ent_b as int),
            (_dir_end_u as int) == (hdr_b as int) + (n as int) * (ent_b as int),
            forall|k: int| 0 <= k < i as int ==> (
                0usize < #[trigger] out_tr_lens@[k] && out_tr_lens@[k] < NPKG_V3_TARGET_ROOT_MAX
            ),
        decreases n - i,
    ))]
    while i < n {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((pos as int) + (ent_b as int) <= _dir_end_u as int) by (nonlinear_arith)
                requires
                    0 <= i,
                    i < n,
                    pos as int == (hdr_b as int) + (i as int) * (ent_b as int),
                    _dir_end_u as int == (hdr_b as int) + (n as int) * (ent_b as int),
                    ent_b == 256,
            ;
        }
        let (g, tr_len) = parse_npkg_v3_proof_entry_geom(&pt[pos..pos + ent_b])?;
        out_geom[i] = g;
        out_tr_lens[i] = tr_len;
        pos = pos + ent_b;
        i = i + 1usize;
    }
    if let Err(e) = validate_npkg_v3_proof_bijection(
        pt_len as u64,
        ph.dir_end,
        out_geom,
        sym_stack_bounds,
        sym_isa_wire_ids,
    ) {
        return Err(map_npkg_v3_core_error(e));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_npkg_v3_proof_spans_ordered(pt@.len() as u64, ph.dir_end, out_geom@));
    }
    if let Err(e) = validate_npkg_v3_proof_table_zero_gaps(pt, ph.dir_end, out_geom) {
        return Err(map_npkg_v3_core_error(e));
    }
    Ok(n)
}

/// Extracts and verifies the 5 BLAKE3 digests in a 256-byte `NPTB` proof-table entry
/// against the header's `(contract_id, abi_id)`, observed RX slice digest, and observed
/// embedded `NLD1` blob digest.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_spec_id, art_b3, nld1_b3)) =>
                    entry@.len() == 256
                        && rx_digest@ == art_b3@
                        && nld1_digest@ == nld1_b3@,
                Err(e) =>
                    e == NpkgV3ErrorKind::StructuralInvalid
                        || e == NpkgV3ErrorKind::ArtifactBindingMismatch
                        || e == NpkgV3ErrorKind::ProofTampered,
            },
    )
)]
pub fn verify_npkg_v3_proof_entry_digests(
    entry: &[u8],
    hdr_contract_id: &[u8; 32],
    hdr_abi_id: &[u8; 32],
    rx_digest: &[u8; 32],
    nld1_digest: &[u8; 32],
) -> Result<([u8; 32], [u8; 32], [u8; 32]), NpkgV3ErrorKind> {
    if entry.len() != 256usize {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let spec_id = match read_bytes_32(entry, 0usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let contract_id = match read_bytes_32(entry, 32usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let abi_id = match read_bytes_32(entry, 64usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let artifact_blake3 = match read_bytes_32(entry, 96usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let nld1_blake3 = match read_bytes_32(entry, 128usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if !ct_eq_32(&contract_id, hdr_contract_id)
        || !ct_eq_32(&abi_id, hdr_abi_id)
        || !ct_eq_32(rx_digest, &artifact_blake3)
    {
        return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
    }
    if !ct_eq_32(nld1_digest, &nld1_blake3) {
        return Err(NpkgV3ErrorKind::ProofTampered);
    }
    Ok((spec_id, artifact_blake3, nld1_blake3))
}

/// Computes BLAKE3-256 digests of `rx` and `ns` in pure `#![no_std]` Verus and verifies
/// all 5 digest fields of a 256-byte `NPTB` proof-table entry.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_spec_id, _art_b3, _nld1_b3)) => entry@.len() == 256,
                Err(e) =>
                    e == NpkgV3ErrorKind::StructuralInvalid
                        || e == NpkgV3ErrorKind::ArtifactBindingMismatch
                        || e == NpkgV3ErrorKind::ProofTampered,
            },
    )
)]
pub fn verify_npkg_v3_proof_entry_hashes(
    entry: &[u8],
    hdr_contract_id: &[u8; 32],
    hdr_abi_id: &[u8; 32],
    rx: &[u8],
    ns: &[u8],
) -> Result<([u8; 32], [u8; 32], [u8; 32]), NpkgV3ErrorKind> {
    let rx_dig = blake3_hash_256(rx);
    let ns_dig = blake3_hash_256(ns);
    verify_npkg_v3_proof_entry_digests(entry, hdr_contract_id, hdr_abi_id, &rx_dig, &ns_dig)
}

/// Verifies staged executable code against a `SealPermit`'s exact length and BLAKE3-256
/// digest in pure `#![no_std]` Verus, minting [`VerifiedSealPreconditionWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_seal_witness_exec_len(w) == permit_len
                        && spec_seal_witness_exec_len(w) == staged_code@.len()
                        && spec_seal_witness_digest(w) == *permit_digest,
                Err(e) => e == NpkgV3ErrorKind::Unauthenticated,
            },
    )
)]
pub fn verify_npkg_v3_staged_code_seal_plan(
    host_isa_id: u16,
    slice_isa_id: u16,
    permit_len: usize,
    permit_digest: &[u8; 32],
    staged_code: &[u8],
) -> Result<VerifiedSealPreconditionWitness, NpkgV3ErrorKind> {
    let obs = blake3_hash_256(staged_code);
    let w = match verify_npkg_v3_seal_preconditions(
        host_isa_id,
        slice_isa_id,
        staged_code.len(),
        permit_len,
        MIN_SEAL_PAGE_SIZE,
        *permit_digest,
        obs,
        true,
    ) {
        Ok(w) => w,
        Err(_) => return Err(NpkgV3ErrorKind::Unauthenticated),
    };
    if w.exec_len() != permit_len {
        return Err(NpkgV3ErrorKind::Unauthenticated);
    }
    Ok(w)
}

/// Exact byte-slice equality helper for Verus-verified error code classification.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (a@ == b@),
    )
)]
fn bytes_eq_exact(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            0usize <= i <= a@.len(),
            forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Maps binary-delta kernel replay error codes to canonical `NpkgV3ErrorKind`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn map_delta_replay_error_code(code: &[u8]) -> NpkgV3ErrorKind {
    let e_bind: [u8; 29] = [
        0x45u8, 0x5fu8, 0x44u8, 0x45u8, 0x4cu8, 0x54u8, 0x41u8, 0x5fu8, 0x43u8, 0x4fu8, 0x44u8,
        0x45u8, 0x5fu8, 0x42u8, 0x49u8, 0x4eu8, 0x44u8, 0x49u8, 0x4eu8, 0x47u8, 0x5fu8, 0x4du8,
        0x49u8, 0x53u8, 0x4du8, 0x41u8, 0x54u8, 0x43u8, 0x48u8,
    ];
    let e_nref: [u8; 27] = [
        0x45u8, 0x5fu8, 0x44u8, 0x45u8, 0x4cu8, 0x54u8, 0x41u8, 0x5fu8, 0x43u8, 0x4fu8, 0x44u8,
        0x45u8, 0x5fu8, 0x4eu8, 0x4fu8, 0x54u8, 0x5fu8, 0x52u8, 0x45u8, 0x46u8, 0x45u8, 0x52u8,
        0x45u8, 0x4eu8, 0x43u8, 0x45u8, 0x44u8,
    ];
    let e_mean: [u8; 32] = [
        0x45u8, 0x5fu8, 0x44u8, 0x45u8, 0x4cu8, 0x54u8, 0x41u8, 0x5fu8, 0x4du8, 0x45u8, 0x41u8,
        0x4eu8, 0x49u8, 0x4eu8, 0x47u8, 0x5fu8, 0x43u8, 0x4cu8, 0x4fu8, 0x53u8, 0x55u8, 0x52u8,
        0x45u8, 0x5fu8, 0x4du8, 0x49u8, 0x53u8, 0x4du8, 0x41u8, 0x54u8, 0x43u8, 0x48u8,
    ];
    if bytes_eq_exact(code, &e_bind) {
        NpkgV3ErrorKind::CodeBindingMismatch
    } else if bytes_eq_exact(code, &e_nref) {
        NpkgV3ErrorKind::CodeNotReferenced
    } else if bytes_eq_exact(code, &e_mean) {
        NpkgV3ErrorKind::MeaningClosureMismatch
    } else {
        NpkgV3ErrorKind::ReplayFailed
    }
}

/// Validates one inter-symbol or trailing gap `et[lo..hi]` under ISA-specific NOP/trap/zero rules.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            lo <= hi,
            hi <= et@.len(),
        ensures
            res.is_ok() <==> spec_v3_exec_gap_valid(et@, lo as int, hi as int, isa_wire_id),
            res.is_err() ==> res == Err(NpkgV3ErrorKind::ProofTampered),
    )
)]
pub fn verify_npkg_v3_exec_gap(
    et: &[u8],
    lo: usize,
    hi: usize,
    isa_wire_id: u32,
) -> Result<(), NpkgV3ErrorKind> {
    if check_zero_gap_bytes(et, lo, hi).is_ok() {
        return Ok(());
    }
    if isa_wire_id == NPKG_V3_ISA_X86_AVX512VL
        || isa_wire_id == NPKG_V3_ISA_X86_AVX2
        || isa_wire_id == NPKG_V3_ISA_X86_BASELINE
    {
        let mut k: usize = lo;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lo <= k <= hi <= et@.len(),
                !spec_bytes_all_zero(et@, lo as int, hi as int),
                isa_wire_id == NPKG_V3_ISA_X86_AVX512VL
                    || isa_wire_id == NPKG_V3_ISA_X86_AVX2
                    || isa_wire_id == NPKG_V3_ISA_X86_BASELINE,
                forall|j: int| lo as int <= j < k as int ==> (
                    #[trigger] et@[j] == 0u8 || et@[j] == 0x90u8 || et@[j] == 0xccu8
                ),
            decreases hi - k,
        ))]
        while k < hi {
            let b = et[k];
            if b != 0u8 && b != 0x90u8 && b != 0xccu8 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(lo as int <= k as int && (k as int) < hi as int);
                    assert(et@[k as int] != 0u8 && et@[k as int] != 0x90u8 && et@[k as int] != 0xccu8);
                }
                return Err(NpkgV3ErrorKind::ProofTampered);
            }
            k = k + 1usize;
        }
        return Ok(());
    }
    if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON || isa_wire_id == NPKG_V3_ISA_RISCV64 {
        let len = hi - lo;
        if (lo % 4usize) != 0usize || (len % 4usize) != 0usize {
            return Err(NpkgV3ErrorKind::ProofTampered);
        }
        let n0: u8 = if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
            0x1fu8
        } else {
            0x13u8
        };
        let n1: u8 = if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
            0x20u8
        } else {
            0u8
        };
        let n2: u8 = if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
            0x03u8
        } else {
            0u8
        };
        let n3: u8 = if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
            0xd5u8
        } else {
            0u8
        };
        let mut k: usize = lo;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lo <= k <= hi <= et@.len(),
                (lo as int) % 4 == 0,
                (hi as int - lo as int) % 4 == 0,
                (k as int - lo as int) % 4 == 0,
                !spec_bytes_all_zero(et@, lo as int, hi as int),
                isa_wire_id == NPKG_V3_ISA_AARCH64_NEON || isa_wire_id == NPKG_V3_ISA_RISCV64,
                isa_wire_id == NPKG_V3_ISA_AARCH64_NEON ==> (
                    n0 == 0x1fu8 && n1 == 0x20u8 && n2 == 0x03u8 && n3 == 0xd5u8
                ),
                isa_wire_id == NPKG_V3_ISA_RISCV64 ==> (
                    n0 == 0x13u8 && n1 == 0u8 && n2 == 0u8 && n3 == 0u8
                ),
                forall|j: int| lo as int <= j && j + 4 <= k as int && (j - lo as int) % 4 == 0 ==> (
                    (#[trigger] et@[j] == 0u8
                        && et@[j + 1] == 0u8
                        && et@[j + 2] == 0u8
                        && et@[j + 3] == 0u8)
                        || (et@[j] == n0 && et@[j + 1] == n1 && et@[j + 2] == n2 && et@[j + 3] == n3)
                ),
            decreases hi - k,
        ))]
        while k < hi {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((k as int) + 4 <= hi as int) by (nonlinear_arith)
                    requires
                        lo <= k,
                        k < hi,
                        (hi as int - lo as int) % 4 == 0,
                        (k as int - lo as int) % 4 == 0,
                ;
            }
            let b0 = et[k];
            let b1 = et[k + 1usize];
            let b2 = et[k + 2usize];
            let b3 = et[k + 3usize];
            let is_zero = b0 == 0u8 && b1 == 0u8 && b2 == 0u8 && b3 == 0u8;
            let is_nop = b0 == n0 && b1 == n1 && b2 == n2 && b3 == n3;
            if !is_zero && !is_nop {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(lo as int <= k as int && (k as int) + 4 <= hi as int && ((k as int) - lo as int) % 4 == 0);
                }
                return Err(NpkgV3ErrorKind::ProofTampered);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(forall|j: int|
                    lo as int <= j && j + 4 <= (k as int) + 4 && (j - lo as int) % 4 == 0 ==> (
                        (#[trigger] et@[j] == 0u8
                            && et@[j + 1] == 0u8
                            && et@[j + 2] == 0u8
                            && et@[j + 3] == 0u8)
                            || (et@[j] == n0 && et@[j + 1] == n1 && et@[j + 2] == n2 && et@[j + 3] == n3)
                    )) by {
                    assert forall|j: int|
                        lo as int <= j && j + 4 <= (k as int) + 4 && (j - lo as int) % 4 == 0 implies (
                            (#[trigger] et@[j] == 0u8
                                && et@[j + 1] == 0u8
                                && et@[j + 2] == 0u8
                                && et@[j + 3] == 0u8)
                                || (et@[j] == n0 && et@[j + 1] == n1 && et@[j + 2] == n2 && et@[j + 3] == n3)
                        ) by {
                        if j < k as int {
                            assert(j + 4 <= k as int) by (nonlinear_arith)
                                requires
                                    lo as int <= j,
                                    j < k as int,
                                    (j - lo as int) % 4 == 0,
                                    (k as int - lo as int) % 4 == 0,
                            ;
                        } else {
                            assert(j == k as int);
                        }
                    }
                };
            }
            k = k + 4usize;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(k == hi);
            assert((lo as int) % 4 == 0);
            assert((hi as int - lo as int) % 4 == 0);
            if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
                assert(forall|j: int|
                    lo as int <= j && j + 4 <= hi as int && (j - lo as int) % 4 == 0 ==> (
                        (#[trigger] et@[j] == 0u8
                            && et@[j + 1] == 0u8
                            && et@[j + 2] == 0u8
                            && et@[j + 3] == 0u8)
                            || (et@[j] == 0x1fu8
                                && et@[j + 1] == 0x20u8
                                && et@[j + 2] == 0x03u8
                                && et@[j + 3] == 0xd5u8)
                    ));
                assert(spec_v3_exec_gap_valid(et@, lo as int, hi as int, isa_wire_id));
            } else {
                assert(isa_wire_id == NPKG_V3_ISA_RISCV64);
                assert(forall|j: int|
                    lo as int <= j && j + 4 <= hi as int && (j - lo as int) % 4 == 0 ==> (
                        (#[trigger] et@[j] == 0u8
                            && et@[j + 1] == 0u8
                            && et@[j + 2] == 0u8
                            && et@[j + 3] == 0u8)
                            || (et@[j] == 0x13u8
                                && et@[j + 1] == 0u8
                                && et@[j + 2] == 0u8
                                && et@[j + 3] == 0u8)
                    ));
                assert(spec_v3_exec_gap_valid(et@, lo as int, hi as int, isa_wire_id));
            }
        }
        return Ok(());
    }
    Err(NpkgV3ErrorKind::ProofTampered)
}

/// Verifies sorted non-overlapping symbol exec spans inside `et` and proves every
/// inter-symbol and trailing gap satisfies ISA-specific NOP/trap/zero padding rules
/// (cross-ISA boundaries require strict `0x00` bytes).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                spans@.len() > 0
                    && (forall|k: int| #![trigger spans@[k]] 0 <= k < spans@.len() ==> (
                        spans@[k].exec_off < spans@[k].exec_end
                            && spans@[k].exec_end <= et@.len()
                            && spec_is_valid_isa_wire_id(spans@[k].isa_wire_id)
                    ))
                    && (forall|a: int, b: int| #![trigger spans@[a], spans@[b]]
                        0 <= a < b < spans@.len() ==> spans@[a].exec_end <= spans@[b].exec_off)
            ),
    )
)]
pub fn verify_npkg_v3_exec_text_gaps(
    et: &[u8],
    spans: &[NpkgV3SymExecSpan],
) -> Result<(), NpkgV3ErrorKind> {
    if spans.len() == 0usize {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut cur: usize = 0usize;
    let mut prev_isa: u32 = 0u32;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spans@.len() > 0,
            0usize <= i <= spans@.len(),
            cur <= et@.len(),
            i == 0usize ==> prev_isa == 0u32,
            i > 0usize ==> (
                cur == spans@[i - 1].exec_end
                    && prev_isa == spans@[i - 1].isa_wire_id
            ),
            forall|k: int| #![trigger spans@[k]] 0 <= k < i as int ==> (
                spans@[k].exec_off < spans@[k].exec_end
                    && spans@[k].exec_end <= et@.len()
                    && spec_is_valid_isa_wire_id(spans@[k].isa_wire_id)
            ),
            forall|a: int, b: int| #![trigger spans@[a], spans@[b]]
                0 <= a < b < i as int ==> spans@[a].exec_end <= spans@[b].exec_off,
        decreases spans@.len() - i,
    ))]
    while i < spans.len() {
        let sp = spans[i];
        if sp.exec_off >= sp.exec_end
            || sp.exec_end > et.len()
            || sp.isa_wire_id < NPKG_V3_ISA_X86_AVX512VL
            || sp.isa_wire_id > NPKG_V3_ISA_RISCV64
            || sp.exec_off < cur
        {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let gap_isa = if i > 0usize && prev_isa != sp.isa_wire_id {
            NPKG_V3_ISA_WASM32
        } else {
            sp.isa_wire_id
        };
        verify_npkg_v3_exec_gap(et, cur, sp.exec_off, gap_isa)?;
        cur = sp.exec_end;
        prev_isa = sp.isa_wire_id;
        i = i + 1usize;
    }
    verify_npkg_v3_exec_gap(et, cur, et.len(), prev_isa)?;
    Ok(())
}

/// Verus-verified ELF64 `ET_EXEC`/`ET_DYN` carrier validator for `.npkg` v3 slices.
///
/// Validates ELF64 header for the ISA, entry alignment, static-PVH or dynamic-carrier
/// geometry, forbids `PT_INTERP`/`PT_TLS`/exec `PT_GNU_STACK`/W+X `PT_LOAD`, checks
/// `PT_DYNAMIC` mapped-byte equality & 7-tag closed allowlist + `DT_NULL` termination,
/// and returns the unique `PF_X` `PT_LOAD` file span `[off, off + len)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(span) =>
                    span.len > 0usize
                        && (span.off as int) + (span.len as int) <= eb@.len(),
                Err(e) => e == NpkgV3ErrorKind::StructuralInvalid,
            },
    )
)]
pub fn verify_npkg_v3_elf64_carrier(
    eb: &[u8],
    is_exec: bool,
    isa_wire_id: u32,
) -> Result<NpkgV3SectionSpan, NpkgV3ErrorKind> {
    let ti = if isa_wire_id == NPKG_V3_ISA_X86_AVX512VL
        || isa_wire_id == NPKG_V3_ISA_X86_AVX2
        || isa_wire_id == NPKG_V3_ISA_X86_BASELINE
    {
        TargetIsa::X86_64
    } else if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
        TargetIsa::Aarch64
    } else if isa_wire_id == NPKG_V3_ISA_RISCV64 {
        TargetIsa::Riscv64
    } else {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    };

    let hdr = match parse_elf64_header_for_isa(eb, ti) {
        Ok(h) => h,
        Err(_) => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let expected_type = if is_exec { ET_EXEC } else { ET_DYN };
    if hdr.e_type != expected_type || hdr.e_phnum == 0u16 {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if validate_isa_entry_point(ti, hdr.e_entry).is_err() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if is_exec && validate_static_pvh_phdr_and_shdr(eb, &hdr).is_err() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if hdr.e_phoff > usize::MAX as u64 {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let phoff = hdr.e_phoff as usize;
    let phnum = hdr.e_phnum as usize;

    let empty_seg = PtLoadEntry {
        p_flags: 0u32,
        p_offset: 0u64,
        p_vaddr: 0u64,
        p_paddr: 0u64,
        p_filesz: 0u64,
        p_memsz: 0u64,
    };
    let mut loads = [empty_seg; 64];
    let mut load_count: usize = 0usize;
    let mut has_dyn: bool = false;
    let mut dyn_off: u64 = 0u64;
    let mut dyn_vaddr: u64 = 0u64;
    let mut dyn_sz: u64 = 0u64;
    let mut entry_ok: bool = false;
    let mut i: usize = 0usize;

    let eb_len = eb.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            eb_len == eb@.len(),
            0usize <= i <= phnum,
            load_count <= NPKG_V3_MAX_ELF_PT_LOADS,
        decreases phnum - i,
    ))]
    while i < phnum {
        let ph_delta = match i.checked_mul(ELF64_PHENTSIZE as usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let base = match phoff.checked_add(ph_delta) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let ph_end = match base.checked_add(ELF64_PHENTSIZE as usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if ph_end > eb_len {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let pt = match read_u32_le(eb, base) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let pf = match read_u32_le(eb, base + 4usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if pt == PT_INTERP || pt == PT_TLS || (pt == PT_GNU_STACK && (pf & PF_X) != 0u32) {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        if pt == PT_DYNAMIC || pt == PT_LOAD {
            let p_offset = match read_u64_le(eb, base + 8usize) {
                Some(v) => v,
                None => return Err(NpkgV3ErrorKind::StructuralInvalid),
            };
            let p_vaddr = match read_u64_le(eb, base + 16usize) {
                Some(v) => v,
                None => return Err(NpkgV3ErrorKind::StructuralInvalid),
            };
            let p_paddr = match read_u64_le(eb, base + 24usize) {
                Some(v) => v,
                None => return Err(NpkgV3ErrorKind::StructuralInvalid),
            };
            let p_filesz = match read_u64_le(eb, base + 32usize) {
                Some(v) => v,
                None => return Err(NpkgV3ErrorKind::StructuralInvalid),
            };
            let p_memsz = match read_u64_le(eb, base + 40usize) {
                Some(v) => v,
                None => return Err(NpkgV3ErrorKind::StructuralInvalid),
            };
            if pt == PT_DYNAMIC {
                if is_exec
                    || has_dyn
                    || p_filesz != p_memsz
                    || p_filesz == 0u64
                    || (p_filesz % 16u64) != 0u64
                {
                    return Err(NpkgV3ErrorKind::StructuralInvalid);
                }
                has_dyn = true;
                dyn_off = p_offset;
                dyn_vaddr = p_vaddr;
                dyn_sz = p_filesz;
            } else {
                if (pf & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(NpkgV3ErrorKind::StructuralInvalid);
                }
                let seg_end = match p_vaddr.checked_add(p_filesz) {
                    Some(v) => v,
                    None => return Err(NpkgV3ErrorKind::StructuralInvalid),
                };
                if hdr.e_entry != 0u64
                    && (pf & PF_X) != 0u32
                    && hdr.e_entry >= p_vaddr
                    && hdr.e_entry < seg_end
                {
                    entry_ok = true;
                }
                if load_count >= NPKG_V3_MAX_ELF_PT_LOADS {
                    return Err(NpkgV3ErrorKind::StructuralInvalid);
                }
                loads[load_count] = PtLoadEntry {
                    p_flags: pf,
                    p_offset,
                    p_vaddr,
                    p_paddr,
                    p_filesz,
                    p_memsz,
                };
                load_count = load_count + 1usize;
            }
        }
        i = i + 1usize;
    }

    if load_count == 0usize {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }

    // Insertion-sort `loads[0..load_count]` by `p_vaddr`.
    let mut si: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1usize <= load_count <= NPKG_V3_MAX_ELF_PT_LOADS,
            1usize <= si <= load_count,
        decreases load_count - si,
    ))]
    while si < load_count {
        let key = loads[si];
        let mut sj: usize = si;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1usize <= load_count <= NPKG_V3_MAX_ELF_PT_LOADS,
                1usize <= si < load_count,
                0usize <= sj <= si,
            decreases sj,
        ))]
        while sj > 0usize && loads[sj - 1usize].p_vaddr > key.p_vaddr {
            loads[sj] = loads[sj - 1usize];
            sj = sj - 1usize;
        }
        loads[sj] = key;
        si = si + 1usize;
    }

    let ls = &loads[0..load_count];
    if validate_pt_load_geometry(ls, eb.len() as u64).is_err() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if is_exec {
        if validate_pvh_physical_placement(ls).is_err() {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
    } else if validate_dynamic_carrier_header_and_pt_loads(&hdr, ls).is_err() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if hdr.e_entry != 0u64 && !entry_ok {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }

    if has_dyn {
        let ds_span = validate_section_span(dyn_off, dyn_sz, 0usize, eb.len())?;
        let seg_idx = match find_containing_pt_load(ls, dyn_vaddr, dyn_sz, 0u32, PF_X) {
            Ok(idx) => idx,
            Err(_) => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let seg = ls[seg_idx];
        let rel = dyn_vaddr - seg.p_vaddr;
        let rel_end = match rel.checked_add(dyn_sz) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if rel_end > seg.p_filesz {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let mapped_off_u64 = match seg.p_offset.checked_add(rel) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let mapped_span = validate_section_span(mapped_off_u64, dyn_sz, 0usize, eb_len)?;
        let mut bi: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                eb_len == eb@.len(),
                0usize <= bi <= ds_span.len,
                ds_span.len == mapped_span.len,
                (ds_span.off as int) + (ds_span.len as int) <= eb_len as int,
                (mapped_span.off as int) + (mapped_span.len as int) <= eb_len as int,
            decreases ds_span.len - bi,
        ))]
        while bi < ds_span.len {
            if eb[ds_span.off + bi] != eb[mapped_span.off + bi] {
                return Err(NpkgV3ErrorKind::StructuralInvalid);
            }
            bi = bi + 1usize;
        }

        let mut nul_found: bool = false;
        let mut dpos: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                eb_len == eb@.len(),
                0usize <= dpos <= ds_span.len,
                (ds_span.off as int) + (ds_span.len as int) <= eb_len as int,
            decreases ds_span.len - dpos,
        ))]
        while ds_span.len - dpos >= 16usize {
            let dt_u64 = match read_u64_le(eb, ds_span.off + dpos) {
                Some(v) => v,
                None => return Err(NpkgV3ErrorKind::StructuralInvalid),
            };
            let val = match read_u64_le(eb, ds_span.off + dpos + 8usize) {
                Some(v) => v,
                None => return Err(NpkgV3ErrorKind::StructuralInvalid),
            };
            if dt_u64 == 0u64 {
                nul_found = true;
                break;
            }
            let allowed = dt_u64 == 4u64
                || dt_u64 == 5u64
                || dt_u64 == 6u64
                || dt_u64 == 10u64
                || dt_u64 == 14u64
                || dt_u64 == 0x6fff_fef5u64
                || (dt_u64 == 11u64 && val == 24u64);
            if !allowed {
                return Err(NpkgV3ErrorKind::StructuralInvalid);
            }
            dpos = dpos + 16usize;
        }
        if !nul_found {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
    }

    let mut exec_count: usize = 0usize;
    let mut exec_idx: usize = 0usize;
    let mut ei: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ls@.len() == load_count,
            load_count <= NPKG_V3_MAX_ELF_PT_LOADS,
            0usize <= ei <= load_count,
            exec_count <= ei,
            exec_count > 0usize ==> exec_idx < load_count,
        decreases load_count - ei,
    ))]
    while ei < load_count {
        if (ls[ei].p_flags & PF_X) != 0u32 {
            exec_count = exec_count + 1usize;
            exec_idx = ei;
        }
        ei = ei + 1usize;
    }
    if exec_count != 1usize {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let ex = ls[exec_idx];
    if ex.p_filesz != ex.p_memsz || ex.p_filesz == 0u64 {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    validate_section_span(ex.p_offset, ex.p_filesz, 0usize, eb.len())
}

/// Parses and validates an `NDEP\x01\x00\x00\x00` dependency table into `out`:
/// enforces exact length, non-zero digests, and pairwise unique `(dep_artifact_blake3, dep_abi_id)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(n) =>
                    spec_ndep_magic_ok(dep_bytes@)
                        && n <= NPKG_MAX_DEPS as usize
                        && n <= final(out)@.len()
                        && (NPKG_DEP_TABLE_HEADER_BYTES as int)
                            + (n as int) * (NPKG_DEP_RECORD_BYTES as int)
                            == dep_bytes@.len()
                        && (forall|k: int| #![trigger final(out)@[k]] 0 <= k < n as int ==> (
                            spec_digest_nonzero(final(out)@[k].dep_artifact_blake3)
                                && spec_digest_nonzero(final(out)@[k].dep_abi_id)
                        ))
                        && (forall|a: int, b: int| #![trigger final(out)@[a], final(out)@[b]]
                            0 <= a < b < n as int ==> (
                                final(out)@[a].dep_artifact_blake3@
                                    != final(out)@[b].dep_artifact_blake3@
                                    || final(out)@[a].dep_abi_id@ != final(out)@[b].dep_abi_id@
                            )),
                Err(e) => e == NpkgV3ErrorKind::StructuralInvalid,
            },
    )
)]
pub fn parse_npkg_v3_dep_table(
    dep_bytes: &[u8],
    out: &mut [NpkgV3DepEntry],
) -> Result<usize, NpkgV3ErrorKind> {
    let hdr = match parse_npkg_v3_dep_table_header(dep_bytes) {
        Ok(h) => h,
        Err(_) => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let count = hdr.dep_count as usize;
    if count > out.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= count,
            count <= NPKG_MAX_DEPS as usize,
            count <= out@.len(),
            (NPKG_DEP_TABLE_HEADER_BYTES as int)
                + (count as int) * (NPKG_DEP_RECORD_BYTES as int)
                == dep_bytes@.len(),
            forall|k: int| #![trigger out@[k]] 0 <= k < i as int ==> (
                spec_digest_nonzero(out@[k].dep_artifact_blake3)
                    && spec_digest_nonzero(out@[k].dep_abi_id)
            ),
            forall|a: int, b: int| #![trigger out@[a], out@[b]]
                0 <= a < b < i as int ==> (
                    out@[a].dep_artifact_blake3@ != out@[b].dep_artifact_blake3@
                        || out@[a].dep_abi_id@ != out@[b].dep_abi_id@
                ),
        decreases count - i,
    ))]
    while i < count {
        let base = (NPKG_DEP_TABLE_HEADER_BYTES as usize) + i * (NPKG_DEP_RECORD_BYTES as usize);
        let art = match read_bytes_32(dep_bytes, base) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let abi = match read_bytes_32(dep_bytes, base + 32usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if !is_nonzero_digest_32(&art) || !is_nonzero_digest_32(&abi) {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= j <= i,
                i < count,
                count <= out@.len(),
                forall|k: int| #![trigger out@[k]] 0 <= k < j as int ==> (
                    out@[k].dep_artifact_blake3@ != art@ || out@[k].dep_abi_id@ != abi@
                ),
            decreases i - j,
        ))]
        while j < i {
            if ct_eq_32(&out[j].dep_artifact_blake3, &art) && ct_eq_32(&out[j].dep_abi_id, &abi) {
                return Err(NpkgV3ErrorKind::StructuralInvalid);
            }
            j = j + 1usize;
        }
        out[i] = NpkgV3DepEntry {
            dep_artifact_blake3: art,
            dep_abi_id: abi,
        };
        i = i + 1usize;
    }
    Ok(count)
}

/// Parses and validates an `NARC\x01\x00\x00\x00` multi-arch executable directory:
/// proves exact magic, bounded arch count (`1..=16`), zero reserved fields, valid ISA
/// wire IDs, pairwise distinct architectures, non-overlapping 8-byte-aligned sorted
/// exec slices inside `[dir_end, buf.len())`, and zero-padding inter-slice & trailing gaps.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((count, dir_end)) =>
                    spec_narc_magic_ok(buf@)
                        && 1usize <= count <= NARC_MAX_ARCHES as usize
                        && count <= final(out)@.len()
                        && dir_end == NARC_HEADER_BYTES + count * NARC_ENTRY_BYTES
                        && dir_end <= buf@.len()
                        && (forall|k: int| #![trigger final(out)@[k]] 0 <= k < count as int ==> (
                            spec_is_valid_isa_wire_id(final(out)@[k].isa_wire_id)
                                && final(out)@[k].len > 0u64
                                && (final(out)@[k].offset % NPKG_PROOF_ALIGN_8) == 0u64
                                && final(out)@[k].offset >= dir_end as u64
                                && (final(out)@[k].offset as int) + (final(out)@[k].len as int)
                                    <= buf@.len()
                        ))
                        && (forall|a: int, b: int| #![trigger final(out)@[a], final(out)@[b]]
                            0 <= a < b < count as int ==> (
                                final(out)@[a].isa_wire_id != final(out)@[b].isa_wire_id
                                    && (final(out)@[a].offset as int) + (final(out)@[a].len as int)
                                        <= final(out)@[b].offset as int
                            )),
                Err(e) =>
                    e == NpkgV3ErrorKind::StructuralInvalid
                        || e == NpkgV3ErrorKind::ProofTampered,
            },
    )
)]
pub fn parse_narc_exec_dir(
    buf: &[u8],
    out: &mut [NarcExecArchEntry],
) -> Result<(usize, usize), NpkgV3ErrorKind> {
    if buf.len() < NARC_HEADER_BYTES {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if buf[0] != 0x4eu8
        || buf[1] != 0x41u8
        || buf[2] != 0x52u8
        || buf[3] != 0x43u8
        || buf[4] != 1u8
        || buf[5] != 0u8
        || buf[6] != 0u8
        || buf[7] != 0u8
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let arch_count = match read_u32_le(buf, 8usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let reserved = match read_u32_le(buf, 12usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if reserved != 0u32 || arch_count == 0u32 || arch_count > NARC_MAX_ARCHES {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let count = arch_count as usize;
    if count > out.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let dir_end = NARC_HEADER_BYTES + count * NARC_ENTRY_BYTES;
    if dir_end > buf.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut cur: usize = dir_end;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_narc_magic_ok(buf@),
            1usize <= count <= NARC_MAX_ARCHES as usize,
            count <= out@.len(),
            dir_end == NARC_HEADER_BYTES + count * NARC_ENTRY_BYTES,
            dir_end <= cur <= buf@.len(),
            0usize <= i <= count,
            i > 0usize ==> cur as int == (out@[i - 1].offset as int) + (out@[i - 1].len as int),
            forall|k: int| #![trigger out@[k]] 0 <= k < i as int ==> (
                spec_is_valid_isa_wire_id(out@[k].isa_wire_id)
                    && out@[k].len > 0u64
                    && (out@[k].offset % NPKG_PROOF_ALIGN_8) == 0u64
                    && out@[k].offset >= dir_end as u64
                    && (out@[k].offset as int) + (out@[k].len as int) <= buf@.len()
            ),
            forall|a: int, b: int| #![trigger out@[a], out@[b]]
                0 <= a < b < i as int ==> (
                    out@[a].isa_wire_id != out@[b].isa_wire_id
                        && (out@[a].offset as int) + (out@[a].len as int) <= out@[b].offset as int
                ),
        decreases count - i,
    ))]
    while i < count {
        let base = NARC_HEADER_BYTES + i * NARC_ENTRY_BYTES;
        let isa_wire_id = match read_u32_le(buf, base) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let entry_flags = match read_u32_le(buf, base + 4usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let offset = match read_u64_le(buf, base + 8usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let len = match read_u64_le(buf, base + 16usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let entry_res = match read_u64_le(buf, base + 24usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let artifact_blake3 = match read_bytes_32(buf, base + 32usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if entry_flags != 0u32
            || entry_res != 0u64
            || isa_wire_id < NPKG_V3_ISA_X86_AVX512VL
            || isa_wire_id > NPKG_V3_ISA_RISCV64
            || len == 0u64
            || (offset % NPKG_PROOF_ALIGN_8) != 0u64
            || offset > usize::MAX as u64
            || len > usize::MAX as u64
        {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let off_u = offset as usize;
        let len_u = len as usize;
        if off_u < cur {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let end_u = match off_u.checked_add(len_u) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if end_u > buf.len() {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= j <= i,
                i < count,
                count <= out@.len(),
                forall|k: int| #![trigger out@[k]] 0 <= k < j as int ==>
                    out@[k].isa_wire_id != isa_wire_id,
            decreases i - j,
        ))]
        while j < i {
            if out[j].isa_wire_id == isa_wire_id {
                return Err(NpkgV3ErrorKind::StructuralInvalid);
            }
            j = j + 1usize;
        }
        check_zero_gap_bytes(buf, cur, off_u)?;
        out[i] = NarcExecArchEntry {
            isa_wire_id,
            offset,
            len,
            artifact_blake3,
        };
        cur = end_u;
        i = i + 1usize;
    }
    check_zero_gap_bytes(buf, cur, buf.len())?;
    Ok((count, dir_end))
}

/// Verifies a fat-ISA slice's `[lo, lo + bound_len)` bounding box inside `exec_text`:
/// finds the exact `[lo, hi)` envelope across all symbols with `isa_wire_id`, enforces
/// `lo + bound_len >= hi && lo + bound_len <= et_len`, and proves ZERO symbols of any
/// other ISA overlap `[lo, lo + bound_len)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(span) =>
                    span.len == bound_len
                        && (span.off as int) + (span.len as int) <= et_len as int
                        && (forall|k: int| #![trigger sym_spans@[k]] 0 <= k < sym_spans@.len() ==> (
                            sym_spans@[k].isa_wire_id != isa_wire_id ==> (
                                sym_spans@[k].exec_off >= span.off + span.len
                                    || sym_spans@[k].exec_end <= span.off
                            )
                        )),
                Err(e) => e == NpkgV3ErrorKind::ArtifactBindingMismatch,
            },
    )
)]
pub fn verify_npkg_v3_nfat_slice_span(
    isa_wire_id: u32,
    bound_len: usize,
    et_len: usize,
    sym_spans: &[NpkgV3SymExecSpan],
) -> Result<NpkgV3SectionSpan, NpkgV3ErrorKind> {
    let mut found: bool = false;
    let mut lo: usize = 0usize;
    let mut hi: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= sym_spans@.len(),
            found ==> lo <= hi,
        decreases sym_spans@.len() - i,
    ))]
    while i < sym_spans.len() {
        let sp = sym_spans[i];
        if sp.isa_wire_id == isa_wire_id {
            if !found {
                lo = sp.exec_off;
                hi = if sp.exec_end >= sp.exec_off {
                    sp.exec_end
                } else {
                    sp.exec_off
                };
                found = true;
            } else {
                if sp.exec_off < lo {
                    lo = sp.exec_off;
                }
                if sp.exec_end > hi {
                    hi = sp.exec_end;
                }
            }
        }
        i = i + 1usize;
    }
    if !found {
        return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
    }
    let end = match lo.checked_add(bound_len) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::ArtifactBindingMismatch),
    };
    if end < hi || end > et_len {
        return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= j <= sym_spans@.len(),
            end == lo + bound_len,
            end <= et_len,
            forall|k: int| #![trigger sym_spans@[k]] 0 <= k < j as int ==> (
                sym_spans@[k].isa_wire_id != isa_wire_id ==> (
                    sym_spans@[k].exec_off >= end || sym_spans@[k].exec_end <= lo
                )
            ),
        decreases sym_spans@.len() - j,
    ))]
    while j < sym_spans.len() {
        let sp = sym_spans[j];
        if sp.isa_wire_id != isa_wire_id && sp.exec_off < end && sp.exec_end > lo {
            return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
        }
        j = j + 1usize;
    }
    Ok(NpkgV3SectionSpan {
        off: lo,
        len: bound_len,
    })
}

/// Verifies symbol-table bounds, `NDEP` count ceiling, pairwise unique architecture slices,
/// full symbol-ISA coverage by `arch_isas` (when non-empty), and `exec_text` gap cleanliness,
/// minting the non-forgeable [`VerifiedNpkgV3SymtabDepWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    sym_spans@.len() > 0
                        && sym_spans@.len() <= NPKG_V3_MAX_SYMBOLS as int
                        && dep_count <= NPKG_MAX_DEPS as usize
                        && sym_names_unique
                        && spec_u32_seq_pairwise_distinct(arch_isas@)
                        && spec_sym_witness_count(w) == sym_spans@.len()
                        && spec_sym_witness_dep_count(w) == dep_count
                        && spec_sym_witness_arch_count(w) == arch_isas@.len()
                        && spec_sym_witness_exec_len(w) == et@.len()
                        && spec_sym_witness_in_bounds(w)
                        && spec_sym_witness_no_dup_syms(w)
                        && spec_sym_witness_no_dup_arches(w)
                        && spec_sym_witness_gaps_clean(w),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_symtab_dep_and_arch_dir(
    et: &[u8],
    sym_spans: &[NpkgV3SymExecSpan],
    dep_count: usize,
    arch_isas: &[u32],
    sym_names_unique: bool,
) -> Result<VerifiedNpkgV3SymtabDepWitness, NpkgV3ErrorKind> {
    if sym_spans.len() == 0usize
        || sym_spans.len() > NPKG_V3_MAX_SYMBOLS as usize
        || dep_count > NPKG_MAX_DEPS as usize
        || arch_isas.len() > NARC_MAX_ARCHES as usize
        || !sym_names_unique
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut a: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= a <= arch_isas@.len(),
            forall|k: int| 0 <= k < a as int ==> spec_is_valid_isa_wire_id(#[trigger] arch_isas@[k]),
            forall|x: int, y: int| #![trigger arch_isas@[x], arch_isas@[y]]
                0 <= x < y < a as int ==> arch_isas@[x] != arch_isas@[y],
        decreases arch_isas@.len() - a,
    ))]
    while a < arch_isas.len() {
        let cur = arch_isas[a];
        if cur < NPKG_V3_ISA_X86_AVX512VL || cur > NPKG_V3_ISA_RISCV64 {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let mut b: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= b <= a < arch_isas@.len(),
                forall|x: int| 0 <= x < b as int ==> arch_isas@[x] != cur,
            decreases a - b,
        ))]
        while b < a {
            if arch_isas[b] == cur {
                return Err(NpkgV3ErrorKind::StructuralInvalid);
            }
            b = b + 1usize;
        }
        a = a + 1usize;
    }

    verify_npkg_v3_exec_text_gaps(et, sym_spans)?;

    if arch_isas.len() > 0usize {
        let mut si: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= si <= sym_spans@.len(),
            decreases sym_spans@.len() - si,
        ))]
        while si < sym_spans.len() {
            let need = sym_spans[si].isa_wire_id;
            let mut ai: usize = 0usize;
            let mut matched: bool = false;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0usize <= ai <= arch_isas@.len(),
                decreases arch_isas@.len() - ai,
            ))]
            while ai < arch_isas.len() {
                if arch_isas[ai] == need {
                    matched = true;
                    break;
                }
                ai = ai + 1usize;
            }
            if !matched {
                return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
            }
            si = si + 1usize;
        }
    }

    Ok(VerifiedNpkgV3SymtabDepWitness {
        symbol_count: sym_spans.len(),
        dep_count,
        arch_slice_count: arch_isas.len(),
        exec_text_len: et.len(),
        all_symbols_in_bounds: true,
        no_duplicate_symbols: true,
        no_duplicate_arches: true,
        exec_gaps_clean: true,
    })
}

/// Verus-verified dev-CI key custody firewall (`ProductionRelease` forbids dev-CI keys).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (custody == ReleaseKeyCustodyProfile::ProductionRelease ==> !is_dev_ci_key),
            res.is_err() ==> res == Err(NpkgV3ErrorKind::DevKeyForbidden),
    )
)]
pub fn verify_npkg_v3_custody(
    custody: ReleaseKeyCustodyProfile,
    is_dev_ci_key: bool,
) -> Result<(), NpkgV3ErrorKind> {
    if matches!(custody, ReleaseKeyCustodyProfile::ProductionRelease) && is_dev_ci_key {
        return Err(NpkgV3ErrorKind::DevKeyForbidden);
    }
    Ok(())
}

/// Verus-verified default spec-verified release admission mode check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> mode == ReleaseAdmissionMode::AllowUnreplayedAuthOnly,
            res.is_err() ==> res == Err(NpkgV3ErrorKind::UnreplayedForbiddenByDefault),
    )
)]
pub fn verify_default_spec_verified_mode(
    mode: ReleaseAdmissionMode,
) -> Result<(), NpkgV3ErrorKind> {
    if !matches!(mode, ReleaseAdmissionMode::AllowUnreplayedAuthOnly) {
        return Err(NpkgV3ErrorKind::UnreplayedForbiddenByDefault);
    }
    Ok(())
}

/// Verus-verified optional keyless BLAKE3 pin checker (`spec_id`, `exec_text`, `artifact`).
/// Returns `Ok(true)` iff both `exec_text` and `artifact` pins were provided and matched.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(keyless_pin) =>
                    keyless_pin == (exp_exec.is_some() && exp_art.is_some())
                        && match exp_spec { Some(s) => actual_spec@ == s@, None => true }
                        && match exp_exec { Some(e) => actual_exec@ == e@, None => true }
                        && match exp_art { Some(a) => actual_art@ == a@, None => true },
                Err(NpkgV3ErrorKind::SpecIdMismatch) =>
                    match exp_spec { Some(s) => actual_spec@ != s@, None => false },
                Err(NpkgV3ErrorKind::ArtifactBindingMismatch) =>
                    (match exp_exec { Some(e) => actual_exec@ != e@, None => false })
                        || (match exp_art { Some(a) => actual_art@ != a@, None => false }),
                Err(_) => false,
            },
    )
)]
pub fn verify_npkg_v3_auth_pins(
    actual_spec: &[u8; 32],
    actual_exec: &[u8; 32],
    actual_art: &[u8; 32],
    exp_spec: Option<&[u8; 32]>,
    exp_exec: Option<&[u8; 32]>,
    exp_art: Option<&[u8; 32]>,
) -> Result<bool, NpkgV3ErrorKind> {
    if let Some(sp) = exp_spec {
        if !ct_eq_32(actual_spec, sp) {
            return Err(NpkgV3ErrorKind::SpecIdMismatch);
        }
    }
    if let Some(ex) = exp_exec {
        if !ct_eq_32(actual_exec, ex) {
            return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
        }
    }
    if let Some(ar) = exp_art {
        if !ct_eq_32(actual_art, ar) {
            return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
        }
    }
    Ok(exp_exec.is_some() && exp_art.is_some())
}

/// Verus-verified per-symbol replay receipt completeness check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                (!has_binding || has_meaning_closure)
                    && delta_checked_decls > 0usize
                    && delta_checked_theorems > 0usize
            ),
            res == Err(NpkgV3ErrorKind::CodeBindingMismatch) ==> (has_binding && !has_meaning_closure),
            res == Err(NpkgV3ErrorKind::MissingEmbeddedNld1) ==> (
                (!has_binding || has_meaning_closure)
                    && (delta_checked_decls == 0usize || delta_checked_theorems == 0usize)
            ),
    )
)]
pub fn verify_npkg_v3_replay_receipt_counts(
    has_binding: bool,
    has_meaning_closure: bool,
    delta_checked_decls: usize,
    delta_checked_theorems: usize,
) -> Result<(), NpkgV3ErrorKind> {
    if has_binding && !has_meaning_closure {
        return Err(NpkgV3ErrorKind::CodeBindingMismatch);
    }
    if delta_checked_decls == 0usize || delta_checked_theorems == 0usize {
        return Err(NpkgV3ErrorKind::MissingEmbeddedNld1);
    }
    Ok(())
}

/// Verus-verified `SealPermitProvenance` check for W^X RX slot sealing.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (permit_prov == SealPermitProvenance::Admitted || permit_prov == allowed_prov),
    )
)]
pub const fn verify_seal_permit_provenance(
    permit_prov: SealPermitProvenance,
    allowed_prov: SealPermitProvenance,
) -> bool {
    matches!(permit_prov, SealPermitProvenance::Admitted)
        || match (permit_prov, allowed_prov) {
            (SealPermitProvenance::CodeBoundOnly, SealPermitProvenance::CodeBoundOnly) => true,
            (
                SealPermitProvenance::IntegrityBindingOnly,
                SealPermitProvenance::IntegrityBindingOnly,
            ) => true,
            (SealPermitProvenance::Admitted, _) => true,
            (SealPermitProvenance::CodeBoundOnly, SealPermitProvenance::Admitted)
            | (SealPermitProvenance::CodeBoundOnly, SealPermitProvenance::IntegrityBindingOnly)
            | (SealPermitProvenance::IntegrityBindingOnly, SealPermitProvenance::Admitted)
            | (SealPermitProvenance::IntegrityBindingOnly, SealPermitProvenance::CodeBoundOnly) => {
                false
            }
        }
}

/// Maps a canonical `.npkg` ISA profile wire ID to its native execution architecture ID.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_arch_id_of_isa_wire(isa_wire_id),
            (isa_wire_id == NPKG_V3_ISA_X86_AVX512VL
                || isa_wire_id == NPKG_V3_ISA_X86_AVX2
                || isa_wire_id == NPKG_V3_ISA_X86_BASELINE)
                <==> (res == Some(NPKG_V3_ARCH_X86_64)),
            (isa_wire_id == NPKG_V3_ISA_AARCH64_NEON) <==> (res == Some(NPKG_V3_ARCH_AARCH64)),
            (isa_wire_id == NPKG_V3_ISA_RISCV64) <==> (res == Some(NPKG_V3_ARCH_RISCV64)),
            (isa_wire_id == NPKG_V3_ISA_WASM32) ==> res.is_none(),
    )
)]
pub const fn npkg_v3_arch_id_of_isa_wire(isa_wire_id: u32) -> Option<u8> {
    if isa_wire_id == NPKG_V3_ISA_X86_AVX512VL
        || isa_wire_id == NPKG_V3_ISA_X86_AVX2
        || isa_wire_id == NPKG_V3_ISA_X86_BASELINE
    {
        Some(NPKG_V3_ARCH_X86_64)
    } else if isa_wire_id == NPKG_V3_ISA_AARCH64_NEON {
        Some(NPKG_V3_ARCH_AARCH64)
    } else if isa_wire_id == NPKG_V3_ISA_RISCV64 {
        Some(NPKG_V3_ARCH_RISCV64)
    } else {
        None
    }
}

/// Returns the ELF64 `e_machine` value and trap-fill byte for an architecture ID.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            arch_id == NPKG_V3_ARCH_X86_64 ==> (res.0 == EM_X86_64 && res.1 == 0xccu8),
            arch_id == NPKG_V3_ARCH_AARCH64 ==> (res.0 == EM_AARCH64 && res.1 == 0u8),
            arch_id == NPKG_V3_ARCH_RISCV64 ==> (res.0 == EM_RISCV && res.1 == 0u8),
    )
)]
pub const fn npkg_v3_arch_machine_and_trap(arch_id: u8) -> (u16, u8) {
    if arch_id == NPKG_V3_ARCH_X86_64 {
        (EM_X86_64, 0xccu8)
    } else if arch_id == NPKG_V3_ARCH_AARCH64 {
        (EM_AARCH64, 0u8)
    } else {
        (EM_RISCV, 0u8)
    }
}

/// Evaluates whether a symbol table contains at least one symbol for `target_arch_id`,
/// and whether ALL symbols match `target_arch_id`.
/// Returns `Ok(true)` iff all symbols match (caller can borrow `et` directly),
/// `Ok(false)` iff at least one matches and caller should construct a trap-filled image,
/// or `Err(ExecArchAbsent)` iff zero symbols match `target_arch_id`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_err() ==> res == Err(NpkgV3ErrorKind::ExecArchAbsent),
            match res {
                Ok(all_match) =>
                    (exists|k: int| 0 <= k < spans@.len()
                        && spec_arch_id_of_isa_wire(#[trigger] spans@[k].isa_wire_id)
                            == Some(target_arch_id))
                        && (all_match ==> (forall|k: int| 0 <= k < spans@.len() ==>
                            spec_arch_id_of_isa_wire(#[trigger] spans@[k].isa_wire_id)
                                == Some(target_arch_id))),
                Err(_) => true,
            },
    )
)]
pub fn check_npkg_v3_arch_presence(
    spans: &[NpkgV3SymExecSpan],
    target_arch_id: u8,
) -> Result<bool, NpkgV3ErrorKind> {
    let mut any_match: bool = false;
    let mut all_match: bool = true;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= spans@.len(),
            any_match ==> (exists|k: int| 0 <= k < i as int
                && spec_arch_id_of_isa_wire(#[trigger] spans@[k].isa_wire_id)
                    == Some(target_arch_id)),
            all_match ==> (forall|k: int| 0 <= k < i as int ==>
                spec_arch_id_of_isa_wire(#[trigger] spans@[k].isa_wire_id)
                    == Some(target_arch_id)),
        decreases spans@.len() - i,
    ))]
    while i < spans.len() {
        let m = match npkg_v3_arch_id_of_isa_wire(spans[i].isa_wire_id) {
            Some(aid) => aid == target_arch_id,
            None => false,
        };
        if m {
            any_match = true;
        } else {
            all_match = false;
        }
        i = i + 1usize;
    }
    if !any_match {
        return Err(NpkgV3ErrorKind::ExecArchAbsent);
    }
    Ok(all_match)
}

/// Copies all symbols matching `target_arch_id` from `et` into a trap-filled `out` buffer
/// of identical length `et.len()`, verifying every symbol span fits in `et`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => final(out)@.len() == et@.len(),
                Err(e) => e == NpkgV3ErrorKind::StructuralInvalid,
            },
    )
)]
pub fn copy_npkg_v3_arch_exec_image(
    et: &[u8],
    spans: &[NpkgV3SymExecSpan],
    target_arch_id: u8,
    trap_byte: u8,
    out: &mut [u8],
) -> Result<(), NpkgV3ErrorKind> {
    let et_len = et.len();
    if out.len() != et_len {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut fi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            et_len == et@.len(),
            out@.len() == et_len,
            0usize <= fi <= et_len,
        decreases et_len - fi,
    ))]
    while fi < et_len {
        out[fi] = trap_byte;
        fi = fi + 1usize;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            et_len == et@.len(),
            out@.len() == et_len,
            0usize <= i <= spans@.len(),
        decreases spans@.len() - i,
    ))]
    while i < spans.len() {
        let sp = spans[i];
        let m = match npkg_v3_arch_id_of_isa_wire(sp.isa_wire_id) {
            Some(aid) => aid == target_arch_id,
            None => false,
        };
        if m {
            if sp.exec_off > sp.exec_end || sp.exec_end > et_len {
                return Err(NpkgV3ErrorKind::StructuralInvalid);
            }
            let mut k: usize = sp.exec_off;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    et_len == et@.len(),
                    out@.len() == et_len,
                    sp.exec_off <= k <= sp.exec_end <= et_len,
                decreases sp.exec_end - k,
            ))]
            while k < sp.exec_end {
                out[k] = et[k];
                k = k + 1usize;
            }
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Builds the exact fixed 358-byte canonical `.npkg` v3 LMS signing message:
/// `"noble-lms-npkg/v3\0" || d0\0 || ... || d9\0 || layout || elf_kind || version_le || depth_le`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res@.len() == NPKG_V3_LMS_MSG_BYTES as int,
            res@[17] == 0u8,
            res@[348] == layout_byte,
            res@[349] == elf_kind_byte,
    )
)]
pub fn build_npkg_v3_lms_signing_message(
    digests: &[[u8; 32]; 10],
    layout_byte: u8,
    elf_kind_byte: u8,
    version: u32,
    verification_depth: u32,
) -> [u8; 358] {
    let dom: [u8; 17] = [
        0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x6eu8,
        0x70u8, 0x6bu8, 0x67u8, 0x2fu8, 0x76u8, 0x33u8,
    ];
    let mut out = [0u8; 358];
    let mut d: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= d <= 17usize,
            out@[17] == 0u8,
        decreases 17usize - d,
    ))]
    while d < 17usize {
        out[d] = dom[d];
        d = d + 1usize;
    }
    out[17] = 0u8;
    let mut pos: usize = 18usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 10usize,
            pos == 18usize + i * 33usize,
            out@[17] == 0u8,
        decreases 10usize - i,
    ))]
    while i < 10usize {
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0usize <= i < 10usize,
                pos == 18usize + i * 33usize,
                0usize <= j <= 32usize,
                out@[17] == 0u8,
            decreases 32usize - j,
        ))]
        while j < 32usize {
            out[pos + j] = digests[i][j];
            j = j + 1usize;
        }
        out[pos + 32usize] = 0u8;
        pos = pos + 33usize;
        i = i + 1usize;
    }
    out[348] = layout_byte;
    out[349] = elf_kind_byte;
    out[350] = (version & 0xffu32) as u8;
    out[351] = ((version >> 8u32) & 0xffu32) as u8;
    out[352] = ((version >> 16u32) & 0xffu32) as u8;
    out[353] = ((version >> 24u32) & 0xffu32) as u8;
    out[354] = (verification_depth & 0xffu32) as u8;
    out[355] = ((verification_depth >> 8u32) & 0xffu32) as u8;
    out[356] = ((verification_depth >> 16u32) & 0xffu32) as u8;
    out[357] = ((verification_depth >> 24u32) & 0xffu32) as u8;
    out
}

/// Returns the host compile-target architecture ID (`1 = x86_64`, `2 = aarch64`, `3 = riscv64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn npkg_v3_host_arch_id() -> Option<u8> {
    if cfg!(target_arch = "x86_64") {
        Some(NPKG_V3_ARCH_X86_64)
    } else if cfg!(target_arch = "aarch64") {
        Some(NPKG_V3_ARCH_AARCH64)
    } else if cfg!(target_arch = "riscv64") {
        Some(NPKG_V3_ARCH_RISCV64)
    } else {
        None
    }
}

/// Verifies staged executable code for the current host ISA against a `SealPermit`,
/// minting [`VerifiedSealPreconditionWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_seal_witness_exec_len(w) == permit_len
                        && spec_seal_witness_exec_len(w) == staged_code@.len()
                        && spec_seal_witness_digest(w) == *permit_digest,
                Err(e) => e == NpkgV3ErrorKind::Unauthenticated,
            },
    )
)]
pub fn verify_npkg_v3_host_staged_seal_plan(
    permit_len: usize,
    permit_digest: &[u8; 32],
    staged_code: &[u8],
) -> Result<VerifiedSealPreconditionWitness, NpkgV3ErrorKind> {
    let (hi, si) = match npkg_v3_host_arch_id() {
        Some(aid) => {
            let m = npkg_v3_arch_machine_and_trap(aid).0;
            (m, m)
        }
        None => (0u16, 1u16),
    };
    verify_npkg_v3_staged_code_seal_plan(hi, si, permit_len, permit_digest, staged_code)
}

/// Verifies that the post-seal RX region length and digest match the pre-seal witness.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                sealed_len == spec_seal_witness_exec_len(*w)
                    && spec_seal_witness_digest(*w)@ == sealed_digest@
            ),
            res.is_err() ==> res == Err(NpkgV3ErrorKind::Unauthenticated),
    )
)]
pub fn verify_sealed_rx_len_and_digest(
    w: &VerifiedSealPreconditionWitness,
    sealed_len: usize,
    sealed_digest: &[u8; 32],
) -> Result<(), NpkgV3ErrorKind> {
    if sealed_len != w.exec_len() {
        return Err(NpkgV3ErrorKind::Unauthenticated);
    }
    let expected = w.digest();
    if verify_sealed_rx_digest_parity(&expected, sealed_digest).is_err() {
        return Err(NpkgV3ErrorKind::Unauthenticated);
    }
    Ok(())
}

/// Fail-fast pre-replay admission check for unauthenticated callers and integrity-only
/// statements under full ISA-refinement admission.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (!is_unauth && (!require_isa || !has_integ)),
            res == Err(NpkgV3ErrorKind::Unauthenticated) ==> is_unauth,
            res == Err(NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement)
                ==> (!is_unauth && require_isa && has_integ),
    )
)]
pub fn verify_npkg_v3_pre_admit_flags(
    is_unauth: bool,
    has_integ: bool,
    require_isa: bool,
) -> Result<(), NpkgV3ErrorKind> {
    if is_unauth {
        return Err(NpkgV3ErrorKind::Unauthenticated);
    }
    if require_isa && has_integ {
        return Err(NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement);
    }
    Ok(())
}

/// Closed-mode wrapper over [`verify_npkg_v3_policy_and_binding`] for `CodeBound`,
/// `FullIsaAdmit`, and `IntegrityOnlyAdmit` admission gates.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_pol_witness_version(w) == container_version
                        && spec_pol_witness_sym_count(w) == exec_symbol_count
                        && spec_pol_witness_dev_key_allowed(w),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_policy_mode(
    container_version: u32,
    custody: ReleaseKeyCustodyProfile,
    is_dev_ci_key: bool,
    is_authenticated: bool,
    mode: NpkgV3PolicyMode,
    has_integrity_only_const: bool,
    host_arch_present: bool,
    exec_symbol_count: usize,
    stmt_count: usize,
    code_binding_count: usize,
    replayed_count: usize,
) -> Result<VerifiedNpkgV3PolicyBindingWitness, NpkgV3ErrorKind> {
    let require_authenticated = !matches!(mode, NpkgV3PolicyMode::CodeBound);
    let require_isa_refinement = matches!(mode, NpkgV3PolicyMode::FullIsaAdmit);
    verify_npkg_v3_policy_and_binding(
        container_version,
        custody,
        is_dev_ci_key,
        is_authenticated,
        require_authenticated,
        has_integrity_only_const,
        require_isa_refinement,
        host_arch_present,
        false,
        exec_symbol_count,
        stmt_count,
        code_binding_count,
        replayed_count,
        NPKG_V3_PROFILE_MAX_RANK,
        NPKG_V3_PROFILE_MIN_RANK,
    )
}

/// Verus-verified `.npkg` v3 admission policy completeness & LMS/spec-binding verification
/// gate, minting the non-forgeable [`VerifiedNpkgV3PolicyBindingWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_npkg_v3_policy_binding_valid(
                container_version,
                custody,
                is_dev_ci_key,
                is_authenticated,
                require_authenticated,
                has_integrity_only_const,
                require_isa_refinement,
                host_arch_present,
                require_host_arch,
                exec_symbol_count,
                stmt_count,
                code_binding_count,
                replayed_count,
                proof_profile_rank,
                required_profile_rank,
            ),
            match res {
                Ok(w) =>
                    spec_pol_witness_version(w) == container_version
                        && spec_pol_witness_sym_count(w) == exec_symbol_count
                        && spec_pol_witness_stmt_count(w) == stmt_count
                        && spec_pol_witness_bind_count(w) == code_binding_count
                        && spec_pol_witness_profile_rank(w) == proof_profile_rank
                        && spec_pol_witness_host_arch(w) == host_arch_present
                        && spec_pol_witness_authenticated(w) == is_authenticated
                        && spec_pol_witness_dev_key_allowed(w)
                        && spec_pol_witness_isa_refinement(w) == !has_integrity_only_const,
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_policy_and_binding(
    container_version: u32,
    custody: ReleaseKeyCustodyProfile,
    is_dev_ci_key: bool,
    is_authenticated: bool,
    require_authenticated: bool,
    has_integrity_only_const: bool,
    require_isa_refinement: bool,
    host_arch_present: bool,
    require_host_arch: bool,
    exec_symbol_count: usize,
    stmt_count: usize,
    code_binding_count: usize,
    replayed_count: usize,
    proof_profile_rank: u8,
    required_profile_rank: u8,
) -> Result<VerifiedNpkgV3PolicyBindingWitness, NpkgV3ErrorKind> {
    if require_authenticated && !is_authenticated {
        return Err(NpkgV3ErrorKind::Unauthenticated);
    }
    if require_isa_refinement && has_integrity_only_const {
        return Err(NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement);
    }
    let core_custody = match custody {
        ReleaseKeyCustodyProfile::ProductionRelease => CoreNpkgCustodyProfile::Production,
        ReleaseKeyCustodyProfile::DevTestOnly => CoreNpkgCustodyProfile::DevTestOnly,
    };
    if let Err(e) = verify_npkg_v3_custody_and_binding_counts(
        container_version,
        core_custody,
        is_dev_ci_key,
        exec_symbol_count,
        stmt_count,
        code_binding_count,
    ) {
        return Err(map_custody_binding_error(e));
    }
    if require_host_arch && !host_arch_present {
        return Err(NpkgV3ErrorKind::ExecArchAbsent);
    }
    if replayed_count != exec_symbol_count {
        return Err(NpkgV3ErrorKind::MissingEmbeddedNld1);
    }
    if proof_profile_rank < NPKG_V3_PROFILE_MIN_RANK
        || proof_profile_rank > NPKG_V3_PROFILE_MAX_RANK
        || required_profile_rank < NPKG_V3_PROFILE_MIN_RANK
        || required_profile_rank > NPKG_V3_PROFILE_MAX_RANK
        || proof_profile_rank < required_profile_rank
    {
        return Err(NpkgV3ErrorKind::UnverifiedForbidden);
    }
    Ok(VerifiedNpkgV3PolicyBindingWitness {
        container_version,
        exec_symbol_count,
        stmt_count,
        code_binding_count,
        proof_profile_rank,
        host_arch_present,
        authenticated: is_authenticated,
        dev_key_allowed: true,
        isa_refinement_only: !has_integrity_only_const,
    })
}
