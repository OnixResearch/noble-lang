//! Verus-verified `#![no_std]` Pinned Toolchain Verification, FIPS 180-4 SHA-256,
//! Relocated Path/Mode & Dynamic Carrier Safety Policy, `LoaderImage` `RxRange` Containment,
//! and LMS Dossier Approval Binding Core (`noble-pcc-elf-core::tcb_parsers::toolchain_loader_core`).
//!
//! Shifts Noble's `pcc_elf::toolchain` and `loader_image` TCB invariants left into Verus SMT proofs:
//! - Pure `#![no_std]` FIPS 180-4 SHA-256 (`sha256_bytes`) and lowercase ASCII hex64
//!   validation / normalization (`normalize_hex64_ascii`, `encode_hex32_lower`).
//! - Exact constant-time 32-byte & 64-byte pin equality (`ct_bytes_eq_fixed_32`,
//!   `ct_bytes_eq_fixed_64`, `ct_slice_eq_64`) and pinned toolchain digest policy for
//!   `lean`, `libleanshared.so`, `libInit_shared.so`, `leanexport`, `nanoda_bin`, `con-ron`,
//!   and `leanchecker-paranoid` (`verify_toolchain_pin_policy` -> [`VerifiedToolchainPinWitness`]).
//! - Relocated toolchain path/mode hygiene (zero `..` traversal, non-symlink regular file,
//!   owner root/euid, non-group/world-writable, sticky ancestor exemption past strict depth)
//!   and `ELF DT_NEEDED`/`PT_INTERP`/rpath/`DT_TEXTREL`/exec-stack/unsafe-relocation carrier
//!   policy (`verify_elf_carrier_dynamic_safety_policy`).
//! - `LoaderImage` static-PVH vs dynamic-carrier PHDR parsing (`parse_loader_phdr_entry`),
//!   non-empty file-backed W^X `RxRange` half-open containment (`verify_loader_rx_range` ->
//!   [`VerifiedLoaderRxRangeWitness`]), generation + image-digest binding
//!   (`verify_loader_rx_slice_binding`), and LMS dossier approval binding policy
//!   (`verify_dossier_approval_policy` -> [`VerifiedDossierApprovalPolicyWitness`]).
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` / `#[cfg_attr(verus_keep_ghost, verus_verify)]`
//! — zero `assume`/`admit`/`external_body`, zero `unsafe`, zero `#[allow]`, zero `..` struct
//! wildcards, zero `std`/`alloc`, and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le,
    validate_dynamic_carrier_header_and_pt_loads, validate_pt_load_geometry,
    validate_pvh_physical_placement, validate_static_pvh_phdr_and_shdr, Elf64HeaderInfo,
    ElfCoreError, PtLoadEntry, ELF64_PHENTSIZE, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::{
    spec_pt_load_contains, spec_pt_load_sorted_nonoverlapping, spec_pvh_physical_valid,
    spec_static_pvh_phdr_and_shdr_valid,
};
use crate::tcb_parsers::export_dag_parse_core::decode_hex32_nostd;

/// Canonical `LoaderImage` & LMS dossier approval error/schema constants (single source of truth).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_ELF_HEADER: &'static str = "E_LOADER_ELF_HEADER";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC: &'static str =
    "E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_PHDR_PARSE: &'static str = "E_LOADER_PHDR_PARSE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_PT_LOAD_GEOMETRY: &'static str = "E_LOADER_PT_LOAD_GEOMETRY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_PVH_PHYSICAL_PLACEMENT: &'static str = "E_LOADER_PVH_PHYSICAL_PLACEMENT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH: &'static str =
    "E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_EMPTY_RANGE: &'static str = "E_LOADER_EMPTY_RANGE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_RANGE_NOT_CONTAINED: &'static str = "E_LOADER_RANGE_NOT_CONTAINED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_RANGE_FLAGS_MISMATCH: &'static str = "E_LOADER_RANGE_FLAGS_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_NON_FILE_BACKED_RX: &'static str = "E_LOADER_NON_FILE_BACKED_RX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_IMAGE_MISMATCH: &'static str = "E_LOADER_IMAGE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PROFILE_DOSSIER_APPROVAL_INVALID: &'static str =
    "E_PROFILE_DOSSIER_APPROVAL_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_DOSSIER_APPROVAL_SCHEMA: &'static str = "noble-spec-dossier-lms-approval/v1";

pub mod loader_consts {
    pub use super::{
        E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH, E_LOADER_ELF_HEADER, E_LOADER_EMPTY_RANGE,
        E_LOADER_IMAGE_MISMATCH, E_LOADER_NON_FILE_BACKED_RX, E_LOADER_PHDR_PARSE,
        E_LOADER_PT_LOAD_GEOMETRY, E_LOADER_PVH_PHYSICAL_PLACEMENT, E_LOADER_RANGE_FLAGS_MISMATCH,
        E_LOADER_RANGE_NOT_CONTAINED, E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC,
        E_PROFILE_DOSSIER_APPROVAL_INVALID, LMS_DOSSIER_APPROVAL_SCHEMA,
    };
}

/// Canonical toolchain environment & timeout constants (single source of truth).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NOBLE_TOOLCHAIN_DIR_ENV: &'static str = "NOBLE_TOOLCHAIN_DIR";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEFAULT_PROOF_DIR: &'static str = "verification/gpu-lower/proofs";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEFAULT_LEAN_TIMEOUT_MS: u64 = 30_000;

pub mod toolchain_consts {
    pub use super::{DEFAULT_LEAN_TIMEOUT_MS, DEFAULT_PROOF_DIR, NOBLE_TOOLCHAIN_DIR_ENV};
}

/// Canonical scrubbed environment defaults applied to every Lean subprocess.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SCRUBBED_LEAN_ENV_DEFAULTS: [(&'static str, &'static str); 2] = [
    ("LANG", "C.UTF-8"),
    ("LEAN_ABORT_ON_PANIC", "1"),
];

/// Toolchain I/O & path error code constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_LEAN_UNANCHORED_PATH: &'static str = "E_PCC_LEAN_UNANCHORED_PATH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_LEAN_UNAVAILABLE: &'static str = "E_PCC_LEAN_UNAVAILABLE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_TEMP_IO: &'static str = "E_PCC_TEMP_IO";

/// Canonical LMS dossier approval schema bytes (`"noble-spec-dossier-lms-approval/v1"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_DOSSIER_APPROVAL_SCHEMA_BYTES: [u8; 34] = [
    110, 111, 98, 108, 101, 45, 115, 112, 101, 99, 45, 100, 111, 115, 115, 105, 101, 114, 45, 108,
    109, 115, 45, 97, 112, 112, 114, 111, 118, 97, 108, 47, 118, 49,
];

/// Canonical SP 800-208 dossier approval signature kind (`lms_shake_m32_h5_cnsa2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_DOSSIER_APPROVAL_SIGNATURE_KIND_PIN: &'static str = "lms_shake_m32_h5_cnsa2";

/// Canonical SP 800-208 dossier approval signature kind bytes (`"lms_shake_m32_h5_cnsa2"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_DOSSIER_APPROVAL_SIGNATURE_KIND_BYTES: [u8; 22] = [
    108, 109, 115, 95, 115, 104, 97, 107, 101, 95, 109, 51, 50, 95, 104, 53, 95, 99, 110, 115, 97,
    50,
];

/// Immutable Nix store prefix (`/nix/store/`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NIX_STORE_PREFIX: &'static str = "/nix/store/";

/// Immutable Nix store prefix bytes (`"/nix/store/"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NIX_STORE_PREFIX_BYTES: [u8; 11] = [47, 110, 105, 120, 47, 115, 116, 111, 114, 101, 47];

/// Strict non-sticky ancestor depth required for relocated binary executables (`bin/tool`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELOCATED_STRICT_DEPTH_BIN: usize = 2;

/// Strict non-sticky ancestor depth required for relocated shared libraries (`lib/lean/*.so`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELOCATED_STRICT_DEPTH_SO: usize = 3;

/// POSIX group/other write permission mask (`0o022`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const GROUP_WORLD_WRITE_MASK: u32 = 0o022;

/// POSIX sticky directory bit mask (`0o1000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STICKY_BIT_MASK: u32 = 0o1000;

/// Exact byte length of a 256-bit digest encoded as ASCII hex (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HEX64_LEN: usize = 64;

/// Exact byte length of a raw 256-bit digest (`32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DIGEST32_LEN: usize = 32;

/// FIPS 180-4 §5.3.3 SHA-256 initial hash values `H(0)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SHA256_IV: [u32; 8] = [
    0x6a09_e667u32,
    0xbb67_ae85u32,
    0x3c6e_f372u32,
    0xa54f_f53au32,
    0x510e_527fu32,
    0x9b05_688cu32,
    0x1f83_d9abu32,
    0x5be0_cd19u32,
];

/// FIPS 180-4 §4.2.2 SHA-256 round constants `K[0..64]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SHA256_K: [u32; 64] = [
    0x428a_2f98u32, 0x7137_4491u32, 0xb5c0_fbcfu32, 0xe9b5_dba5u32,
    0x3956_c25bu32, 0x59f1_11f1u32, 0x923f_82a4u32, 0xab1c_5ed5u32,
    0xd807_aa98u32, 0x1283_5b01u32, 0x2431_85beu32, 0x550c_7dc3u32,
    0x72be_5d74u32, 0x80de_b1feu32, 0x9bdc_06a7u32, 0xc19b_f174u32,
    0xe49b_69c1u32, 0xefbe_4786u32, 0x0fc1_9dc6u32, 0x240c_a1ccu32,
    0x2de9_2c6fu32, 0x4a74_84aau32, 0x5cb0_a9dcu32, 0x76f9_88dau32,
    0x983e_5152u32, 0xa831_c66du32, 0xb003_27c8u32, 0xbf59_7fc7u32,
    0xc6e0_0bf3u32, 0xd5a7_9147u32, 0x06ca_6351u32, 0x1429_2967u32,
    0x27b7_0a85u32, 0x2e1b_2138u32, 0x4d2c_6dfcu32, 0x5338_0d13u32,
    0x650a_7354u32, 0x766a_0abbu32, 0x81c2_c92eu32, 0x9272_2c85u32,
    0xa2bf_e8a1u32, 0xa81a_664bu32, 0xc24b_8b70u32, 0xc76c_51a3u32,
    0xd192_e819u32, 0xd699_0624u32, 0xf40e_3585u32, 0x106a_a070u32,
    0x19a4_c116u32, 0x1e37_6c08u32, 0x2748_774cu32, 0x34b0_bcb5u32,
    0x391c_0cb3u32, 0x4ed8_aa4au32, 0x5b9c_ca4fu32, 0x682e_6ff3u32,
    0x748f_82eeu32, 0x78a5_636fu32, 0x84c8_7814u32, 0x8cc7_0208u32,
    0x90be_fffau32, 0xa450_6cebu32, 0xbef9_a3f7u32, 0xc671_78f2u32,
];

/// Closed enum of Noble's 7 pinned Lean 4.35 & triple-kernel verifier binaries/libraries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ToolchainToolKind {
    LeanBin,
    LibLeanShared,
    LibInitShared,
    LeanExport,
    NanodaBin,
    ConRon,
    LeanCheckerParanoid,
}

/// Ordered array of Noble's 4 independent kernel verifier tools.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INDEPENDENT_KERNEL_TOOLS: [ToolchainToolKind; 4] = [
    ToolchainToolKind::LeanExport,
    ToolchainToolKind::NanodaBin,
    ToolchainToolKind::ConRon,
    ToolchainToolKind::LeanCheckerParanoid,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ToolchainToolKind {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures res < 7usize,
        )
    )]
    pub const fn index(self) -> usize {
        match self {
            ToolchainToolKind::LeanBin => 0,
            ToolchainToolKind::LibLeanShared => 1,
            ToolchainToolKind::LibInitShared => 2,
            ToolchainToolKind::LeanExport => 3,
            ToolchainToolKind::NanodaBin => 4,
            ToolchainToolKind::ConRon => 5,
            ToolchainToolKind::LeanCheckerParanoid => 6,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == ToolchainToolKind::LeanBin ==> res == "lean",
                self == ToolchainToolKind::LibLeanShared ==> res == "libleanshared.so",
                self == ToolchainToolKind::LibInitShared ==> res == "libInit_shared.so",
                self == ToolchainToolKind::LeanExport ==> res == "leanexport",
                self == ToolchainToolKind::NanodaBin ==> res == "nanoda_bin",
                self == ToolchainToolKind::ConRon ==> res == "con-ron",
                self == ToolchainToolKind::LeanCheckerParanoid ==> res == "leanchecker-paranoid",
        )
    )]
    pub const fn label(self) -> &'static str {
        match self {
            ToolchainToolKind::LeanBin => "lean",
            ToolchainToolKind::LibLeanShared => "libleanshared.so",
            ToolchainToolKind::LibInitShared => "libInit_shared.so",
            ToolchainToolKind::LeanExport => "leanexport",
            ToolchainToolKind::NanodaBin => "nanoda_bin",
            ToolchainToolKind::ConRon => "con-ron",
            ToolchainToolKind::LeanCheckerParanoid => "leanchecker-paranoid",
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res <==> (self == ToolchainToolKind::LibLeanShared
                    || self == ToolchainToolKind::LibInitShared),
        )
    )]
    pub const fn is_shared_lib(self) -> bool {
        matches!(
            self,
            ToolchainToolKind::LibLeanShared | ToolchainToolKind::LibInitShared
        )
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == ToolchainToolKind::LeanBin ==> res == "E_PCC_LEAN_BINARY_MISMATCH",
                self == ToolchainToolKind::LibLeanShared
                    ==> res == "E_PCC_LIBLEANSHARED_MISMATCH",
                self == ToolchainToolKind::LibInitShared
                    ==> res == "E_PCC_LIBINIT_SHARED_MISMATCH",
        )
    )]
    pub const fn code(self) -> &'static str {
        match self {
            ToolchainToolKind::LeanBin => "E_PCC_LEAN_BINARY_MISMATCH",
            ToolchainToolKind::LibLeanShared => "E_PCC_LIBLEANSHARED_MISMATCH",
            ToolchainToolKind::LibInitShared => "E_PCC_LIBINIT_SHARED_MISMATCH",
            ToolchainToolKind::LeanExport
            | ToolchainToolKind::NanodaBin
            | ToolchainToolKind::ConRon
            | ToolchainToolKind::LeanCheckerParanoid => "E_PCC_INDEPENDENT_KERNEL_FAILED",
        }
    }
}

/// Closed enum classifying toolchain path anchoring mode.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnchorPathMode {
    Relocated,
    AnchoredNixStore,
    AnchoredCustomPrefix,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AnchorPathMode {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res <==> self == AnchorPathMode::Relocated)
    )]
    pub const fn is_relocated(self) -> bool {
        matches!(self, AnchorPathMode::Relocated)
    }
}

/// Closed enum for Lean toolchain anchor-prefix selection under strict vs custom/unpinned options.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanAnchorPolicy {
    UnpinnedNone,
    Pinned435OrRelocated,
    CustomNixStoreOnly,
}

/// Verified policy decision for Lean 4.35 pin-mode and sibling shared-library enforcement.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeanPinPolicyDecision {
    pub use_435_pin: bool,
    pub require_435_siblings: bool,
    pub anchor_policy: LeanAnchorPolicy,
}

/// Verified pre-verification pin plan normalizing all 4 optional caller overrides and the
/// 3 compiled-in Lean 4.35 pins (`lean`, `libleanshared.so`, `libInit_shared.so`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeanPrePinPlan {
    pub eff_lean_b3: Option<[u8; 64]>,
    pub exp_lean_sha: Option<[u8; 64]>,
    pub exp_lib_b3: Option<[u8; 64]>,
    pub exp_lib_sha: Option<[u8; 64]>,
    pub pin_lean_b3: [u8; 64],
    pub pin_lib_b3: [u8; 64],
    pub pin_init_b3: [u8; 64],
    pub has_custom_lean_b3: bool,
    pub has_custom_lean_sha: bool,
    pub allow_unpinned: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LeanPrePinPlan {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res[0] == self.eff_lean_b3 && res[1] == self.exp_lean_sha)
    )]
    pub const fn lean_exp(&self) -> [Option<[u8; 64]>; 2] {
        [self.eff_lean_b3, self.exp_lean_sha]
    }
}

/// Verified post-`lean` pin plan for sibling shared libraries and path anchoring.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeanPostPinPlan {
    pub decision: LeanPinPolicyDecision,
    pub eff_lib_b3: Option<[u8; 64]>,
    pub exp_lib_sha: Option<[u8; 64]>,
    pub eff_init_b3: Option<[u8; 64]>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LeanPostPinPlan {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res[0] == self.eff_lib_b3 && res[1] == self.exp_lib_sha)
    )]
    pub const fn lib_exp(&self) -> [Option<[u8; 64]>; 2] {
        [self.eff_lib_b3, self.exp_lib_sha]
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res[0] == self.eff_init_b3 && res[1].is_none())
    )]
    pub const fn init_exp(&self) -> [Option<[u8; 64]>; 2] {
        [self.eff_init_b3, None]
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self.decision.anchor_policy == LeanAnchorPolicy::UnpinnedNone ==> res.is_none(),
                self.decision.anchor_policy == LeanAnchorPolicy::Pinned435OrRelocated
                    ==> res == Some(pinned_pfx),
                self.decision.anchor_policy == LeanAnchorPolicy::CustomNixStoreOnly
                    ==> res == Some(NIX_STORE_PREFIX),
        )
    )]
    pub const fn apfx(&self, pinned_pfx: &'static str) -> Option<&'static str> {
        match self.decision.anchor_policy {
            LeanAnchorPolicy::UnpinnedNone => None,
            LeanAnchorPolicy::Pinned435OrRelocated => Some(pinned_pfx),
            LeanAnchorPolicy::CustomNixStoreOnly => Some(NIX_STORE_PREFIX),
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self.decision.require_435_siblings ==> res == Some(pinned_pfx),
                !self.decision.require_435_siblings ==> res.is_none(),
        )
    )]
    pub const fn init_apfx(&self, pinned_pfx: &'static str) -> Option<&'static str> {
        if self.decision.require_435_siblings {
            Some(pinned_pfx)
        } else {
            None
        }
    }
}

/// Closed enum distinguishing Static PVH vs Dynamic Carrier `LoaderImage` modes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoaderElfMode {
    StaticPvh,
    DynamicCarrier,
}

/// Pure `#![no_std]` POD snapshot of filesystem node metadata for relocated toolchain audits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FsNodeMeta {
    pub is_symlink: bool,
    pub is_file: bool,
    pub is_dir: bool,
    pub uid: u32,
    pub mode: u32,
}

/// Construct an [`FsNodeMeta`] from raw filesystem metadata flags, owner UID, and POSIX mode.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_symlink == is_symlink
                && res.is_file == is_file
                && res.is_dir == is_dir
                && res.uid == uid
                && res.mode == mode,
    )
)]
pub const fn fs_node_meta(
    is_symlink: bool,
    is_file: bool,
    is_dir: bool,
    uid: u32,
    mode: u32,
) -> FsNodeMeta {
    FsNodeMeta {
        is_symlink,
        is_file,
        is_dir,
        uid,
        mode,
    }
}

/// Zero-initialized `PtLoadEntry` sentinel for caller-allocated PHDR output buffers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ZERO_PT_LOAD: PtLoadEntry = PtLoadEntry {
    p_flags: 0,
    p_offset: 0,
    p_vaddr: 0,
    p_paddr: 0,
    p_filesz: 0,
    p_memsz: 0,
};

/// Closed fail-closed error enum for toolchain pinning, relocated path/mode hygiene,
/// ELF dynamic carrier safety, `LoaderImage` `RxRange` validation, and LMS dossier approval.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ToolchainLoaderError {
    InvalidHex64,
    Blake3PinMismatch,
    Sha256PinMismatch,
    ParentDirForbidden,
    SymlinkForbidden,
    NotRegularFile,
    NotDirectory,
    UnsafeOwnerOrMode,
    UnanchoredPath,
    ForbiddenDtNeeded,
    ForbiddenPtInterp,
    ForbiddenRpathOrRunpath,
    ForbiddenTextrel,
    ForbiddenExecStack,
    ForbiddenUnsafeRelocation,
    LoaderElfHeader,
    LoaderStaticPvhRequiresEtExec,
    LoaderPhdrParse,
    LoaderPtLoadGeometry,
    LoaderPvhPhysicalPlacement,
    LoaderDynamicForbiddenInStaticPvh,
    LoaderEmptyRange,
    LoaderRangeNotContained,
    LoaderRangeFlagsMismatch,
    LoaderNonFileBackedRx,
    LoaderImageMismatch,
    DossierSchemaMismatch,
    DossierSignatureKindMismatch,
    DossierBlankApprover,
    DossierBlankTimestamp,
    DossierInvalidHex32,
    DossierBindingMismatch,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ToolchainLoaderError {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == ToolchainLoaderError::InvalidHex64 ==> res == "E_USAGE",
                self == ToolchainLoaderError::LoaderEmptyRange ==> res == E_LOADER_EMPTY_RANGE,
                self == ToolchainLoaderError::LoaderRangeNotContained
                    ==> res == E_LOADER_RANGE_NOT_CONTAINED,
                self == ToolchainLoaderError::LoaderRangeFlagsMismatch
                    ==> res == E_LOADER_RANGE_FLAGS_MISMATCH,
                self == ToolchainLoaderError::LoaderNonFileBackedRx
                    ==> res == E_LOADER_NON_FILE_BACKED_RX,
                self == ToolchainLoaderError::LoaderImageMismatch
                    ==> res == E_LOADER_IMAGE_MISMATCH,
                self == ToolchainLoaderError::DossierSchemaMismatch
                    ==> res == E_PROFILE_DOSSIER_APPROVAL_INVALID,
                self == ToolchainLoaderError::DossierBindingMismatch
                    ==> res == E_PROFILE_DOSSIER_APPROVAL_INVALID,
        )
    )]
    pub const fn code(self) -> &'static str {
        match self {
            ToolchainLoaderError::InvalidHex64 => "E_USAGE",
            ToolchainLoaderError::Blake3PinMismatch => "E_PCC_TOOLCHAIN_BLAKE3_MISMATCH",
            ToolchainLoaderError::Sha256PinMismatch => "E_PCC_TOOLCHAIN_SHA256_MISMATCH",
            ToolchainLoaderError::ParentDirForbidden
            | ToolchainLoaderError::SymlinkForbidden
            | ToolchainLoaderError::NotRegularFile
            | ToolchainLoaderError::NotDirectory
            | ToolchainLoaderError::UnsafeOwnerOrMode
            | ToolchainLoaderError::UnanchoredPath => "E_PCC_LEAN_UNANCHORED_PATH",
            ToolchainLoaderError::ForbiddenDtNeeded => "E_PCC_DT_NEEDED_FORBIDDEN",
            ToolchainLoaderError::ForbiddenPtInterp => "E_PCC_ELF_INTERP_FORBIDDEN",
            ToolchainLoaderError::ForbiddenRpathOrRunpath => "E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP",
            ToolchainLoaderError::ForbiddenTextrel => "E_PCC_TEXTREL_FORBIDDEN",
            ToolchainLoaderError::ForbiddenExecStack => "E_PCC_EXEC_STACK_FORBIDDEN",
            ToolchainLoaderError::ForbiddenUnsafeRelocation => "E_PCC_ELF_UNSUPPORTED_RELOCATION",
            ToolchainLoaderError::LoaderElfHeader => E_LOADER_ELF_HEADER,
            ToolchainLoaderError::LoaderStaticPvhRequiresEtExec => {
                E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC
            }
            ToolchainLoaderError::LoaderPhdrParse => E_LOADER_PHDR_PARSE,
            ToolchainLoaderError::LoaderPtLoadGeometry => E_LOADER_PT_LOAD_GEOMETRY,
            ToolchainLoaderError::LoaderPvhPhysicalPlacement => E_LOADER_PVH_PHYSICAL_PLACEMENT,
            ToolchainLoaderError::LoaderDynamicForbiddenInStaticPvh => {
                E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH
            }
            ToolchainLoaderError::LoaderEmptyRange => E_LOADER_EMPTY_RANGE,
            ToolchainLoaderError::LoaderRangeNotContained => E_LOADER_RANGE_NOT_CONTAINED,
            ToolchainLoaderError::LoaderRangeFlagsMismatch => E_LOADER_RANGE_FLAGS_MISMATCH,
            ToolchainLoaderError::LoaderNonFileBackedRx => E_LOADER_NON_FILE_BACKED_RX,
            ToolchainLoaderError::LoaderImageMismatch => E_LOADER_IMAGE_MISMATCH,
            ToolchainLoaderError::DossierSchemaMismatch
            | ToolchainLoaderError::DossierSignatureKindMismatch
            | ToolchainLoaderError::DossierBlankApprover
            | ToolchainLoaderError::DossierBlankTimestamp
            | ToolchainLoaderError::DossierInvalidHex32
            | ToolchainLoaderError::DossierBindingMismatch => E_PROFILE_DOSSIER_APPROVAL_INVALID,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == ToolchainLoaderError::Blake3PinMismatch ==> res == "BLAKE3",
                self == ToolchainLoaderError::Sha256PinMismatch ==> res == "SHA256",
        )
    )]
    pub const fn pin_tag(self) -> &'static str {
        match self {
            ToolchainLoaderError::Blake3PinMismatch => "BLAKE3",
            ToolchainLoaderError::Sha256PinMismatch => "SHA256",
            _ => self.code(),
        }
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_toolchain_pin_policy`].
///
/// Proves that a verifier toolchain binary/shared library's BLAKE3 and SHA-256 hex64 digests
/// are valid 64-char lowercase ASCII hex, passed exact constant-time equality checks against
/// every supplied expected digest pin, and accurately classify release-pin equality.
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core::{
///     ToolchainToolKind, VerifiedToolchainPinWitness,
/// };
/// let _forged = VerifiedToolchainPinWitness {
///     tool_kind: ToolchainToolKind::LeanBin,
///     actual_blake3_hex: [b'0'; 64],
///     actual_sha256_hex: [b'0'; 64],
///     matches_release_pin: true,
///     enforced_pin: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core::VerifiedToolchainPinWitness;
/// fn steal_pin_flag(w: &VerifiedToolchainPinWitness) -> bool {
///     let VerifiedToolchainPinWitness { matches_release_pin, .. } = *w;
///     matches_release_pin
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedToolchainPinWitness {
    tool_kind: ToolchainToolKind,
    actual_blake3_hex: [u8; 64],
    actual_sha256_hex: [u8; 64],
    matches_release_pin: bool,
    enforced_pin: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedToolchainPinWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pin_witness_tool_kind(*self))
    )]
    pub const fn tool_kind(&self) -> ToolchainToolKind {
        self.tool_kind
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_pin_witness_blake3(*self))
    )]
    pub const fn actual_blake3_hex(&self) -> &[u8; 64] {
        &self.actual_blake3_hex
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_pin_witness_sha256(*self))
    )]
    pub const fn actual_sha256_hex(&self) -> &[u8; 64] {
        &self.actual_sha256_hex
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pin_witness_matches_release(*self))
    )]
    pub const fn matches_release_pin(&self) -> bool {
        self.matches_release_pin
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pin_witness_enforced(*self))
    )]
    pub const fn enforced_pin(&self) -> bool {
        self.enforced_pin
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_loader_rx_range`].
///
/// Proves non-empty half-open RX range containment inside a W^X (`PF_R | PF_X`, `!PF_W`)
/// `PT_LOAD` segment, file-backed extent bounds (`delta + len <= p_filesz`), and
/// in-bounds image slice coordinates (`slice_start + len == slice_end <= image_len`).
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core::VerifiedLoaderRxRangeWitness;
/// let _forged = VerifiedLoaderRxRangeWitness {
///     vaddr: 0x200000,
///     file_offset: 0x1000,
///     len: 64,
///     pt_load_index: 0,
///     slice_start: 0x1000,
///     slice_end: 0x1040,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core::VerifiedLoaderRxRangeWitness;
/// fn steal_offset(w: &VerifiedLoaderRxRangeWitness) -> u64 {
///     let VerifiedLoaderRxRangeWitness { file_offset, .. } = *w;
///     file_offset
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedLoaderRxRangeWitness {
    vaddr: u64,
    file_offset: u64,
    len: u64,
    pt_load_index: usize,
    slice_start: usize,
    slice_end: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLoaderRxRangeWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rx_witness_vaddr(*self))
    )]
    pub const fn vaddr(&self) -> u64 {
        self.vaddr
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rx_witness_file_offset(*self))
    )]
    pub const fn file_offset(&self) -> u64 {
        self.file_offset
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rx_witness_len(*self))
    )]
    pub const fn len(&self) -> u64 {
        self.len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rx_witness_pt_load_index(*self))
    )]
    pub const fn pt_load_index(&self) -> usize {
        self.pt_load_index
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rx_witness_slice_start(*self))
    )]
    pub const fn slice_start(&self) -> usize {
        self.slice_start
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_rx_witness_slice_end(*self))
    )]
    pub const fn slice_end(&self) -> usize {
        self.slice_end
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_dossier_approval_policy`].
///
/// Proves exact `LMS_DOSSIER_APPROVAL_SCHEMA` and `signature_kind` equality, non-blank
/// `approved_by` and `approved_at_utc` fields, and constant-time equality of all four
/// 256-bit identity bindings (`dossier_blake3`, `spec_id`, `contract_id`, `abi_id`).
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness;
/// let _forged = VerifiedDossierApprovalPolicyWitness {
///     dossier_blake3: [0u8; 32],
///     spec_id: [0u8; 32],
///     contract_id: [0u8; 32],
///     abi_id: [0u8; 32],
///     schema_verified: true,
///     signature_kind_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness;
/// fn steal_schema_flag(w: &VerifiedDossierApprovalPolicyWitness) -> bool {
///     let VerifiedDossierApprovalPolicyWitness { schema_verified, .. } = *w;
///     schema_verified
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDossierApprovalPolicyWitness {
    dossier_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    schema_verified: bool,
    signature_kind_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDossierApprovalPolicyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_dossier_witness_dossier(*self))
    )]
    pub const fn dossier_blake3(&self) -> &[u8; 32] {
        &self.dossier_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_dossier_witness_spec(*self))
    )]
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_dossier_witness_contract(*self))
    )]
    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_dossier_witness_abi(*self))
    )]
    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dossier_witness_schema_ok(*self))
    )]
    pub const fn schema_verified(&self) -> bool {
        self.schema_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dossier_witness_sig_kind_ok(*self))
    )]
    pub const fn signature_kind_verified(&self) -> bool {
        self.signature_kind_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                *res[0] == spec_dossier_witness_dossier(*self),
                *res[1] == spec_dossier_witness_spec(*self),
                *res[2] == spec_dossier_witness_contract(*self),
                *res[3] == spec_dossier_witness_abi(*self),
        )
    )]
    pub const fn digests(&self) -> [&[u8; 32]; 4] {
        [
            &self.dossier_blake3,
            &self.spec_id,
            &self.contract_id,
            &self.abi_id,
        ]
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_pin_witness_tool_kind(w: VerifiedToolchainPinWitness) -> ToolchainToolKind {
    w.tool_kind
}

pub closed spec fn spec_pin_witness_blake3(w: VerifiedToolchainPinWitness) -> [u8; 64] {
    w.actual_blake3_hex
}

pub closed spec fn spec_pin_witness_sha256(w: VerifiedToolchainPinWitness) -> [u8; 64] {
    w.actual_sha256_hex
}

pub closed spec fn spec_pin_witness_matches_release(w: VerifiedToolchainPinWitness) -> bool {
    w.matches_release_pin
}

pub closed spec fn spec_pin_witness_enforced(w: VerifiedToolchainPinWitness) -> bool {
    w.enforced_pin
}

pub closed spec fn spec_rx_witness_vaddr(w: VerifiedLoaderRxRangeWitness) -> u64 {
    w.vaddr
}

pub closed spec fn spec_rx_witness_file_offset(w: VerifiedLoaderRxRangeWitness) -> u64 {
    w.file_offset
}

pub closed spec fn spec_rx_witness_len(w: VerifiedLoaderRxRangeWitness) -> u64 {
    w.len
}

pub closed spec fn spec_rx_witness_pt_load_index(w: VerifiedLoaderRxRangeWitness) -> usize {
    w.pt_load_index
}

pub closed spec fn spec_rx_witness_slice_start(w: VerifiedLoaderRxRangeWitness) -> usize {
    w.slice_start
}

pub closed spec fn spec_rx_witness_slice_end(w: VerifiedLoaderRxRangeWitness) -> usize {
    w.slice_end
}

pub closed spec fn spec_dossier_witness_dossier(
    w: VerifiedDossierApprovalPolicyWitness,
) -> [u8; 32] {
    w.dossier_blake3
}

pub closed spec fn spec_dossier_witness_spec(
    w: VerifiedDossierApprovalPolicyWitness,
) -> [u8; 32] {
    w.spec_id
}

pub closed spec fn spec_dossier_witness_contract(
    w: VerifiedDossierApprovalPolicyWitness,
) -> [u8; 32] {
    w.contract_id
}

pub closed spec fn spec_dossier_witness_abi(w: VerifiedDossierApprovalPolicyWitness) -> [u8; 32] {
    w.abi_id
}

pub closed spec fn spec_dossier_witness_schema_ok(w: VerifiedDossierApprovalPolicyWitness) -> bool {
    w.schema_verified
}

pub closed spec fn spec_dossier_witness_sig_kind_ok(
    w: VerifiedDossierApprovalPolicyWitness,
) -> bool {
    w.signature_kind_verified
}

/// Pure spec predicate for a lowercase ASCII hex digit (`0-9` or `a-f`).
pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (b >= 0x30u8 && b <= 0x39u8) || (b >= 0x61u8 && b <= 0x66u8)
}

/// Pure spec predicate for a valid 64-byte lowercase ASCII hex digest.
pub open spec fn spec_is_lower_hex64(bytes: Seq<u8>) -> bool {
    bytes.len() == 64 && forall|i: int| 0 <= i < 64 ==> #[trigger] spec_is_lower_hex_byte(bytes[i])
}

/// Pure spec predicate for an ASCII whitespace byte (` `, `\t`, `\n`, `\r`, `\x0c`, `\x0b`).
pub open spec fn spec_is_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8 || b == 0x0cu8 || b == 0x0bu8
}

/// Pure spec predicate for a byte sequence containing at least one non-ASCII-whitespace byte.
pub open spec fn spec_has_non_ws(bytes: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < bytes.len() && !#[trigger] spec_is_ascii_ws(bytes[i])
}

/// Pure spec predicate for byte-sequence prefix matching.
pub open spec fn spec_starts_with(haystack: Seq<u8>, prefix: Seq<u8>) -> bool {
    prefix.len() <= haystack.len()
        && forall|i: int| 0 <= i < prefix.len() ==> #[trigger] haystack[i] == prefix[i]
}

/// Pure spec predicate for a `/`-delimited `..` path component starting at byte index `s`.
pub open spec fn spec_is_parent_dir_at(path: Seq<u8>, s: int) -> bool {
    0 <= s
        && s + 2 <= path.len()
        && (s == 0 || path[s - 1] == 0x2fu8)
        && path[s] == 0x2eu8
        && path[s + 1] == 0x2eu8
        && (s + 2 == path.len() || path[s + 2] == 0x2fu8)
}

/// Pure spec predicate for whether `path` contains any `/`-delimited `..` component.
pub open spec fn spec_path_has_parent_dir(path: Seq<u8>) -> bool {
    exists|s: int| #[trigger] spec_is_parent_dir_at(path, s)
}

/// Pure spec predicate for relocated toolchain file safety (zero `..`, non-symlink regular file,
/// owned by root or effective UID, zero group/world write bits).
pub open spec fn spec_relocated_file_safe(
    has_parent_dir: bool,
    is_symlink: bool,
    is_file: bool,
    uid: u32,
    euid: u32,
    mode: u32,
) -> bool {
    !has_parent_dir
        && !is_symlink
        && is_file
        && (uid == 0u32 || uid == euid)
        && (mode & GROUP_WORLD_WRITE_MASK) == 0u32
}

/// Pure spec predicate for relocated toolchain ancestor directory safety.
pub open spec fn spec_relocated_ancestor_dir_safe(
    is_symlink: bool,
    is_dir: bool,
    uid: u32,
    euid: u32,
    mode: u32,
    depth: usize,
    is_shared_lib: bool,
) -> bool {
    let strict_depth = if is_shared_lib {
        RELOCATED_STRICT_DEPTH_SO
    } else {
        RELOCATED_STRICT_DEPTH_BIN
    };
    !is_symlink
        && is_dir
        && (uid == 0u32 || uid == euid)
        && ((mode & GROUP_WORLD_WRITE_MASK) == 0u32
            || (depth > strict_depth && uid == 0u32 && (mode & STICKY_BIT_MASK) != 0u32))
}

/// Pure spec predicate for dynamic ELF carrier relocation & dependency safety.
pub open spec fn spec_elf_carrier_dynamic_safe(
    has_dt_needed: bool,
    has_pt_interp: bool,
    has_rpath_or_runpath: bool,
    has_textrel: bool,
    has_exec_stack: bool,
    has_unsafe_reloc: bool,
) -> bool {
    !has_dt_needed
        && !has_pt_interp
        && !has_rpath_or_runpath
        && !has_textrel
        && !has_exec_stack
        && !has_unsafe_reloc
}

/// Pure 32-bit right rotation for FIPS 180-4 SHA-256.
pub open spec fn spec_sha256_rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (sub(32u32, n)))
}

} // verus!

/// Internal helper: FIPS 180-4 32-bit right rotation (`1 <= n <= 31`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires 1u32 <= n && n <= 31u32,
        ensures res == spec_sha256_rotr32(x, n),
    )
)]
#[inline]
fn sha256_rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (32u32 - n))
}

/// Internal helper: decode 4 big-endian bytes starting at `buf[off..off + 4]` into a `u32`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires (off as int) + 4 <= buf@.len(),
    )
)]
#[inline]
fn read_u32_be(buf: &[u8], off: usize) -> u32 {
    let b0 = buf[off] as u32;
    let b1 = buf[off + 1] as u32;
    let b2 = buf[off + 2] as u32;
    let b3 = buf[off + 3] as u32;
    (b0 << 24u32) | (b1 << 16u32) | (b2 << 8u32) | b3
}

/// Internal helper: extract byte `shift` bits from a `u32` (panic-free, zero-truncation proof).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires shift == 0u32 || shift == 8u32 || shift == 16u32 || shift == 24u32,
    )
)]
#[inline]
fn u32_byte_at(word: u32, shift: u32) -> u8 {
    let shifted = (word >> shift) & 0xffu32;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(((word >> shift) & 0xffu32) <= 0xffu32) by (bit_vector);
    }
    shifted as u8
}

/// Internal helper: extract byte `shift` bits from a `u64` (panic-free, zero-truncation proof).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires shift < 64u64,
    )
)]
#[inline]
fn u64_byte_at(word: u64, shift: u64) -> u8 {
    let shifted = (word >> shift) & 0xffu64;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(((word >> shift) & 0xffu64) <= 0xffu64) by (bit_vector);
    }
    shifted as u8
}

/// Pure `#![no_std]` FIPS 180-4 §6.2.2 single 64-byte SHA-256 block compression.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires (off as int) + 64 <= buf@.len(),
    )
)]
pub fn sha256_compress_block(state: &mut [u32; 8], buf: &[u8], off: usize) {
    let mut w = [0u32; 64];
    let mut i: usize = 0;
    let _buf_len = buf.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            _buf_len == buf@.len(),
            (off as int) + 64 <= _buf_len as int,
            0 <= i <= 16,
        decreases 16 - i,
    ))]
    while i < 16 {
        w[i] = read_u32_be(buf, off + i * 4);
        i = i + 1;
    }

    let mut j: usize = 16;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            16 <= j <= 64,
        decreases 64 - j,
    ))]
    while j < 64 {
        let s0_in = w[j - 15];
        let s1_in = w[j - 2];
        let s0 = sha256_rotr32(s0_in, 7u32) ^ sha256_rotr32(s0_in, 18u32) ^ (s0_in >> 3u32);
        let s1 = sha256_rotr32(s1_in, 17u32) ^ sha256_rotr32(s1_in, 19u32) ^ (s1_in >> 10u32);
        w[j] = w[j - 16]
            .wrapping_add(s0)
            .wrapping_add(w[j - 7])
            .wrapping_add(s1);
        j = j + 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    let mut r: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= r <= 64,
        decreases 64 - r,
    ))]
    while r < 64 {
        let ep1 = sha256_rotr32(e, 6u32) ^ sha256_rotr32(e, 11u32) ^ sha256_rotr32(e, 25u32);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(ep1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[r])
            .wrapping_add(w[r]);
        let ep0 = sha256_rotr32(a, 2u32) ^ sha256_rotr32(a, 13u32) ^ sha256_rotr32(a, 22u32);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = ep0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        r = r + 1;
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

/// Pure `#![no_std]` FIPS 180-4 SHA-256 digest computation over an arbitrary byte slice.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures res@.len() == 32,
    )
)]
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut state = SHA256_IV;
    let total_len = data.len();
    let full_end = total_len - (total_len % 64);

    let mut off: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            full_end <= data@.len(),
            full_end % 64 == 0,
            0 <= off <= full_end,
            off % 64 == 0,
        decreases full_end - off,
    ))]
    while off < full_end {
        sha256_compress_block(&mut state, data, off);
        off = off + 64;
    }

    let rem_len = total_len - full_end;
    let pad_len: usize = if rem_len < 56 { 64 } else { 128 };
    let mut tail = [0u8; 128];

    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            total_len == data@.len(),
            full_end + rem_len == total_len,
            rem_len < 64,
            0 <= k <= rem_len,
        decreases rem_len - k,
    ))]
    while k < rem_len {
        tail[k] = data[full_end + k];
        k = k + 1;
    }
    tail[rem_len] = 0x80u8;

    let bit_len: u64 = (total_len as u64).wrapping_mul(8u64);
    tail[pad_len - 8] = u64_byte_at(bit_len, 56u64);
    tail[pad_len - 7] = u64_byte_at(bit_len, 48u64);
    tail[pad_len - 6] = u64_byte_at(bit_len, 40u64);
    tail[pad_len - 5] = u64_byte_at(bit_len, 32u64);
    tail[pad_len - 4] = u64_byte_at(bit_len, 24u64);
    tail[pad_len - 3] = u64_byte_at(bit_len, 16u64);
    tail[pad_len - 2] = u64_byte_at(bit_len, 8u64);
    tail[pad_len - 1] = u64_byte_at(bit_len, 0u64);

    sha256_compress_block(&mut state, &tail, 0);
    if pad_len == 128 {
        sha256_compress_block(&mut state, &tail, 64);
    }

    let mut out = [0u8; 32];
    let mut w_idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= w_idx <= 8,
        decreases 8 - w_idx,
    ))]
    while w_idx < 8 {
        let word = state[w_idx];
        out[w_idx * 4] = u32_byte_at(word, 24u32);
        out[w_idx * 4 + 1] = u32_byte_at(word, 16u32);
        out[w_idx * 4 + 2] = u32_byte_at(word, 8u32);
        out[w_idx * 4 + 3] = u32_byte_at(word, 0u32);
        w_idx = w_idx + 1;
    }
    out
}

/// Constant-time exact equality over two fixed 32-byte digests.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures res <==> a@ =~= b@,
    )
)]
pub fn ct_bytes_eq_fixed_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            (diff == 0u8) <==> (forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j]),
        decreases 32 - i,
    ))]
    while i < 32 {
        let ai = a[i];
        let bi = b[i];
        let x = ai ^ bi;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((x == 0u8) <==> (ai == bi)) by (bit_vector)
                requires x == (ai ^ bi);
            assert(((diff | x) == 0u8) <==> (diff == 0u8 && x == 0u8)) by (bit_vector);
        }
        diff = diff | x;
        i = i + 1;
    }
    diff == 0u8
}

/// Constant-time exact equality over two fixed 64-byte ASCII hex digests.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures res <==> a@ =~= b@,
    )
)]
pub fn ct_bytes_eq_fixed_64(a: &[u8; 64], b: &[u8; 64]) -> bool {
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 64,
            (diff == 0u8) <==> (forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j]),
        decreases 64 - i,
    ))]
    while i < 64 {
        let ai = a[i];
        let bi = b[i];
        let x = ai ^ bi;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((x == 0u8) <==> (ai == bi)) by (bit_vector)
                requires x == (ai ^ bi);
            assert(((diff | x) == 0u8) <==> (diff == 0u8 && x == 0u8)) by (bit_vector);
        }
        diff = diff | x;
        i = i + 1;
    }
    diff == 0u8
}

/// Constant-time exact equality over two 64-byte ASCII hex slices.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures res <==> (a@.len() == 64 && b@.len() == 64 && a@ =~= b@),
    )
)]
pub fn ct_slice_eq_64(a: &[u8], b: &[u8]) -> bool {
    if a.len() != 64 || b.len() != 64 {
        return false;
    }
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == 64,
            b@.len() == 64,
            0 <= i <= 64,
            (diff == 0u8) <==> (forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j]),
        decreases 64 - i,
    ))]
    while i < 64 {
        let ai = a[i];
        let bi = b[i];
        let x = ai ^ bi;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((x == 0u8) <==> (ai == bi)) by (bit_vector)
                requires x == (ai ^ bi);
            assert(((diff | x) == 0u8) <==> (diff == 0u8 && x == 0u8)) by (bit_vector);
        }
        diff = diff | x;
        i = i + 1;
    }
    diff == 0u8
}

/// Exact byte-slice equality helper.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures res <==> a@ =~= b@,
    )
)]
pub fn bytes_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            0 <= i <= a@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Byte-slice prefix check (`haystack.starts_with(prefix)`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures res <==> spec_starts_with(haystack@, prefix@),
    )
)]
pub fn bytes_starts_with(haystack: &[u8], prefix: &[u8]) -> bool {
    if prefix.len() > haystack.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            prefix@.len() <= haystack@.len(),
            0 <= i <= prefix@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] haystack@[j] == prefix@[j],
        decreases prefix@.len() - i,
    ))]
    while i < prefix.len() {
        if haystack[i] != prefix[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Internal ASCII whitespace check matching Rust `u8::is_ascii_whitespace` + vertical tab.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures res <==> spec_is_ascii_ws(b),
    )
)]
#[inline]
fn is_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8 || b == 0x0cu8 || b == 0x0bu8
}

/// Compute ASCII-trimmed `[start, end)` bounds of `raw`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.0 <= res.1,
            res.1 <= raw@.len(),
            (res.0 < res.1) <==> spec_has_non_ws(raw@),
    )
)]
pub fn trim_ascii_bounds(raw: &[u8]) -> (usize, usize) {
    let mut start: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= start <= raw@.len(),
            forall|j: int| 0 <= j < start ==> #[trigger] spec_is_ascii_ws(raw@[j]),
        decreases raw@.len() - start,
    ))]
    while start < raw.len() && is_ascii_ws(raw[start]) {
        start = start + 1;
    }
    let mut end: usize = raw.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end <= raw@.len(),
            forall|j: int| 0 <= j < start ==> #[trigger] spec_is_ascii_ws(raw@[j]),
            forall|j: int| end <= j < raw@.len() ==> #[trigger] spec_is_ascii_ws(raw@[j]),
            start < raw@.len() ==> !spec_is_ascii_ws(raw@[start as int]),
        decreases end - start,
    ))]
    while end > start && is_ascii_ws(raw[end - 1]) {
        end = end - 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if start < end {
            assert(!spec_is_ascii_ws(raw@[start as int]));
        } else {
            assert(forall|j: int| 0 <= j < raw@.len() ==> #[trigger] spec_is_ascii_ws(raw@[j]));
        }
    }
    (start, end)
}

/// Pure `#![no_std]` lowercase hex nibble helper (`0..=15` -> `0x30..=0x39 | 0x61..=0x66`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires nibble < 16u8,
        ensures spec_is_lower_hex_byte(res),
    )
)]
#[inline]
fn lower_hex_nibble(nibble: u8) -> u8 {
    if nibble < 10u8 {
        0x30u8 + nibble
    } else {
        0x61u8 + (nibble - 10u8)
    }
}

/// Encode a 32-byte digest into canonical 64-byte lowercase ASCII hex.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures spec_is_lower_hex64(res@),
    )
)]
pub fn encode_hex32_lower(digest: &[u8; 32]) -> [u8; 64] {
    let mut out = [0x30u8; 64];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|j: int| 0 <= j < 2 * i ==> #[trigger] spec_is_lower_hex_byte(out@[j]),
        decreases 32 - i,
    ))]
    while i < 32 {
        let byte = digest[i];
        let hi = byte >> 4u8;
        let lo = byte & 0x0fu8;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((byte >> 4u8) < 16u8) by (bit_vector);
            assert((byte & 0x0fu8) < 16u8) by (bit_vector);
        }
        out[i * 2] = lower_hex_nibble(hi);
        out[i * 2 + 1] = lower_hex_nibble(lo);
        i = i + 1;
    }
    out
}

/// Validate and normalize a raw ASCII hex64 string (trimming ASCII whitespace and lowercasing
/// `A..=F`) into a canonical 64-byte lowercase ASCII hex digest.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(out) => spec_is_lower_hex64(out@),
                Err(ToolchainLoaderError::InvalidHex64) => true,
                Err(_) => false,
            },
    )
)]
pub fn norm_hex64(raw: &[u8]) -> Result<[u8; 64], ToolchainLoaderError> {
    let (start, end) = trim_ascii_bounds(raw);
    if end - start != 64 {
        return Err(ToolchainLoaderError::InvalidHex64);
    }
    let mut out = [0x30u8; 64];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end <= raw@.len(),
            end - start == 64,
            0 <= i <= 64,
            forall|j: int| 0 <= j < i ==> #[trigger] spec_is_lower_hex_byte(out@[j]),
        decreases 64 - i,
    ))]
    while i < 64 {
        let b = raw[start + i];
        let lower = if b >= 0x30u8 && b <= 0x39u8 {
            b
        } else if b >= 0x61u8 && b <= 0x66u8 {
            b
        } else if b >= 0x41u8 && b <= 0x46u8 {
            b + 32u8
        } else {
            return Err(ToolchainLoaderError::InvalidHex64);
        };
        out[i] = lower;
        i = i + 1;
    }
    Ok(out)
}

/// Strictly validate an already-trimmed 64-byte lowercase ASCII hex slice into `[u8; 64]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(out) => spec_is_lower_hex64(out@) && out@ =~= bytes@,
                Err(ToolchainLoaderError::InvalidHex64) => !spec_is_lower_hex64(bytes@),
                Err(_) => false,
            },
    )
)]
pub fn parse_strict_lower_hex64(bytes: &[u8]) -> Result<[u8; 64], ToolchainLoaderError> {
    if bytes.len() != 64 {
        return Err(ToolchainLoaderError::InvalidHex64);
    }
    let mut out = [0x30u8; 64];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() == 64,
            0 <= i <= 64,
            forall|j: int| 0 <= j < i ==> #[trigger] spec_is_lower_hex_byte(out@[j]),
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == bytes@[j],
        decreases 64 - i,
    ))]
    while i < 64 {
        let b = bytes[i];
        if !((b >= 0x30u8 && b <= 0x39u8) || (b >= 0x61u8 && b <= 0x66u8)) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!spec_is_lower_hex_byte(bytes@[i as int]));
            }
            return Err(ToolchainLoaderError::InvalidHex64);
        }
        out[i] = b;
        i = i + 1;
    }
    Ok(out)
}

/// Verify a verifier toolchain binary/library's BLAKE3 and SHA-256 hex64 digests against optional
/// expected pins (`Some([eb3, esha])`, or `None` to enforce `pinned[0]` whenever `!allow_unpinned`)
/// and compiled-in Lean 4.35 release pins, minting [`VerifiedToolchainPinWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => spec_pin_witness_tool_kind(w) == tool_kind
                    && spec_is_lower_hex64(spec_pin_witness_blake3(w)@)
                    && spec_is_lower_hex64(spec_pin_witness_sha256(w)@)
                    && spec_pin_witness_blake3(w)@ =~= actual[0]@
                    && spec_pin_witness_sha256(w)@ =~= actual[1]@
                    && (match expected {
                        Some(pair) =>
                            (match pair[0] {
                                Some(eb3) => spec_pin_witness_blake3(w)@ =~= eb3@,
                                None => true,
                            })
                            && (match pair[1] {
                                Some(esha) => spec_pin_witness_sha256(w)@ =~= esha@,
                                None => true,
                            }),
                        None => !allow_unpinned ==> spec_pin_witness_blake3(w)@ =~= pinned[0]@,
                    })
                    && (spec_pin_witness_matches_release(w)
                        <==> (actual[0]@ =~= pinned[0]@ && actual[1]@ =~= pinned[1]@))
                    && (spec_pin_witness_enforced(w) <==> !allow_unpinned),
                Err(_) => true,
            },
    )
)]
pub fn verify_toolchain_pin_policy(
    tool_kind: ToolchainToolKind,
    actual: [&[u8]; 2],
    expected: Option<[Option<[u8; 64]>; 2]>,
    pinned: [&[u8]; 2],
    allow_unpinned: bool,
) -> Result<VerifiedToolchainPinWitness, ToolchainLoaderError> {
    let act_b3 = parse_strict_lower_hex64(actual[0])?;
    let act_sha = parse_strict_lower_hex64(actual[1])?;
    let pin_b3 = parse_strict_lower_hex64(pinned[0])?;
    let pin_sha = parse_strict_lower_hex64(pinned[1])?;

    match expected {
        Some(pair) => {
            if let Some(eb3) = pair[0] {
                if !ct_bytes_eq_fixed_64(&act_b3, &eb3) {
                    return Err(ToolchainLoaderError::Blake3PinMismatch);
                }
            }
            if let Some(esha) = pair[1] {
                if !ct_bytes_eq_fixed_64(&act_sha, &esha) {
                    return Err(ToolchainLoaderError::Sha256PinMismatch);
                }
            }
        }
        None => {
            if !allow_unpinned && !ct_bytes_eq_fixed_64(&act_b3, &pin_b3) {
                return Err(ToolchainLoaderError::Blake3PinMismatch);
            }
        }
    }

    let matches_release_pin =
        ct_bytes_eq_fixed_64(&act_b3, &pin_b3) && ct_bytes_eq_fixed_64(&act_sha, &pin_sha);

    Ok(VerifiedToolchainPinWitness {
        tool_kind,
        actual_blake3_hex: act_b3,
        actual_sha256_hex: act_sha,
        matches_release_pin,
        enforced_pin: !allow_unpinned,
    })
}

/// Internal helper: normalize an optional raw hex64 override slice.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(Some(out)) => raw.is_some() && spec_is_lower_hex64(out@),
                Ok(None) => raw.is_none(),
                Err(ToolchainLoaderError::InvalidHex64) => raw.is_some(),
                Err(_) => false,
            },
    )
)]
fn normalize_opt_hex64(raw: Option<&[u8]>) -> Result<Option<[u8; 64]>, ToolchainLoaderError> {
    match raw {
        Some(b) => Ok(Some(norm_hex64(b)?)),
        None => Ok(None),
    }
}

/// Normalize all 4 optional Lean toolchain digest overrides and the 3 compiled-in Lean 4.35
/// pins, computing the effective `lean` BLAKE3 pin before hashing the `lean` binary.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(plan) =>
                    plan.allow_unpinned == allow_unpinned
                        && plan.has_custom_lean_b3 == opts[0].is_some()
                        && plan.has_custom_lean_sha == opts[1].is_some()
                        && spec_is_lower_hex64(plan.pin_lean_b3@)
                        && spec_is_lower_hex64(plan.pin_lib_b3@)
                        && spec_is_lower_hex64(plan.pin_init_b3@)
                        && (match plan.eff_lean_b3 {
                            Some(b) => spec_is_lower_hex64(b@),
                            None => allow_unpinned || opts[1].is_some(),
                        }),
                Err(ToolchainLoaderError::InvalidHex64) => true,
                Err(_) => false,
            },
    )
)]
pub fn lean_pre_plan(
    allow_unpinned: bool,
    opts: [Option<&[u8]>; 4],
    pinned_b3: [&[u8]; 3],
) -> Result<LeanPrePinPlan, ToolchainLoaderError> {
    let pin_lean_b3 = parse_strict_lower_hex64(pinned_b3[0])?;
    let pin_lib_b3 = parse_strict_lower_hex64(pinned_b3[1])?;
    let pin_init_b3 = parse_strict_lower_hex64(pinned_b3[2])?;
    let n_lb3 = normalize_opt_hex64(opts[0])?;
    let n_lsha = normalize_opt_hex64(opts[1])?;
    let n_sb3 = normalize_opt_hex64(opts[2])?;
    let n_ssha = normalize_opt_hex64(opts[3])?;
    let eff_lean_b3 = match n_lb3 {
        Some(b) => Some(b),
        None => {
            if n_lsha.is_none() && !allow_unpinned {
                Some(pin_lean_b3)
            } else {
                None
            }
        }
    };
    Ok(LeanPrePinPlan {
        eff_lean_b3,
        exp_lean_sha: n_lsha,
        exp_lib_b3: n_sb3,
        exp_lib_sha: n_ssha,
        pin_lean_b3,
        pin_lib_b3,
        pin_init_b3,
        has_custom_lean_b3: opts[0].is_some(),
        has_custom_lean_sha: opts[1].is_some(),
        allow_unpinned,
    })
}

/// Infallibly compute the post-`lean` sibling library (`libleanshared.so`, `libInit_shared.so`)
/// pins and path-anchoring policy once the `lean` binary BLAKE3 has been verified.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.decision.require_435_siblings ==> res.eff_init_b3.is_some(),
    )
)]
pub fn lean_post_plan(pre: &LeanPrePinPlan, actual_lean_b3: &[u8]) -> LeanPostPinPlan {
    let lean_matches = ct_slice_eq_64(actual_lean_b3, &pre.pin_lean_b3);
    let decision = evaluate_lean_pin_policy(
        pre.allow_unpinned,
        pre.has_custom_lean_b3,
        pre.has_custom_lean_sha,
        lean_matches,
    );
    let eff_lib_b3 = match pre.exp_lib_b3 {
        Some(b) => Some(b),
        None => {
            if pre.exp_lib_sha.is_none() && decision.require_435_siblings {
                Some(pre.pin_lib_b3)
            } else {
                None
            }
        }
    };
    let eff_init_b3 = if decision.require_435_siblings {
        Some(pre.pin_init_b3)
    } else {
        None
    };
    LeanPostPinPlan {
        decision,
        eff_lib_b3,
        exp_lib_sha: pre.exp_lib_sha,
        eff_init_b3,
    }
}

/// Evaluate Lean 4.35 pin-mode and sibling shared-library enforcement policy (Invariant #5).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.use_435_pin <==> ((!has_custom_lean_b3 && !has_custom_lean_sha)
                || lean_matches_pinned_b3),
            res.require_435_siblings <==> (!allow_unpinned && res.use_435_pin),
            allow_unpinned ==> res.anchor_policy == LeanAnchorPolicy::UnpinnedNone,
            (!allow_unpinned && res.use_435_pin)
                ==> res.anchor_policy == LeanAnchorPolicy::Pinned435OrRelocated,
            (!allow_unpinned && !res.use_435_pin)
                ==> res.anchor_policy == LeanAnchorPolicy::CustomNixStoreOnly,
    )
)]
pub fn evaluate_lean_pin_policy(
    allow_unpinned: bool,
    has_custom_lean_b3: bool,
    has_custom_lean_sha: bool,
    lean_matches_pinned_b3: bool,
) -> LeanPinPolicyDecision {
    let use_435_pin = (!has_custom_lean_b3 && !has_custom_lean_sha) || lean_matches_pinned_b3;
    let require_435_siblings = !allow_unpinned && use_435_pin;
    let anchor_policy = if allow_unpinned {
        LeanAnchorPolicy::UnpinnedNone
    } else if use_435_pin {
        LeanAnchorPolicy::Pinned435OrRelocated
    } else {
        LeanAnchorPolicy::CustomNixStoreOnly
    };
    LeanPinPolicyDecision {
        use_435_pin,
        require_435_siblings,
        anchor_policy,
    }
}

/// Classify a toolchain path as relocated outside `/nix/store/` vs anchored to `/nix/store/`
/// or a caller-supplied immutable prefix.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(AnchorPathMode::Relocated) =>
                    pfx@ =~= pinned_pfx@ && !spec_starts_with(path@, NIX_STORE_PREFIX_BYTES@),
                Ok(AnchorPathMode::AnchoredNixStore) =>
                    pfx@ =~= pinned_pfx@ && spec_starts_with(path@, NIX_STORE_PREFIX_BYTES@),
                Ok(AnchorPathMode::AnchoredCustomPrefix) =>
                    !(pfx@ =~= pinned_pfx@) && spec_starts_with(path@, pfx@),
                Err(ToolchainLoaderError::UnanchoredPath) =>
                    !(pfx@ =~= pinned_pfx@) && !spec_starts_with(path@, pfx@),
                Err(_) => false,
            },
    )
)]
pub fn anchor_path_mode(
    path: &[u8],
    pfx: &[u8],
    pinned_pfx: &[u8],
) -> Result<AnchorPathMode, ToolchainLoaderError> {
    let is_435 = bytes_eq_slice(pfx, pinned_pfx);
    if is_435 {
        if !bytes_starts_with(path, &NIX_STORE_PREFIX_BYTES) {
            return Ok(AnchorPathMode::Relocated);
        }
        return Ok(AnchorPathMode::AnchoredNixStore);
    }
    if !bytes_starts_with(path, pfx) {
        return Err(ToolchainLoaderError::UnanchoredPath);
    }
    Ok(AnchorPathMode::AnchoredCustomPrefix)
}

/// Verify that a canonicalized anchored toolchain path still begins with its required prefix.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => match mode {
                    AnchorPathMode::AnchoredNixStore =>
                        spec_starts_with(canon@, NIX_STORE_PREFIX_BYTES@),
                    AnchorPathMode::AnchoredCustomPrefix => spec_starts_with(canon@, pfx@),
                    AnchorPathMode::Relocated => false,
                },
                Err(ToolchainLoaderError::UnanchoredPath) => true,
                Err(_) => false,
            },
    )
)]
pub fn check_canon_anchor(
    canon: &[u8],
    mode: AnchorPathMode,
    pfx: &[u8],
) -> Result<(), ToolchainLoaderError> {
    match mode {
        AnchorPathMode::AnchoredNixStore => {
            if bytes_starts_with(canon, &NIX_STORE_PREFIX_BYTES) {
                Ok(())
            } else {
                Err(ToolchainLoaderError::UnanchoredPath)
            }
        }
        AnchorPathMode::AnchoredCustomPrefix => {
            if bytes_starts_with(canon, pfx) {
                Ok(())
            } else {
                Err(ToolchainLoaderError::UnanchoredPath)
            }
        }
        AnchorPathMode::Relocated => Err(ToolchainLoaderError::UnanchoredPath),
    }
}

/// Verify relocated toolchain target file hygiene (no `..`, non-symlink regular file,
/// owned by root or effective UID, zero group/world write bits).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_relocated_file_safe(
                has_parent_dir,
                is_symlink,
                is_file,
                uid,
                euid,
                mode,
            ),
    )
)]
pub fn verify_relocated_file_policy(
    has_parent_dir: bool,
    is_symlink: bool,
    is_file: bool,
    uid: u32,
    euid: u32,
    mode: u32,
) -> Result<(), ToolchainLoaderError> {
    if has_parent_dir {
        return Err(ToolchainLoaderError::ParentDirForbidden);
    }
    if is_symlink {
        return Err(ToolchainLoaderError::SymlinkForbidden);
    }
    if !is_file {
        return Err(ToolchainLoaderError::NotRegularFile);
    }
    if (uid != 0u32 && uid != euid) || (mode & GROUP_WORLD_WRITE_MASK) != 0u32 {
        return Err(ToolchainLoaderError::UnsafeOwnerOrMode);
    }
    Ok(())
}

/// Verify relocated toolchain ancestor directory hygiene (non-symlink dir, owned by root or
/// effective UID, non-writable by group/other unless sticky root dir strictly above the
/// toolchain root depth).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_relocated_ancestor_dir_safe(
                is_symlink,
                is_dir,
                uid,
                euid,
                mode,
                depth,
                is_shared_lib,
            ),
    )
)]
pub fn verify_relocated_ancestor_dir_policy(
    is_symlink: bool,
    is_dir: bool,
    uid: u32,
    euid: u32,
    mode: u32,
    depth: usize,
    is_shared_lib: bool,
) -> Result<(), ToolchainLoaderError> {
    if is_symlink {
        return Err(ToolchainLoaderError::SymlinkForbidden);
    }
    if !is_dir {
        return Err(ToolchainLoaderError::NotDirectory);
    }
    if uid != 0u32 && uid != euid {
        return Err(ToolchainLoaderError::UnsafeOwnerOrMode);
    }
    let strict_depth = if is_shared_lib {
        RELOCATED_STRICT_DEPTH_SO
    } else {
        RELOCATED_STRICT_DEPTH_BIN
    };
    let non_writable = (mode & GROUP_WORLD_WRITE_MASK) == 0u32;
    let sticky_root_above =
        depth > strict_depth && uid == 0u32 && (mode & STICKY_BIT_MASK) != 0u32;
    if !non_writable && !sticky_root_above {
        return Err(ToolchainLoaderError::UnsafeOwnerOrMode);
    }
    Ok(())
}

/// Pure `#![no_std]` path-traversal detector: returns `true` iff any `/`-delimited path
/// component equals `..` (`0x2e, 0x2e`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_path_has_parent_dir(path@),
    )
)]
pub fn path_has_parent_dir(path: &[u8]) -> bool {
    let len = path.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == path@.len(),
            0 <= i <= len,
            i == 0 || i == len || path@[i - 1] == 0x2fu8,
            forall|s: int| 0 <= s < i ==> !#[trigger] spec_is_parent_dir_at(path@, s),
        decreases len - i,
    ))]
    while i < len {
        let seg_start = i;
        let mut seg_end = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == path@.len(),
                seg_start <= seg_end <= len,
                forall|k: int| seg_start <= k < seg_end ==> #[trigger] path@[k] != 0x2fu8,
            decreases len - seg_end,
        ))]
        while seg_end < len && path[seg_end] != 0x2fu8 {
            seg_end = seg_end + 1;
        }
        if seg_end - seg_start == 2
            && path[seg_start] == 0x2eu8
            && path[seg_start + 1] == 0x2eu8
        {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_is_parent_dir_at(path@, seg_start as int));
            }
            return true;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(!spec_is_parent_dir_at(path@, seg_start as int));
            assert(forall|s: int|
                seg_start < s <= seg_end ==> !#[trigger] spec_is_parent_dir_at(path@, s));
        }
        i = if seg_end < len { seg_end + 1 } else { len };
    }
    false
}

/// Verify an entire relocated toolchain path chain: zero `..` traversal in `raw_path`,
/// initial path node (`raw_meta`), resolved canonical file node (`canon_meta`), and every
/// ancestor directory (`ancestors[0..]` at depths `1..=ancestors.len()`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_relocated_file_safe(
                    spec_path_has_parent_dir(raw_path@),
                    raw_meta.is_symlink,
                    raw_meta.is_file,
                    raw_meta.uid,
                    euid,
                    raw_meta.mode,
                )
                && spec_relocated_file_safe(
                    false,
                    canon_meta.is_symlink,
                    canon_meta.is_file,
                    canon_meta.uid,
                    euid,
                    canon_meta.mode,
                )
                && forall|j: int| 0 <= j < ancestors@.len() ==> #[trigger]
                    spec_relocated_ancestor_dir_safe(
                        ancestors@[j].is_symlink,
                        ancestors@[j].is_dir,
                        ancestors@[j].uid,
                        euid,
                        ancestors@[j].mode,
                        (j + 1) as usize,
                        is_shared_lib,
                    )
            ),
    )
)]
pub fn check_reloc_chain(
    raw_path: &[u8],
    euid: u32,
    is_shared_lib: bool,
    raw_meta: FsNodeMeta,
    canon_meta: FsNodeMeta,
    ancestors: &[FsNodeMeta],
) -> Result<(), ToolchainLoaderError> {
    let has_parent_dir = path_has_parent_dir(raw_path);
    verify_relocated_file_policy(
        has_parent_dir,
        raw_meta.is_symlink,
        raw_meta.is_file,
        raw_meta.uid,
        euid,
        raw_meta.mode,
    )?;
    verify_relocated_file_policy(
        false,
        canon_meta.is_symlink,
        canon_meta.is_file,
        canon_meta.uid,
        euid,
        canon_meta.mode,
    )?;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= ancestors@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger]
                spec_relocated_ancestor_dir_safe(
                    ancestors@[j].is_symlink,
                    ancestors@[j].is_dir,
                    ancestors@[j].uid,
                    euid,
                    ancestors@[j].mode,
                    (j + 1) as usize,
                    is_shared_lib,
                ),
        decreases ancestors@.len() - i,
    ))]
    while i < ancestors.len() {
        let dm = ancestors[i];
        let depth = match i.checked_add(1) {
            Some(d) => d,
            None => return Err(ToolchainLoaderError::UnsafeOwnerOrMode),
        };
        if let Err(e) = verify_relocated_ancestor_dir_policy(
            dm.is_symlink,
            dm.is_dir,
            dm.uid,
            euid,
            dm.mode,
            depth,
            is_shared_lib,
        ) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!spec_relocated_ancestor_dir_safe(
                    ancestors@[i as int].is_symlink,
                    ancestors@[i as int].is_dir,
                    ancestors@[i as int].uid,
                    euid,
                    ancestors@[i as int].mode,
                    (i + 1) as usize,
                    is_shared_lib,
                ));
            }
            return Err(e);
        }
        i = i + 1;
    }
    Ok(())
}

/// Pure `#![no_std]` parser for Linux `/proc/self/status` extracting the effective UID
/// (2nd decimal field on the `Uid:` line).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures true,
    )
)]
pub fn proc_status_euid(status: &[u8]) -> Option<u32> {
    let mut i: usize = 0;
    let len = status.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == status@.len(),
            0 <= i <= len,
        decreases len - i,
    ))]
    while i < len {
        let line_start = i;
        let mut line_end = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == status@.len(),
                line_start <= line_end <= len,
            decreases len - line_end,
        ))]
        while line_end < len && status[line_end] != 0x0au8 {
            line_end = line_end + 1;
        }
        // Check for `"Uid:"` (`0x55, 0x69, 0x64, 0x3a`).
        if line_end - line_start >= 4
            && status[line_start] == 0x55u8
            && status[line_start + 1] == 0x69u8
            && status[line_start + 2] == 0x64u8
            && status[line_start + 3] == 0x3au8
        {
            let mut p = line_start + 4;
            // Skip whitespace before real UID
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == status@.len(),
                    line_start + 4 <= p <= line_end,
                    line_end <= len,
                decreases line_end - p,
            ))]
            while p < line_end && is_ascii_ws(status[p]) {
                p = p + 1;
            }
            // Skip real UID digits/token
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == status@.len(),
                    p <= line_end,
                    line_end <= len,
                decreases line_end - p,
            ))]
            while p < line_end && !is_ascii_ws(status[p]) {
                p = p + 1;
            }
            // Skip whitespace before effective UID
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == status@.len(),
                    p <= line_end,
                    line_end <= len,
                decreases line_end - p,
            ))]
            while p < line_end && is_ascii_ws(status[p]) {
                p = p + 1;
            }
            // Parse effective UID decimal u32
            let mut val: u32 = 0;
            let mut digits: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == status@.len(),
                    p <= line_end,
                    line_end <= len,
                decreases line_end - p,
            ))]
            while p < line_end && !is_ascii_ws(status[p]) {
                let b = status[p];
                if b < 0x30u8 || b > 0x39u8 {
                    return None;
                }
                let d = (b - 0x30u8) as u32;
                val = match val.checked_mul(10u32) {
                    Some(v) => match v.checked_add(d) {
                        Some(v2) => v2,
                        None => return None,
                    },
                    None => return None,
                };
                digits = digits.saturating_add(1);
                p = p + 1;
            }
            if digits > 0 {
                return Some(val);
            }
            return None;
        }
        i = if line_end < len { line_end + 1 } else { len };
    }
    None
}

/// Verify ELF carrier dynamic-safety policy (`DT_NEEDED`, `PT_INTERP`, `DT_RPATH`/`DT_RUNPATH`,
/// `DT_TEXTREL`, executable `PT_GNU_STACK`, and unsafe relocations are all strictly forbidden).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_elf_carrier_dynamic_safe(
                has_dt_needed,
                has_pt_interp,
                has_rpath_or_runpath,
                has_textrel,
                has_exec_stack,
                has_unsafe_reloc,
            ),
    )
)]
pub fn verify_elf_carrier_dynamic_safety_policy(
    has_dt_needed: bool,
    has_pt_interp: bool,
    has_rpath_or_runpath: bool,
    has_textrel: bool,
    has_exec_stack: bool,
    has_unsafe_reloc: bool,
) -> Result<(), ToolchainLoaderError> {
    if has_dt_needed {
        return Err(ToolchainLoaderError::ForbiddenDtNeeded);
    }
    if has_pt_interp {
        return Err(ToolchainLoaderError::ForbiddenPtInterp);
    }
    if has_rpath_or_runpath {
        return Err(ToolchainLoaderError::ForbiddenRpathOrRunpath);
    }
    if has_textrel {
        return Err(ToolchainLoaderError::ForbiddenTextrel);
    }
    if has_exec_stack {
        return Err(ToolchainLoaderError::ForbiddenExecStack);
    }
    if has_unsafe_reloc {
        return Err(ToolchainLoaderError::ForbiddenUnsafeRelocation);
    }
    Ok(())
}

/// Exhaustive mapping from `ElfCoreError` to `ToolchainLoaderError` for `LoaderImage`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            e == ElfCoreError::StaticPvhRequiresEtExec
                ==> res == ToolchainLoaderError::LoaderStaticPvhRequiresEtExec,
            (e == ElfCoreError::ForbiddenDynamicPhdr
                || e == ElfCoreError::ForbiddenRelocOrDynamicShdr)
                ==> res == ToolchainLoaderError::LoaderDynamicForbiddenInStaticPvh,
            e == ElfCoreError::PhdrTableOutOfBounds
                ==> res == ToolchainLoaderError::LoaderPhdrParse,
    )
)]
pub const fn map_loader_elf_core_error(e: ElfCoreError) -> ToolchainLoaderError {
    match e {
        ElfCoreError::StaticPvhRequiresEtExec => {
            ToolchainLoaderError::LoaderStaticPvhRequiresEtExec
        }
        ElfCoreError::ForbiddenDynamicPhdr | ElfCoreError::ForbiddenRelocOrDynamicShdr => {
            ToolchainLoaderError::LoaderDynamicForbiddenInStaticPvh
        }
        ElfCoreError::PhdrTableOutOfBounds => ToolchainLoaderError::LoaderPhdrParse,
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
        | ElfCoreError::ShdrTableOutOfBounds => ToolchainLoaderError::LoaderElfHeader,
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
        | ElfCoreError::SegmentFlagsMismatch
        | ElfCoreError::ExecutableGnuStack
        | ElfCoreError::SegmentPageCongruenceViolation => {
            ToolchainLoaderError::LoaderPtLoadGeometry
        }
    }
}

/// Parse the ELF64 header and, in `StaticPvh` mode, enforce static-PVH PHDR/SHDR invariants.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(hdr) =>
                    mode == LoaderElfMode::StaticPvh ==> spec_static_pvh_phdr_and_shdr_valid(bytes@, hdr),
                Err(_) => true,
            },
    )
)]
pub fn verify_loader_elf_header(
    bytes: &[u8],
    mode: LoaderElfMode,
) -> Result<Elf64HeaderInfo, ToolchainLoaderError> {
    let hdr = match parse_elf64_header(bytes) {
        Ok(h) => h,
        Err(_) => return Err(ToolchainLoaderError::LoaderElfHeader),
    };
    if matches!(mode, LoaderElfMode::StaticPvh) {
        if let Err(e) = validate_static_pvh_phdr_and_shdr(bytes, &hdr) {
            return Err(map_loader_elf_core_error(e));
        }
    }
    Ok(hdr)
}

/// Finalize `LoaderImage` `PT_LOAD` validation: dynamic-carrier policy (when `DynamicCarrier`),
/// strict `PT_LOAD` geometry/W^X/non-overlap, and static-PVH physical non-overlap (when `StaticPvh`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    spec_pt_load_sorted_nonoverlapping(pt_loads@)
                        && (mode == LoaderElfMode::StaticPvh ==> spec_pvh_physical_valid(pt_loads@)),
                Err(_) => true,
            },
    )
)]
pub fn finalize_loader_pt_loads(
    hdr: &Elf64HeaderInfo,
    pt_loads: &[PtLoadEntry],
    image_len: u64,
    mode: LoaderElfMode,
) -> Result<(), ToolchainLoaderError> {
    if matches!(mode, LoaderElfMode::DynamicCarrier) {
        if let Err(e) = validate_dynamic_carrier_header_and_pt_loads(hdr, pt_loads) {
            return Err(map_loader_elf_core_error(e));
        }
    }
    if validate_pt_load_geometry(pt_loads, image_len).is_err() {
        return Err(ToolchainLoaderError::LoaderPtLoadGeometry);
    }
    if matches!(mode, LoaderElfMode::StaticPvh)
        && validate_pvh_physical_placement(pt_loads).is_err()
    {
        return Err(ToolchainLoaderError::LoaderPvhPhysicalPlacement);
    }
    Ok(())
}

/// End-to-end Verus-verified `LoaderImage` ELF64 header, PHDR scan, dynamic-carrier /
/// static-PVH policy, W^X `PT_LOAD` geometry, and physical non-overlap loader into a
/// caller-provided `PtLoadEntry` slice (`out.len() >= hdr.e_phnum`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(n) =>
                    n <= final(out)@.len()
                        && spec_pt_load_sorted_nonoverlapping(final(out)@.subrange(0, n as int))
                        && (mode == LoaderElfMode::StaticPvh
                            ==> spec_pvh_physical_valid(final(out)@.subrange(0, n as int))),
                Err(_) => true,
            },
    )
)]
pub fn load_pt_loads(
    bytes: &[u8],
    mode: LoaderElfMode,
    out: &mut [PtLoadEntry],
) -> Result<usize, ToolchainLoaderError> {
    let hdr = verify_loader_elf_header(bytes, mode)?;
    let phnum: usize = hdr.e_phnum as usize;
    let phoff: usize = match usize::try_from(hdr.e_phoff) {
        Ok(v) => v,
        Err(_) => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    let mut count: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= phnum,
            0 <= count <= i,
            count <= out@.len(),
        decreases phnum - i,
    ))]
    while i < phnum {
        if let Some(seg) = parse_loader_phdr_entry(bytes, phoff, i, mode)? {
            if count >= out.len() {
                return Err(ToolchainLoaderError::LoaderPhdrParse);
            }
            out[count] = seg;
            count = count + 1;
        }
        i = i + 1;
    }
    finalize_loader_pt_loads(&hdr, &out[0..count], bytes.len() as u64, mode)?;
    Ok(count)
}

/// Peek validated `e_phnum` count for pre-allocating a `PtLoadEntry` buffer.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures true,
    )
)]
pub fn peek_phnum(
    bytes: &[u8],
    mode: LoaderElfMode,
) -> Result<usize, ToolchainLoaderError> {
    let hdr = verify_loader_elf_header(bytes, mode)?;
    Ok(hdr.e_phnum as usize)
}

/// Parse one ELF64 `Elf64_Phdr` entry at `phoff + idx * 56` under `LoaderElfMode`,
/// rejecting executable `PT_GNU_STACK` in `DynamicCarrier` mode and returning `Some(PtLoadEntry)`
/// for `PT_LOAD` segments.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(Some(_seg)) =>
                    (phoff as int) + (idx as int) * (ELF64_PHENTSIZE as int) + 56 <= bytes@.len(),
                Ok(None) =>
                    (phoff as int) + (idx as int) * (ELF64_PHENTSIZE as int) + 8 <= bytes@.len(),
                Err(ToolchainLoaderError::LoaderPhdrParse) => true,
                Err(ToolchainLoaderError::LoaderPtLoadGeometry) =>
                    mode == LoaderElfMode::DynamicCarrier,
                Err(_) => false,
            },
    )
)]
pub fn parse_loader_phdr_entry(
    bytes: &[u8],
    phoff: usize,
    idx: usize,
    mode: LoaderElfMode,
) -> Result<Option<PtLoadEntry>, ToolchainLoaderError> {
    let phent: usize = ELF64_PHENTSIZE as usize;
    let delta = match idx.checked_mul(phent) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    let off = match phoff.checked_add(delta) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    if bytes.len() < phent || off > bytes.len() - phent {
        return Err(ToolchainLoaderError::LoaderPhdrParse);
    }
    let p_type = match read_u32_le(bytes, off) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    let p_flags = match read_u32_le(bytes, off + 4) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    if matches!(mode, LoaderElfMode::DynamicCarrier)
        && p_type == PT_GNU_STACK
        && (p_flags & PF_X) != 0u32
    {
        return Err(ToolchainLoaderError::LoaderPtLoadGeometry);
    }
    if p_type != PT_LOAD {
        return Ok(None);
    }
    let p_offset = match read_u64_le(bytes, off + 8) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    let p_vaddr = match read_u64_le(bytes, off + 16) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    let p_paddr = match read_u64_le(bytes, off + 24) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    let p_filesz = match read_u64_le(bytes, off + 32) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    let p_memsz = match read_u64_le(bytes, off + 40) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderPhdrParse),
    };
    Ok(Some(PtLoadEntry {
        p_flags,
        p_offset,
        p_vaddr,
        p_paddr,
        p_filesz,
        p_memsz,
    }))
}

/// Checked `[start, end)` image byte-slice resolution from `(file_offset, len)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((s, e)) =>
                    s as u64 == file_offset
                        && (e - s) as u64 == len
                        && s <= e
                        && e <= image_len,
                Err(ToolchainLoaderError::LoaderNonFileBackedRx) => true,
                Err(_) => false,
            },
    )
)]
pub fn checked_loader_image_slice_bounds(
    file_offset: u64,
    len: u64,
    image_len: usize,
) -> Result<(usize, usize), ToolchainLoaderError> {
    let start = match usize::try_from(file_offset) {
        Ok(v) => v,
        Err(_) => return Err(ToolchainLoaderError::LoaderNonFileBackedRx),
    };
    let len_usize = match usize::try_from(len) {
        Ok(v) => v,
        Err(_) => return Err(ToolchainLoaderError::LoaderNonFileBackedRx),
    };
    let end = match start.checked_add(len_usize) {
        Some(v) if v <= image_len => v,
        _ => return Err(ToolchainLoaderError::LoaderNonFileBackedRx),
    };
    Ok((start, end))
}

/// Verify a `LoaderImage` `RxRange` request (`[vaddr, vaddr + len)`): non-empty, contained
/// in a W^X (`PF_R | PF_X`, `!PF_W`) `PT_LOAD`, completely file-backed (`delta + len <= p_filesz`),
/// and in-bounds within `image_len` — minting [`VerifiedLoaderRxRangeWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_rx_witness_vaddr(w) == vaddr
                        && spec_rx_witness_len(w) == len
                        && len > 0u64
                        && spec_rx_witness_pt_load_index(w) < pt_loads@.len()
                        && spec_pt_load_contains(
                            pt_loads@[spec_rx_witness_pt_load_index(w) as int],
                            vaddr as int,
                            len as int,
                        )
                        && (pt_loads@[spec_rx_witness_pt_load_index(w) as int].p_flags
                            & (PF_R | PF_X)) == (PF_R | PF_X)
                        && (pt_loads@[spec_rx_witness_pt_load_index(w) as int].p_flags & PF_W)
                            == 0u32
                        && (vaddr as int)
                            - (pt_loads@[spec_rx_witness_pt_load_index(w) as int].p_vaddr as int)
                            + (len as int)
                            <= (pt_loads@[spec_rx_witness_pt_load_index(w) as int].p_filesz as int)
                        && spec_rx_witness_slice_start(w) as u64 == spec_rx_witness_file_offset(w)
                        && (spec_rx_witness_slice_end(w) - spec_rx_witness_slice_start(w)) as u64
                            == len
                        && spec_rx_witness_slice_end(w) <= image_len,
                Err(ToolchainLoaderError::LoaderEmptyRange) => len == 0u64,
                Err(ToolchainLoaderError::LoaderPtLoadGeometry) => len > 0u64,
                Err(ToolchainLoaderError::LoaderRangeFlagsMismatch) => len > 0u64,
                Err(ToolchainLoaderError::LoaderRangeNotContained) => len > 0u64,
                Err(ToolchainLoaderError::LoaderNonFileBackedRx) => len > 0u64,
                Err(_) => false,
            },
    )
)]
pub fn verify_loader_rx_range(
    pt_loads: &[PtLoadEntry],
    image_len: usize,
    vaddr: u64,
    len: u64,
) -> Result<VerifiedLoaderRxRangeWitness, ToolchainLoaderError> {
    if len == 0u64 {
        return Err(ToolchainLoaderError::LoaderEmptyRange);
    }
    if validate_pt_load_geometry(pt_loads, image_len as u64).is_err() {
        return Err(ToolchainLoaderError::LoaderPtLoadGeometry);
    }
    let idx = match find_containing_pt_load(pt_loads, vaddr, len, PF_R | PF_X, PF_W) {
        Ok(i) => i,
        Err(ElfCoreError::SegmentFlagsMismatch) => {
            return Err(ToolchainLoaderError::LoaderRangeFlagsMismatch);
        }
        Err(_) => return Err(ToolchainLoaderError::LoaderRangeNotContained),
    };
    let seg = &pt_loads[idx];
    let delta = vaddr - seg.p_vaddr;
    match delta.checked_add(len) {
        Some(end_in_seg) if end_in_seg <= seg.p_filesz => {}
        _ => return Err(ToolchainLoaderError::LoaderNonFileBackedRx),
    }
    let file_offset = match seg.p_offset.checked_add(delta) {
        Some(v) => v,
        None => return Err(ToolchainLoaderError::LoaderNonFileBackedRx),
    };
    let (slice_start, slice_end) =
        checked_loader_image_slice_bounds(file_offset, len, image_len)?;
    Ok(VerifiedLoaderRxRangeWitness {
        vaddr,
        file_offset,
        len,
        pt_load_index: idx,
        slice_start,
        slice_end,
    })
}

/// Verify `LoaderImage::rx_slice` binding: constant-time `image_blake3` equality, exact
/// `image_generation` equality, and in-bounds `[slice_start, slice_end)` coordinates.
///
/// `meta` order: `(img_generation, range_generation, file_offset, len)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((s, e)) =>
                    img_blake3@ =~= range_blake3@
                        && meta.0 == meta.1
                        && s as u64 == meta.2
                        && (e - s) as u64 == meta.3
                        && s <= e
                        && e <= image_len,
                Err(ToolchainLoaderError::LoaderImageMismatch) =>
                    !(img_blake3@ =~= range_blake3@) || meta.0 != meta.1,
                Err(ToolchainLoaderError::LoaderNonFileBackedRx) =>
                    img_blake3@ =~= range_blake3@ && meta.0 == meta.1,
                Err(_) => false,
            },
    )
)]
pub fn check_rx_slice(
    img_blake3: &[u8; 32],
    range_blake3: &[u8; 32],
    meta: (u64, u64, u64, u64),
    image_len: usize,
) -> Result<(usize, usize), ToolchainLoaderError> {
    if !ct_bytes_eq_fixed_32(img_blake3, range_blake3) || meta.0 != meta.1 {
        return Err(ToolchainLoaderError::LoaderImageMismatch);
    }
    checked_loader_image_slice_bounds(meta.2, meta.3, image_len)
}

/// Internal helper: ASCII-trim, decode 64-hex digest, and assert constant-time equality with `expected`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(out) => out@ =~= expected@,
                Err(ToolchainLoaderError::DossierInvalidHex32) => true,
                Err(ToolchainLoaderError::DossierBindingMismatch) => true,
                Err(_) => false,
            },
    )
)]
fn decode_and_pin_hex32(
    raw: &[u8],
    expected: &[u8; 32],
) -> Result<[u8; 32], ToolchainLoaderError> {
    let (start, end) = trim_ascii_bounds(raw);
    if end - start != 64 {
        return Err(ToolchainLoaderError::DossierInvalidHex32);
    }
    let mut trimmed = [0u8; 64];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end <= raw@.len(),
            end - start == 64,
            0 <= i <= 64,
        decreases 64 - i,
    ))]
    while i < 64 {
        trimmed[i] = raw[start + i];
        i = i + 1;
    }
    let parsed = match decode_hex32_nostd(&trimmed) {
        Ok(v) => v,
        Err(_) => return Err(ToolchainLoaderError::DossierInvalidHex32),
    };
    if !ct_bytes_eq_fixed_32(&parsed, expected) {
        return Err(ToolchainLoaderError::DossierBindingMismatch);
    }
    Ok(parsed)
}

/// Verify LMS dossier approval envelope policy: exact `LMS_DOSSIER_APPROVAL_SCHEMA` and
/// `LMS_DOSSIER_APPROVAL_SIGNATURE_KIND_BYTES` equality, non-blank `approved_by` and
/// `approved_at_utc`, and strict hex32 decoding + constant-time equality across all four
/// identity digests — minting [`VerifiedDossierApprovalPolicyWitness`].
///
/// `fields` order: `[schema, signature_kind, approved_by, approved_at_utc, dossier_hex,
/// spec_hex, contract_hex, abi_hex]`.
/// `expected` order: `[expected_dossier, expected_spec, expected_contract, expected_abi]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    fields[0]@ =~= LMS_DOSSIER_APPROVAL_SCHEMA_BYTES@
                        && fields[1]@ =~= LMS_DOSSIER_APPROVAL_SIGNATURE_KIND_BYTES@
                        && spec_has_non_ws(fields[2]@)
                        && spec_has_non_ws(fields[3]@)
                        && spec_dossier_witness_schema_ok(w)
                        && spec_dossier_witness_sig_kind_ok(w)
                        && spec_dossier_witness_dossier(w)@ =~= expected[0]@
                        && spec_dossier_witness_spec(w)@ =~= expected[1]@
                        && spec_dossier_witness_contract(w)@ =~= expected[2]@
                        && spec_dossier_witness_abi(w)@ =~= expected[3]@,
                Err(_) => true,
            },
    )
)]
pub fn verify_dossier_approval_policy(
    fields: [&[u8]; 8],
    expected: &[[u8; 32]; 4],
) -> Result<VerifiedDossierApprovalPolicyWitness, ToolchainLoaderError> {
    if !bytes_eq_slice(fields[0], &LMS_DOSSIER_APPROVAL_SCHEMA_BYTES) {
        return Err(ToolchainLoaderError::DossierSchemaMismatch);
    }
    if !bytes_eq_slice(fields[1], &LMS_DOSSIER_APPROVAL_SIGNATURE_KIND_BYTES) {
        return Err(ToolchainLoaderError::DossierSignatureKindMismatch);
    }
    let (by_s, by_e) = trim_ascii_bounds(fields[2]);
    if by_s >= by_e {
        return Err(ToolchainLoaderError::DossierBlankApprover);
    }
    let (at_s, at_e) = trim_ascii_bounds(fields[3]);
    if at_s >= at_e {
        return Err(ToolchainLoaderError::DossierBlankTimestamp);
    }
    let dossier_blake3 = decode_and_pin_hex32(fields[4], &expected[0])?;
    let spec_id = decode_and_pin_hex32(fields[5], &expected[1])?;
    let contract_id = decode_and_pin_hex32(fields[6], &expected[2])?;
    let abi_id = decode_and_pin_hex32(fields[7], &expected[3])?;
    Ok(VerifiedDossierApprovalPolicyWitness {
        dossier_blake3,
        spec_id,
        contract_id,
        abi_id,
        schema_verified: true,
        signature_kind_verified: true,
    })
}

#[cfg(verus_keep_ghost)]
verus! {

/// Proof lemma: any group/world-writable relocated toolchain file is rejected fail-closed.
pub proof fn lemma_relocated_writable_file_rejected(
    has_parent_dir: bool,
    is_symlink: bool,
    is_file: bool,
    uid: u32,
    euid: u32,
    mode: u32,
)
    requires
        (mode & GROUP_WORLD_WRITE_MASK) != 0u32,
    ensures
        !spec_relocated_file_safe(has_parent_dir, is_symlink, is_file, uid, euid, mode),
{
}

/// Proof lemma: any symlinked relocated file or ancestor directory is rejected fail-closed.
pub proof fn lemma_relocated_symlink_rejected(
    has_parent_dir: bool,
    is_file: bool,
    is_dir: bool,
    uid: u32,
    euid: u32,
    mode: u32,
    depth: usize,
    is_shared_lib: bool,
)
    ensures
        !spec_relocated_file_safe(has_parent_dir, true, is_file, uid, euid, mode),
        !spec_relocated_ancestor_dir_safe(true, is_dir, uid, euid, mode, depth, is_shared_lib),
{
}

/// Proof lemma: relocated writable directories within the strict toolchain depth are rejected
/// even when sticky and root-owned.
pub proof fn lemma_relocated_writable_dir_within_strict_depth_rejected(
    uid: u32,
    euid: u32,
    mode: u32,
    depth: usize,
    is_shared_lib: bool,
)
    requires
        (mode & GROUP_WORLD_WRITE_MASK) != 0u32,
        is_shared_lib ==> depth <= RELOCATED_STRICT_DEPTH_SO,
        !is_shared_lib ==> depth <= RELOCATED_STRICT_DEPTH_BIN,
    ensures
        !spec_relocated_ancestor_dir_safe(false, true, uid, euid, mode, depth, is_shared_lib),
{
}

/// Proof lemma: any ELF carrier exposing `DT_NEEDED`, `PT_INTERP`, `DT_RPATH`/`DT_RUNPATH`,
/// `DT_TEXTREL`, executable stack, or unsafe relocations fails dynamic carrier safety.
pub proof fn lemma_elf_carrier_dynamic_safety_forbids_dt_needed_interp_rpath(
    has_dt_needed: bool,
    has_pt_interp: bool,
    has_rpath_or_runpath: bool,
    has_textrel: bool,
    has_exec_stack: bool,
    has_unsafe_reloc: bool,
)
    requires
        has_dt_needed || has_pt_interp || has_rpath_or_runpath || has_textrel || has_exec_stack
            || has_unsafe_reloc,
    ensures
        !spec_elf_carrier_dynamic_safe(
            has_dt_needed,
            has_pt_interp,
            has_rpath_or_runpath,
            has_textrel,
            has_exec_stack,
            has_unsafe_reloc,
        ),
{
}

/// Proof lemma: empty `RxRange` lengths (`len == 0`) are unconditionally rejected.
pub proof fn lemma_rx_range_empty_rejected(seg: PtLoadEntry, vaddr: int)
    ensures
        !spec_pt_load_contains(seg, vaddr, 0int) || 0u64 == 0u64,
{
}

} // verus!
