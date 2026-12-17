//! Native `.npkg` container loader, verifier, keyless BLAKE3 pinning, post-quantum
//! SP 800-208 LMS (`LMS_SHAKE_M32_H5` / `LMS_SHAKE_M32_H10`) authentication, and
//! deterministic multi-ISA host dispatch for `noble-embed`.
//!
//! Supports BOTH single-ISA v1 `.npkg` containers AND multi-ISA fat `.npkg` bundles
//! (`x86_64-avx512vl`, `x86_64-avx2`, `x86_64-baseline`, `aarch64-neon`, `wasm32`)
//! sharing ONE canonical `spec_id` and `contract_id`.
//!
//! With `std`, the hosted loader checks the ELF view and authenticates the selected
//! symbols. Without `std`, [`verify_npkg_bytes_nostd`] authenticates a container via
//! [`NpkgCoreAuth`]; it does not resolve dynamic exports or parse v2 symbol pins.
//!
//! Hosted loader invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digest,
//!   binding, serialization-check, or admission functions.
//! - Closed enums (`TargetArch`, `IsaProfile`, `EmbedAuthPolicy`, `NpkgLmsSignatureKind`).
//! - Private-constructor, ZERO-`Deserialize`, ZERO-`Default` witness type [`VerifiedNpkgBinding`].
//! - Strict duplicate-key-rejecting JSON parsing (`E_EMBED_DUPLICATE_JSON_KEY`) on all JSON inputs.
//! - Enforces `unverified_text_bytes == 0` across every native executable slice.
//! - A dynamic ELF payload must export exactly its slice's symbols, as the dynamic loader
//!   resolves them through `PT_DYNAMIC` and `DT_HASH` (plus noble-pcc's `.dynsym` section
//!   cross-check on x86-64 payloads that carry that section).

#[cfg(feature = "std")]
use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::ToString,
    vec,
};
use alloc::{format, string::String, vec::Vec};
use core::fmt;

#[cfg(feature = "std")]
use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
#[cfg(feature = "std")]
use noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only;
#[cfg(feature = "std")]
use noble_pcc::pqc_lms::{
    encode_hex, verify_lms_signature, LmsPublicKey, LmsSignature, LmsTreeHeight,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};
use noble_verify_core::npkg_core::{
    canonical_npkg_lms_signing_message as core_canonical_npkg_lms_signing_message,
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgFatLayoutMode,
    NpkgLmsSigningInputs as CoreNpkgLmsSigningInputs,
};
pub use noble_verify_core::npkg_core::{
    NpkgAuthVerdict, NpkgContainerFormat, NpkgContainerView, NpkgCoreAuth, NpkgCoreError,
    NpkgCoreErrorKind, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatSliceRecord, NpkgFlatSymbolEntry,
    NpkgStructuralView,
};
pub use noble_verify_core::npkg_recipe::{
    diff_npkg_provenance, evaluate_npkg_upgrade_gate, NpkgCompactWitnessKind,
    NpkgCompactWitnessTrustRole, NpkgCompactWitnessV1, NpkgRecipeError, NpkgRecipeProvenanceV1,
    NpkgSemanticDiff, NpkgSliceRecipeEntry, NpkgSliceSemanticDiff, NpkgUpgradeDecision,
    E_NPKG_RECIPE_DIGEST_MISMATCH, E_NPKG_RECIPE_MISSING_FIELD, E_NPKG_RECIPE_SLICE_MISMATCH,
    E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
};
pub use noble_verify_core::ports::{
    ArtifactByteSourcePort, HashKernelPort, LmsVerifierPort, MonotonicClockPort, NpkgVerifierPort,
    RustHashKernel, RustLmsVerifier, RustNpkgVerifier,
};
use noble_verify_core::pqc_lms::{ct_root_eq, encode_hex as core_encode_hex};
use serde::{Deserialize, Serialize};

#[cfg(feature = "std")]
use crate::loader_view::{has_dynsym_section, verify_dynamic_exports, ExpectedExport};
use crate::EmbedError;
#[cfg(feature = "std")]
use crate::{
    canonical_boundary_package_signing_message, decode_hex_32,
    load_admitted_boundary_package_pinned, parse_strict_json_object, read_i64_le, read_u16_le,
    read_u32_le, read_u64_le, BoundaryPackageSigningInputs, ContractPin,
    UntrustedBoundaryPackageLmsEnvelope, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
    BOUNDARY_PACKAGE_SCHEMA,
};

pub const NPKG_MAGIC: [u8; 8] = *b"NPKG\x01\x00\x00\x00";
pub const NPKG_VERSION: u32 = 1;
pub const NPKG_HEADER_SIZE: usize = 512;
pub const NPKG_HEADER_HASH_COVERED: usize = 480;
pub const NPKG_PAGE_SIZE: u64 = 4096;
pub const NPKG_SYMTAB_ENTRY_SIZE: usize = 128;
pub const NPKG_SYM_NAME_MAX: usize = 64;
pub const NPKG_SYM_ISA_MAX: usize = 48;
pub const NPKG_MAX_SYMBOLS: u32 = 4096;
pub const NPKG_MAX_METADATA_BYTES: u64 = 16 * 1024 * 1024;
pub const NPKG_MAX_FILE_BYTES: u64 = 256 * 1024 * 1024;
pub const NPKG_MAX_ISA_SLICES: usize = 16;

pub const NPKG_FLAG_HAS_EXEC_TEXT: u32 = 1 << 0;
pub const NPKG_FLAG_HAS_WITNESS: u32 = 1 << 1;
pub const NPKG_FLAG_HAS_APPROVAL: u32 = 1 << 2;
pub const NPKG_FLAG_ELF_EXEC: u32 = 1 << 3;
pub const NPKG_FLAG_ELF_DYN: u32 = 1 << 4;
pub const NPKG_FLAG_FAT_MULTI_ISA: u32 = 1 << 5;
pub const NPKG_KNOWN_FLAGS_MASK: u32 = NPKG_FLAG_HAS_EXEC_TEXT
    | NPKG_FLAG_HAS_WITNESS
    | NPKG_FLAG_HAS_APPROVAL
    | NPKG_FLAG_ELF_EXEC
    | NPKG_FLAG_ELF_DYN
    | NPKG_FLAG_FAT_MULTI_ISA;

pub const NPKG_FAT_METADATA_SCHEMA: &str = "npkg-fat-metadata/v1";
pub const NFAT_PAYLOAD_MAGIC: [u8; 8] = *b"NFAT\x01\x00\x00\x00";
pub const NFAT_PAYLOAD_HEADER_SIZE: usize = 16;
pub const NFAT_SLICE_RECORD_SIZE: usize = 64;

/// Consumer pin manifest read by [`parse_pinned_spec_manifest_for_embed`]; the same file
/// `noble-witness-check verify-npkg --pinned-spec-manifest` reads.
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA: &str = "noble-pinned-spec-manifest/v2";
/// Superseded pin schema without per-symbol offsets; rejected with
/// `E_EMBED_PINNED_SPEC_V1_REJECTED`.
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1: &str = "noble-pinned-spec-manifest/v1";
pub const NPKG_LMS_SIGNING_DOMAIN: &str = "noble-lms-npkg/v1";
pub const NPKG_LMS_ENVELOPE_SCHEMA: &str = "noble-lms-npkg-envelope/v1";
pub const LMS_H10_NPKG_SIGNATURE_KIND: &str = "lms_shake_m32_h10_cnsa2";

/// Explicit non-certificate distribution tier: the producer publishes bytes whose identities a
/// consumer pins, but attaches no theorem, replay receipt or semantic-admission claim.
pub const NPKG_AUTHENTICATED_BYTES_TIER: &str = "AUTHENTICATED_BYTES";

pub const ELF_MACHINE_X86_64: u16 = 62;
pub const ELF_MACHINE_AARCH64: u16 = 183;
pub const ELF_MACHINE_RISCV: u16 = 243;
pub const WASM_BINARY_MAGIC: [u8; 8] = [0x00, b'a', b's', b'm', 0x01, 0x00, 0x00, 0x00];

#[cfg(feature = "std")]
const ELF_MAGIC_BYTES: [u8; 4] = [0x7f, b'E', b'L', b'F'];
#[cfg(feature = "std")]
const ELF_ET_EXEC: u16 = 2;
#[cfg(feature = "std")]
const ELF_ET_DYN: u16 = 3;
#[cfg(feature = "std")]
const ELF_PT_LOAD: u32 = 1;
#[cfg(feature = "std")]
const ELF_PT_DYNAMIC: u32 = 2;
#[cfg(feature = "std")]
const ELF_PT_INTERP: u32 = 3;
#[cfg(feature = "std")]
const ELF_PF_X: u32 = 0x1;
#[cfg(feature = "std")]
const ELF_PF_W: u32 = 0x2;
#[cfg(feature = "std")]
const ELF_DT_NULL: i64 = 0;
#[cfg(feature = "std")]
const ELF_DT_NEEDED: i64 = 1;
#[cfg(feature = "std")]
const ELF_DT_PLTRELSZ: i64 = 2;
#[cfg(feature = "std")]
const ELF_DT_PLTGOT: i64 = 3;
#[cfg(feature = "std")]
const ELF_DT_RELA: i64 = 7;
#[cfg(feature = "std")]
const ELF_DT_INIT: i64 = 12;
#[cfg(feature = "std")]
const ELF_DT_FINI: i64 = 13;
#[cfg(feature = "std")]
const ELF_DT_REL: i64 = 17;
#[cfg(feature = "std")]
const ELF_DT_PLTREL: i64 = 20;
#[cfg(feature = "std")]
const ELF_DT_TEXTREL: i64 = 22;
#[cfg(feature = "std")]
const ELF_DT_JMPREL: i64 = 23;
#[cfg(feature = "std")]
const ELF_DT_BIND_NOW: i64 = 24;
#[cfg(feature = "std")]
const ELF_DT_INIT_ARRAY: i64 = 25;
#[cfg(feature = "std")]
const ELF_DT_FINI_ARRAY: i64 = 26;
#[cfg(feature = "std")]
const ELF_DT_FLAGS: i64 = 30;
#[cfg(feature = "std")]
const ELF_DT_PREINIT_ARRAY: i64 = 32;
#[cfg(feature = "std")]
const ELF_DT_PREINIT_ARRAYSZ: i64 = 33;
#[cfg(feature = "std")]
const ELF_DT_RELRSZ: i64 = 35;
#[cfg(feature = "std")]
const ELF_DT_RELR: i64 = 36;
#[cfg(feature = "std")]
const ELF_DT_RELRENT: i64 = 37;
#[cfg(feature = "std")]
const ELF_DT_DEPAUDIT: i64 = 0x6fff_fefb;
#[cfg(feature = "std")]
const ELF_DT_AUDIT: i64 = 0x6fff_fefc;
#[cfg(feature = "std")]
const ELF_DT_FLAGS_1: i64 = 0x6fff_fffb;
#[cfg(feature = "std")]
const ELF_DT_AUXILIARY: i64 = 0x7fff_fffd;
#[cfg(feature = "std")]
const ELF_DT_FILTER: i64 = 0x7fff_ffff;
#[cfg(feature = "std")]
const MAX_ELF_PHDRS: usize = 128;
#[cfg(feature = "std")]
const MAX_EXEC_GAP_PADDING_BYTES: usize = 63;
#[cfg(feature = "std")]
const MAX_DYNSYM_TEXT_BYTES: usize = 262_144;
#[cfg(feature = "std")]
const ARM64_NOP_BYTES: [u8; 4] = [0x1f, 0x20, 0x03, 0xd5];
#[cfg(feature = "std")]
const RV64_NOP_BYTES: [u8; 4] = [0x13, 0x00, 0x00, 0x00];

/// Closed target architecture enum for `.npkg` ISA slices (zero catch-all wildcards).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum TargetArch {
    #[serde(rename = "x86_64")]
    X86_64,
    #[serde(rename = "aarch64")]
    Aarch64,
    #[serde(rename = "wasm32")]
    Wasm32,
    #[serde(rename = "riscv64")]
    Riscv64,
}

impl TargetArch {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Wasm32 => "wasm32",
            Self::Riscv64 => "riscv64",
        }
    }

    pub const fn expected_elf_machine(self) -> Option<u16> {
        match self {
            Self::X86_64 => Some(ELF_MACHINE_X86_64),
            Self::Aarch64 => Some(ELF_MACHINE_AARCH64),
            Self::Wasm32 => None,
            Self::Riscv64 => Some(ELF_MACHINE_RISCV),
        }
    }
}

impl fmt::Display for TargetArch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Closed ISA profile enum supported in `.npkg` containers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum IsaProfile {
    #[serde(rename = "x86_64-avx512vl")]
    X86_64Avx512Vl,
    #[serde(rename = "x86_64-avx2")]
    X86_64Avx2,
    #[serde(rename = "x86_64-baseline")]
    X86_64Baseline,
    #[serde(rename = "aarch64-neon")]
    Aarch64Neon,
    #[serde(rename = "wasm32")]
    Wasm32,
    #[serde(rename = "riscv64")]
    Riscv64,
}

impl IsaProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64Avx512Vl => "x86_64-avx512vl",
            Self::X86_64Avx2 => "x86_64-avx2",
            Self::X86_64Baseline => "x86_64-baseline",
            Self::Aarch64Neon => "aarch64-neon",
            Self::Wasm32 => "wasm32",
            Self::Riscv64 => "riscv64",
        }
    }

    pub const fn wire_id(self) -> u32 {
        match self {
            Self::X86_64Avx512Vl => 1,
            Self::X86_64Avx2 => 2,
            Self::X86_64Baseline => 3,
            Self::Aarch64Neon => 4,
            Self::Wasm32 => 5,
            Self::Riscv64 => 6,
        }
    }

    pub const fn from_wire_id(id: u32) -> Option<Self> {
        match id {
            1 => Some(Self::X86_64Avx512Vl),
            2 => Some(Self::X86_64Avx2),
            3 => Some(Self::X86_64Baseline),
            4 => Some(Self::Aarch64Neon),
            5 => Some(Self::Wasm32),
            6 => Some(Self::Riscv64),
            _ => None,
        }
    }

    pub const fn target_arch(self) -> TargetArch {
        match self {
            Self::X86_64Avx512Vl | Self::X86_64Avx2 | Self::X86_64Baseline => TargetArch::X86_64,
            Self::Aarch64Neon => TargetArch::Aarch64,
            Self::Wasm32 => TargetArch::Wasm32,
            Self::Riscv64 => TargetArch::Riscv64,
        }
    }

    pub const fn priority_rank(self) -> u32 {
        match self {
            Self::X86_64Avx512Vl => 300,
            Self::X86_64Avx2 => 200,
            Self::X86_64Baseline => 100,
            Self::Aarch64Neon => 200,
            Self::Wasm32 => 100,
            Self::Riscv64 => 100,
        }
    }

    pub fn parse_strict(raw: &str) -> Option<Self> {
        match raw {
            "x86_64-avx512vl" => Some(Self::X86_64Avx512Vl),
            "x86_64-avx2" => Some(Self::X86_64Avx2),
            "x86_64-baseline" => Some(Self::X86_64Baseline),
            "aarch64-neon" => Some(Self::Aarch64Neon),
            "wasm32" => Some(Self::Wasm32),
            "riscv64" => Some(Self::Riscv64),
            _ => None,
        }
    }

    pub fn parse_v1_compatible(raw: &str) -> Option<Self> {
        if let Some(exact) = Self::parse_strict(raw) {
            return Some(exact);
        }
        let mut parts = raw.split('+');
        let arch = parts.next()?;
        match arch {
            "x86_64" => {
                let mut need_avx2 = false;
                let mut need_avx512 = false;
                for feat in parts {
                    match feat {
                        "avx512f" | "avx512vl" | "avx512bw" | "avx512dq" => {
                            need_avx512 = true;
                            need_avx2 = true;
                        }
                        "avx2" | "bmi1" | "bmi2" | "fma" => {
                            need_avx2 = true;
                        }
                        "sse2" | "sse4.1" | "sse4.2" | "baseline" => {}
                        _ => return None,
                    }
                }
                if need_avx512 {
                    Some(Self::X86_64Avx512Vl)
                } else if need_avx2 {
                    Some(Self::X86_64Avx2)
                } else {
                    Some(Self::X86_64Baseline)
                }
            }
            "aarch64" => {
                for feat in parts {
                    match feat {
                        "neon" | "asimd" | "sha3" | "aes" => {}
                        _ => return None,
                    }
                }
                Some(Self::Aarch64Neon)
            }
            "wasm32" => {
                for feat in parts {
                    match feat {
                        "simd128" | "mvp" => {}
                        _ => return None,
                    }
                }
                Some(Self::Wasm32)
            }
            "riscv64" => {
                for feat in parts {
                    match feat {
                        "im" | "ima" | "imafdc" | "gc" | "m" | "a" | "f" | "d" | "c" => {}
                        _ => return None,
                    }
                }
                Some(Self::Riscv64)
            }
            _ => None,
        }
    }
}

impl fmt::Display for IsaProfile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Host CPU/runtime ISA capabilities used for deterministic `.npkg` slice dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostIsaCaps {
    pub arch: TargetArch,
    pub x86_64_avx2: bool,
    pub x86_64_avx512vl: bool,
    pub aarch64_neon: bool,
}

impl HostIsaCaps {
    pub const fn x86_64_baseline() -> Self {
        Self {
            arch: TargetArch::X86_64,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn x86_64_avx2() -> Self {
        Self {
            arch: TargetArch::X86_64,
            x86_64_avx2: true,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn x86_64_avx512vl() -> Self {
        Self {
            arch: TargetArch::X86_64,
            x86_64_avx2: true,
            x86_64_avx512vl: true,
            aarch64_neon: false,
        }
    }

    pub const fn aarch64_neon() -> Self {
        Self {
            arch: TargetArch::Aarch64,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: true,
        }
    }

    pub const fn aarch64_no_neon() -> Self {
        Self {
            arch: TargetArch::Aarch64,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn wasm32() -> Self {
        Self {
            arch: TargetArch::Wasm32,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn riscv64() -> Self {
        Self {
            arch: TargetArch::Riscv64,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    /// Safe runtime host capability detection (`#![forbid(unsafe_code)]`, `std`) or
    /// compile-time target capability detection (`#![no_std]`).
    pub fn detect_current_host() -> Self {
        #[cfg(all(feature = "std", target_arch = "x86_64"))]
        {
            let avx2 =
                std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("bmi1");
            let avx512vl = avx2
                && std::is_x86_feature_detected!("avx512f")
                && std::is_x86_feature_detected!("avx512vl");
            Self {
                arch: TargetArch::X86_64,
                x86_64_avx2: avx2,
                x86_64_avx512vl: avx512vl,
                aarch64_neon: false,
            }
        }
        #[cfg(all(not(feature = "std"), target_arch = "x86_64"))]
        {
            let avx2 = cfg!(all(target_feature = "avx2", target_feature = "bmi1"));
            let avx512vl =
                avx2 && cfg!(all(target_feature = "avx512f", target_feature = "avx512vl"));
            Self {
                arch: TargetArch::X86_64,
                x86_64_avx2: avx2,
                x86_64_avx512vl: avx512vl,
                aarch64_neon: false,
            }
        }
        #[cfg(all(feature = "std", target_arch = "aarch64"))]
        {
            let neon = std::arch::is_aarch64_feature_detected!("neon");
            Self {
                arch: TargetArch::Aarch64,
                x86_64_avx2: false,
                x86_64_avx512vl: false,
                aarch64_neon: neon,
            }
        }
        #[cfg(all(not(feature = "std"), target_arch = "aarch64"))]
        {
            let neon = cfg!(target_feature = "neon");
            Self {
                arch: TargetArch::Aarch64,
                x86_64_avx2: false,
                x86_64_avx512vl: false,
                aarch64_neon: neon,
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            Self::wasm32()
        }
        #[cfg(target_arch = "riscv64")]
        {
            Self::riscv64()
        }
        #[cfg(not(any(
            target_arch = "x86_64",
            target_arch = "aarch64",
            target_arch = "wasm32",
            target_arch = "riscv64"
        )))]
        {
            Self::wasm32()
        }
    }

    /// Exhaustive compatibility check between host capabilities and an [`IsaProfile`].
    pub const fn supports(self, profile: IsaProfile) -> bool {
        match profile {
            IsaProfile::X86_64Avx512Vl => {
                matches!(self.arch, TargetArch::X86_64) && self.x86_64_avx2 && self.x86_64_avx512vl
            }
            IsaProfile::X86_64Avx2 => matches!(self.arch, TargetArch::X86_64) && self.x86_64_avx2,
            IsaProfile::X86_64Baseline => matches!(self.arch, TargetArch::X86_64),
            IsaProfile::Aarch64Neon => {
                matches!(self.arch, TargetArch::Aarch64) && self.aarch64_neon
            }
            IsaProfile::Wasm32 => matches!(self.arch, TargetArch::Wasm32),
            IsaProfile::Riscv64 => matches!(self.arch, TargetArch::Riscv64),
        }
    }
}

/// One consumer-pinned exported symbol under [`EmbedAuthPolicy::KeylessPinnedSpec`]: the exact
/// executable bytes and where they sit.
///
/// `exec_offset` counts from the start of the selected ISA slice's `exec_text`; in a single-ISA
/// package that equals the absolute `exec_text` offset, so one pin file fits both a single-ISA
/// package and the same code inside a fat package's slice. Offsets are pinned because composed
/// kernels reach each other through relative `call rel32` displacements: identical symbol bytes
/// moved by inserted alignment padding would land those calls mid-function.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PinnedSymbolCode {
    /// BLAKE3 of the symbol's exact executable bytes (`artifact_blake3` in the v2 manifest).
    pub text_blake3: [u8; 32],
    /// Byte offset of the symbol from the start of the selected slice's `exec_text`.
    pub exec_offset: u32,
}

/// The evidence a successfully loaded [`VerifiedNpkgBinding`] carries. There is exactly one
/// variant: `noble-embed` checks container integrity, a caller pin or an SP 800-208 signature,
/// per-symbol bytes/offsets and complete native symbol-span coverage. It does not replay a
/// kernel, admit a statement, or prove a compilation/refinement relation, so no stronger depth
/// is representable here. A `verification_tier` string inside package metadata is a
/// self-declaration: it is exposed only through `declared_verification_tier()` and never
/// becomes evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum NpkgEvidenceDepth {
    #[serde(rename = "AUTHENTICATED_BYTES")]
    AuthenticatedBytes,
}

impl NpkgEvidenceDepth {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AuthenticatedBytes => NPKG_AUTHENTICATED_BYTES_TIER,
        }
    }
}

/// Recomputed byte coverage of one native `.npkg` slice's `exec_text`.
///
/// `symbol_bytes` counts bytes attributed to verified symbol spans; `padding_bytes` counts
/// bounded architecture-specific alignment padding between/after those spans. `unverified_bytes`
/// counts executable bytes that belong to neither, and is always `0` in a successfully verified
/// package. Coverage is a fact about byte attribution only: it is NOT proof verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgSpanCoverage {
    exec_text_bytes: u64,
    symbol_bytes: u64,
    padding_bytes: u64,
    unverified_bytes: u64,
}

impl VerifiedNpkgSpanCoverage {
    pub const fn exec_text_bytes(&self) -> u64 {
        self.exec_text_bytes
    }

    pub const fn symbol_bytes(&self) -> u64 {
        self.symbol_bytes
    }

    pub const fn padding_bytes(&self) -> u64 {
        self.padding_bytes
    }

    pub const fn unverified_bytes(&self) -> u64 {
        self.unverified_bytes
    }

    pub const fn complete(&self) -> bool {
        self.unverified_bytes == 0
    }
}

/// Closed authentication policy for native `.npkg` admission in `noble-embed`.
///
/// Unauthenticated loading is statically unrepresentable.
#[cfg(feature = "std")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EmbedAuthPolicy {
    /// Keyless verification (zero keys, zero ceremony). Pins the container `spec_id` and, for
    /// every symbol the selected host slice exports, its exact code bytes and slice-relative
    /// offset. A keyless package carries no signature and its other digests can be recomputed by
    /// whoever builds it, so these consumer pins are what authenticate the code; the `spec_id`
    /// check only matches a public label. [`parse_pinned_spec_manifest_for_embed`] builds this
    /// from the same `noble-pinned-spec-manifest/v2` file as
    /// `noble-witness-check verify-npkg --pinned-spec-manifest`.
    KeylessPinnedSpec {
        expected_spec_id: [u8; 32],
        expected_symbols: BTreeMap<String, PinnedSymbolCode>,
    },
    /// Identical keyless byte authentication, carrying a v2 pin file that declares symbol
    /// receipts (`witness: "symbol_receipts"`) and their bundle BLAKE3. `noble-embed` does not
    /// parse receipts: the declaration is recorded on the binding and changes nothing about the
    /// evidence depth, which stays [`NpkgEvidenceDepth::AuthenticatedBytes`].
    KeylessPinnedSpecWithReceipts {
        expected_spec_id: [u8; 32],
        expected_symbols: BTreeMap<String, PinnedSymbolCode>,
        declared_symbol_receipts_blake3: [u8; 32],
    },
    /// Post-quantum NIST SP 800-208 LMS (`LMS_SHAKE_M32_H5` or `LMS_SHAKE_M32_H10` +
    /// `LMOTS_SHAKE_N32_W8`) verification against a caller-pinned public key.
    /// Zero classical Ed25519/RSA/ECDSA.
    ///
    /// The `.npkg` approval section may hold a `noble-lms-npkg-envelope/v1` (signs every container
    /// digest); a bare `noble-lms-boundary-package-envelope/v1`, as the release packer writes it
    /// (signs the ELF payload, the identities, the executable text and the static stack bound;
    /// single-ISA only); or a full `boundary-package/v1` document (single-ISA only).
    PinnedLmsPublicKey(LmsPublicKey),
}

#[cfg(feature = "std")]
fn keyless_policy_parts(
    auth: &EmbedAuthPolicy,
) -> Option<(
    &[u8; 32],
    &BTreeMap<String, PinnedSymbolCode>,
    Option<[u8; 32]>,
)> {
    match auth {
        EmbedAuthPolicy::KeylessPinnedSpec {
            expected_spec_id,
            expected_symbols,
        } => Some((expected_spec_id, expected_symbols, None)),
        EmbedAuthPolicy::KeylessPinnedSpecWithReceipts {
            expected_spec_id,
            expected_symbols,
            declared_symbol_receipts_blake3,
        } => Some((
            expected_spec_id,
            expected_symbols,
            Some(*declared_symbol_receipts_blake3),
        )),
        EmbedAuthPolicy::PinnedLmsPublicKey(_) => None,
    }
}

/// Closed enum of permitted SP 800-208 LMS signature kinds for `.npkg` envelopes.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgLmsSignatureKind {
    LmsShakeM32H5Cnsa2,
    LmsShakeM32H10Cnsa2,
}

#[cfg(feature = "std")]
impl NpkgLmsSignatureKind {
    pub fn parse_strict(raw: &str) -> Result<Self, EmbedError> {
        match raw {
            LMS_DOSSIER_APPROVAL_SIGNATURE_KIND => Ok(Self::LmsShakeM32H5Cnsa2),
            LMS_H10_NPKG_SIGNATURE_KIND => Ok(Self::LmsShakeM32H10Cnsa2),
            other => Err(EmbedError::new(
                "E_EMBED_LMS_INVALID_ENVELOPE",
                format!(
                    "unsupported LMS signature_kind `{other}` (only SP 800-208 `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}` or `{LMS_H10_NPKG_SIGNATURE_KIND}` permitted)"
                ),
            )),
        }
    }

    pub const fn expected_tree_height(self) -> LmsTreeHeight {
        match self {
            Self::LmsShakeM32H5Cnsa2 => LmsTreeHeight::H5,
            Self::LmsShakeM32H10Cnsa2 => LmsTreeHeight::H10,
        }
    }

    pub const fn auth_mode_label(self) -> &'static str {
        match self {
            Self::LmsShakeM32H5Cnsa2 => "pinned_lms_h5",
            Self::LmsShakeM32H10Cnsa2 => "pinned_lms_h10",
        }
    }
}

/// All 9 fields cryptographically bound by the `"noble-lms-npkg/v1"` LMS signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputs {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub is_fat_multi_isa: bool,
}

/// Computes the canonical domain-separated `"noble-lms-npkg/v1"` signing message
/// (fixed 283 bytes, strictly `<= LMS_MAX_MSG_BYTES`) binding ALL 9 container identity
/// and integrity fields with ZERO `..` wildcards.
pub fn canonical_npkg_lms_signing_message(inputs: &NpkgLmsSigningInputs) -> Vec<u8> {
    let NpkgLmsSigningInputs {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        metadata_blake3,
        symtab_blake3,
        witness_blake3,
        is_fat_multi_isa,
    } = *inputs;
    let layout = if is_fat_multi_isa {
        NpkgFatLayoutMode::FatMultiIsa
    } else {
        NpkgFatLayoutMode::SingleIsa
    };
    core_canonical_npkg_lms_signing_message(&CoreNpkgLmsSigningInputs {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        metadata_blake3,
        symtab_blake3,
        witness_blake3,
        layout,
    })
}

/// Untrusted JSON wire representation of a `"noble-lms-npkg-envelope/v1"` approval section.
/// Strictly `#[serde(deny_unknown_fields)]`, ZERO `#[serde(default)]`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedNpkgLmsEnvelope {
    pub schema: String,
    pub signature_kind: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_text_blake3: String,
    pub metadata_blake3: String,
    pub symtab_blake3: String,
    pub witness_blake3: String,
    pub is_fat_multi_isa: bool,
    pub lms_pubkey_hex: String,
    pub lms_leaf_index_q: u32,
    pub lms_signature_hex: String,
}

#[cfg(feature = "std")]
fn default_none<T>() -> Option<T> {
    None
}

#[cfg(feature = "std")]
fn default_empty_vec<T>() -> Vec<T> {
    Vec::new()
}

#[cfg(feature = "std")]
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedPinnedSpecManifest {
    schema: String,
    #[serde(default = "default_none")]
    abi_id: Option<String>,
    #[serde(default = "default_none")]
    contract_id: Option<String>,
    #[serde(default = "default_none")]
    witness: Option<String>,
    #[serde(default = "default_none")]
    symbol_receipts_blake3: Option<String>,
    symbols: BTreeMap<String, UntrustedPinnedSymbol>,
}

#[cfg(feature = "std")]
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedPinnedSymbol {
    spec_id: Option<String>,
    artifact_blake3: String,
    exec_offset: u32,
}

/// Parses a strict-JSON `noble-pinned-spec-manifest/v2` document (rejecting duplicate keys,
/// unknown fields, and v1 pins without offsets) into [`EmbedAuthPolicy::KeylessPinnedSpec`].
///
/// Each symbol's `artifact_blake3` and `exec_offset` become its [`PinnedSymbolCode`], which the
/// loader enforces. `noble-embed` does not parse witness receipts, so the per-symbol `spec_id`
/// and the optional `abi_id` / `contract_id` are only checked for form here; check them against
/// the package's receipts with `noble-witness-check verify-npkg --pinned-spec-manifest`.
#[cfg(feature = "std")]
pub fn parse_pinned_spec_manifest_for_embed(
    manifest_json: &str,
    expected_spec_id: [u8; 32],
) -> Result<EmbedAuthPolicy, EmbedError> {
    let val = parse_strict_json_object(manifest_json)?;
    // Name v1 before decoding: its `symbols` values are bare digest strings with no offsets.
    let schema_field = val.get("schema").and_then(serde_json::Value::as_str);
    if schema_field == Some(NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1) {
        return Err(EmbedError::new(
            "E_EMBED_PINNED_SPEC_V1_REJECTED",
            format!(
                "`{NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1}` pins do not fix symbol offsets, so the same symbol bytes \
                 can be re-laid-out; regenerate the pins as `{NPKG_PINNED_SPEC_MANIFEST_SCHEMA}` with per-symbol \
                 `spec_id`, `artifact_blake3` and `exec_offset`"
            ),
        ));
    }
    // v2 requires the key to be present; its value may be a hex digest or an explicit null.
    // An absent key is ambiguous and stays refused.
    if let Some(symbols_val) = val.get("symbols").and_then(serde_json::Value::as_object) {
        for (name, symbol) in symbols_val {
            let declares_spec_id = symbol
                .as_object()
                .is_some_and(|obj| obj.contains_key("spec_id"));
            if !declares_spec_id {
                return Err(EmbedError::new(
                    "E_EMBED_PINNED_SPEC_INVALID",
                    format!(
                        "pinned symbol `{name}` must declare `spec_id` (a hex digest or an \
                         explicit null)"
                    ),
                ));
            }
        }
    }
    let parsed: UntrustedPinnedSpecManifest = serde_json::from_value(val).map_err(|e| {
        EmbedError::new(
            "E_EMBED_PINNED_SPEC_INVALID",
            format!("invalid pinned spec manifest: {e}"),
        )
    })?;
    let UntrustedPinnedSpecManifest {
        schema,
        abi_id,
        contract_id,
        witness,
        symbol_receipts_blake3,
        symbols,
    } = parsed;

    if schema != NPKG_PINNED_SPEC_MANIFEST_SCHEMA {
        return Err(EmbedError::new(
            "E_EMBED_PINNED_SPEC_INVALID",
            format!(
                "unexpected pinned spec manifest schema `{schema}` (expected `{NPKG_PINNED_SPEC_MANIFEST_SCHEMA}`)"
            ),
        ));
    }
    if let Some(abi_hex) = &abi_id {
        let _ = decode_hex_32(abi_hex, "pinned_spec_manifest.abi_id")?;
    }
    if let Some(contract_hex) = &contract_id {
        let _ = decode_hex_32(contract_hex, "pinned_spec_manifest.contract_id")?;
    }
    let declared_receipts = match witness.as_deref().unwrap_or("none") {
        "none" => {
            if symbol_receipts_blake3.is_some() {
                return Err(EmbedError::new(
                    "E_EMBED_PINNED_SPEC_INVALID",
                    "`witness: \"none\"` must carry `symbol_receipts_blake3: null`",
                ));
            }
            None
        }
        "symbol_receipts" => {
            let raw = symbol_receipts_blake3.as_deref().ok_or_else(|| {
                EmbedError::new(
                    "E_EMBED_PINNED_SPEC_INVALID",
                    "`witness: \"symbol_receipts\"` requires a `symbol_receipts_blake3` bundle digest",
                )
            })?;
            Some(decode_hex_32(
                raw,
                "pinned_spec_manifest.symbol_receipts_blake3",
            )?)
        }
        other => {
            return Err(EmbedError::new(
                "E_EMBED_PINNED_SPEC_INVALID",
                format!(
                    "unsupported pinned-spec `witness` mode `{other}` (expected `none` or `symbol_receipts`)"
                ),
            ));
        }
    };
    if symbols.is_empty() {
        return Err(EmbedError::new(
            "E_EMBED_PINNED_SPEC_EMPTY",
            "pinned spec manifest `symbols` map must be non-empty",
        ));
    }
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS).unwrap_or(4096);
    if symbols.len() > max_syms {
        return Err(EmbedError::new(
            "E_EMBED_PINNED_SPEC_INVALID",
            format!("pinned spec manifest exceeds {NPKG_MAX_SYMBOLS} symbols"),
        ));
    }

    let mut expected_symbols = BTreeMap::new();
    for (name, entry) in symbols {
        if expected_symbols.len() >= max_syms {
            return Err(EmbedError::new(
                "E_EMBED_PINNED_SPEC_INVALID",
                format!("pinned spec manifest exceeds {NPKG_MAX_SYMBOLS} symbols"),
            ));
        }
        if name.is_empty() || name.trim() != name || name.len() >= NPKG_SYM_NAME_MAX {
            return Err(EmbedError::new(
                "E_EMBED_PINNED_SPEC_INVALID",
                format!("invalid symbol name `{name}` in pinned spec manifest"),
            ));
        }
        let UntrustedPinnedSymbol {
            spec_id,
            artifact_blake3,
            exec_offset,
        } = entry;
        if let Some(spec_hex) = &spec_id {
            let _ = decode_hex_32(spec_hex, "pinned_spec_manifest.symbols.spec_id")?;
        }
        let text_blake3 = decode_hex_32(
            &artifact_blake3,
            "pinned_spec_manifest.symbols.artifact_blake3",
        )?;
        expected_symbols.insert(
            name,
            PinnedSymbolCode {
                text_blake3,
                exec_offset,
            },
        );
    }

    match declared_receipts {
        Some(declared_symbol_receipts_blake3) => {
            Ok(EmbedAuthPolicy::KeylessPinnedSpecWithReceipts {
                expected_spec_id,
                expected_symbols,
                declared_symbol_receipts_blake3,
            })
        }
        None => Ok(EmbedAuthPolicy::KeylessPinnedSpec {
            expected_spec_id,
            expected_symbols,
        }),
    }
}

/// Sealed verified symbol binding inside a [`VerifiedNpkgIsaSlice`].
/// Strictly PRIVATE fields; `Serialize` ONLY (ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgSymbolBinding {
    name: String,
    exec_offset: u32,
    size_bytes: u32,
    stack_bound_bytes: Option<u32>,
    isa: String,
    text_blake3: String,
    declared_verification_tier: Option<String>,
    declared_evidence_scope: Option<String>,
    declared_semantic_admission: Option<bool>,
}

impl VerifiedNpkgSymbolBinding {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub const fn exec_offset(&self) -> u32 {
        self.exec_offset
    }

    pub const fn size_bytes(&self) -> u32 {
        self.size_bytes
    }

    pub const fn stack_bound_bytes(&self) -> Option<u32> {
        self.stack_bound_bytes
    }

    pub fn isa(&self) -> &str {
        &self.isa
    }

    pub fn text_blake3(&self) -> &str {
        &self.text_blake3
    }

    /// Producer-declared per-symbol tier. Untrusted metadata; never evidence.
    pub fn declared_verification_tier(&self) -> Option<&str> {
        self.declared_verification_tier.as_deref()
    }

    /// Producer-declared per-symbol evidence scope. Untrusted metadata.
    pub fn declared_evidence_scope(&self) -> Option<&str> {
        self.declared_evidence_scope.as_deref()
    }

    /// Producer-declared admission flag. `Some(true)` is refused at load time, so a verified
    /// binding can only observe `None`/`Some(false)`.
    pub const fn declared_semantic_admission(&self) -> Option<bool> {
        self.declared_semantic_admission
    }
}

/// Sealed verified ISA slice inside a [`VerifiedNpkgBinding`].
/// Strictly PRIVATE fields; `Serialize` ONLY (ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgIsaSlice {
    isa_profile: IsaProfile,
    target_arch: TargetArch,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_blake3: String,
    exec_offset: u64,
    size_bytes: u64,
    stack_bound_bytes: Option<u32>,
    /// Producer-declared tier copied from package metadata. Self-declared, never evidence;
    /// absent metadata stays absent instead of defaulting to a proof tier.
    declared_verification_tier: Option<String>,
    /// Recomputed byte coverage of this slice's native `exec_text`; `None` for wasm32 slices,
    /// which carry no native executable text to cover.
    span_coverage: Option<VerifiedNpkgSpanCoverage>,
    symbols: Vec<VerifiedNpkgSymbolBinding>,
}

impl VerifiedNpkgIsaSlice {
    pub const fn isa_profile(&self) -> IsaProfile {
        self.isa_profile
    }

    pub const fn target_arch(&self) -> TargetArch {
        self.target_arch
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

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn exec_blake3(&self) -> &str {
        &self.exec_blake3
    }

    pub const fn exec_offset(&self) -> u64 {
        self.exec_offset
    }

    pub const fn size_bytes(&self) -> u64 {
        self.size_bytes
    }

    pub const fn stack_bound_bytes(&self) -> Option<u32> {
        self.stack_bound_bytes
    }

    /// The slice's producer-declared tier string, if the package declared one. This is untrusted
    /// metadata: it does not raise [`Self::evidence_depth`].
    pub fn declared_verification_tier(&self) -> Option<&str> {
        self.declared_verification_tier.as_deref()
    }

    /// Bytes this slice's verified symbol spans actually cover, distinct from proof claims.
    pub fn span_coverage(&self) -> Option<&VerifiedNpkgSpanCoverage> {
        self.span_coverage.as_ref()
    }

    /// Always [`NpkgEvidenceDepth::AuthenticatedBytes`]: this crate never replays a kernel or
    /// admits a statement.
    pub const fn evidence_depth(&self) -> NpkgEvidenceDepth {
        NpkgEvidenceDepth::AuthenticatedBytes
    }

    pub fn symbols(&self) -> &[VerifiedNpkgSymbolBinding] {
        &self.symbols
    }

    pub fn lookup_symbol(&self, name: &str) -> Option<&VerifiedNpkgSymbolBinding> {
        self.symbols.iter().find(|s| s.name == name)
    }
}

/// Sealed witness type minted SOLELY by [`load_verified_npkg`] /
/// [`load_verified_npkg_for_current_host`].
///
/// - Strictly PRIVATE fields
/// - `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**)
/// - Guarantees `unverified_text_bytes == 0`, strict duplicate-key-free JSON parsing,
///   full container & per-slice BLAKE3 integrity, and authenticated policy verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgBinding {
    is_fat_multi_isa: bool,
    auth_mode: &'static str,
    evidence_depth: NpkgEvidenceDepth,
    declared_evidence_scope: Option<String>,
    declared_semantic_admission: Option<bool>,
    declared_symbol_receipts_blake3: Option<String>,
    package_name: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    npkg_blake3: String,
    header_blake3: String,
    exec_text_blake3: String,
    artifact_blake3: String,
    exec_text_off: u64,
    exec_text_len: u64,
    unverified_text_bytes: u64,
    selected_slice_index: usize,
    available_slices: Vec<VerifiedNpkgIsaSlice>,
    lms_authenticated_pubkey_hex: Option<String>,
    lms_leaf_index_q: Option<u32>,
}

impl VerifiedNpkgBinding {
    pub const fn is_fat_multi_isa(&self) -> bool {
        self.is_fat_multi_isa
    }

    pub const fn auth_mode(&self) -> &'static str {
        self.auth_mode
    }

    /// Always `AUTHENTICATED_BYTES`: container bytes, the selected symbols' bytes/offsets and
    /// complete native span coverage were checked against a consumer pin or an SP 800-208 key.
    /// No proof, replay or semantic-admission verdict is represented by this type.
    pub const fn evidence_depth(&self) -> NpkgEvidenceDepth {
        self.evidence_depth
    }

    /// Producer-declared container evidence scope. Untrusted metadata.
    pub fn declared_evidence_scope(&self) -> Option<&str> {
        self.declared_evidence_scope.as_deref()
    }

    /// Producer-declared container admission flag. `Some(true)` is refused at load time, so a
    /// verified binding can only observe `None`/`Some(false)`.
    pub const fn declared_semantic_admission(&self) -> Option<bool> {
        self.declared_semantic_admission
    }

    /// The v2 pin file's declared symbol-receipt bundle BLAKE3, when the consumer declared
    /// `witness: "symbol_receipts"`. A declaration only: `noble-embed` does not parse receipts,
    /// replay kernels or raise the evidence depth.
    pub fn declared_symbol_receipts_blake3(&self) -> Option<&str> {
        self.declared_symbol_receipts_blake3.as_deref()
    }

    /// This crate never performs proof admission; authentication is not admission.
    pub const fn admitted(&self) -> bool {
        false
    }

    /// This crate never verifies a proposition.
    pub const fn verified(&self) -> bool {
        false
    }

    /// This crate never replays a kernel.
    pub const fn live_replayed(&self) -> bool {
        false
    }

    /// This crate never executes the independent kernels.
    pub const fn independent_kernel_verified(&self) -> bool {
        false
    }

    /// The selected slice's producer-declared tier, if any. Untrusted metadata.
    pub fn declared_verification_tier(&self) -> Option<&str> {
        self.selected_slice().declared_verification_tier()
    }

    /// The selected slice's recomputed symbol-span coverage.
    pub fn span_coverage(&self) -> Option<&VerifiedNpkgSpanCoverage> {
        self.selected_slice().span_coverage()
    }

    /// Number of exported symbols whose exact bytes and offsets were authenticated.
    pub fn authenticated_symbol_count(&self) -> usize {
        self.selected_slice().symbols().len()
    }

    pub fn package_name(&self) -> &str {
        &self.package_name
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

    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }

    pub fn header_blake3(&self) -> &str {
        &self.header_blake3
    }

    pub fn exec_text_blake3(&self) -> &str {
        &self.exec_text_blake3
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub const fn exec_text_off(&self) -> u64 {
        self.exec_text_off
    }

    pub const fn exec_text_len(&self) -> u64 {
        self.exec_text_len
    }

    pub const fn unverified_text_bytes(&self) -> u64 {
        self.unverified_text_bytes
    }

    pub fn selected_slice(&self) -> &VerifiedNpkgIsaSlice {
        &self.available_slices[self.selected_slice_index]
    }

    pub fn available_slices(&self) -> &[VerifiedNpkgIsaSlice] {
        &self.available_slices
    }

    pub fn lookup_symbol(&self, name: &str) -> Option<&VerifiedNpkgSymbolBinding> {
        self.selected_slice().lookup_symbol(name)
    }

    pub fn lms_authenticated_pubkey_hex(&self) -> Option<&str> {
        self.lms_authenticated_pubkey_hex.as_deref()
    }

    pub const fn lms_leaf_index_q(&self) -> Option<u32> {
        self.lms_leaf_index_q
    }

    /// Deterministically selects the highest-priority verified ISA slice compatible with
    /// `host_caps`, or fails closed with `E_NPKG_NO_COMPATIBLE_ISA`.
    pub fn select_host_slice(
        &self,
        host_caps: HostIsaCaps,
    ) -> Result<&VerifiedNpkgIsaSlice, EmbedError> {
        let idx = select_slice_index(&self.available_slices, host_caps)?;
        Ok(&self.available_slices[idx])
    }
}

fn select_slice_index(
    slices: &[VerifiedNpkgIsaSlice],
    host_caps: HostIsaCaps,
) -> Result<usize, EmbedError> {
    let mut best: Option<(usize, u32)> = None;
    for (idx, slice) in slices.iter().enumerate() {
        if host_caps.supports(slice.isa_profile) {
            let prio = slice.isa_profile.priority_rank();
            let replace = match best {
                None => true,
                Some((_, cur_prio)) => prio > cur_prio,
            };
            if replace {
                best = Some((idx, prio));
            }
        }
    }
    match best {
        Some((idx, _)) => Ok(idx),
        None => {
            let avail: Vec<&str> = slices.iter().map(|s| s.isa_profile.as_str()).collect();
            Err(EmbedError::new(
                "E_NPKG_NO_COMPATIBLE_ISA",
                format!(
                    "no verified ISA slice compatible with host arch `{}` (available: [{}])",
                    host_caps.arch,
                    avail.join(", ")
                ),
            ))
        }
    }
}

#[cfg(feature = "std")]
struct ParsedHeader {
    flags: u32,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    symtab_blake3: [u8; 32],
    metadata_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    witness_blake3: [u8; 32],
}

#[cfg(feature = "std")]
#[derive(Clone, Debug)]
struct FlatSym {
    name: String,
    offset: u32,
    size: u32,
    stack_bound: u32,
    isa: String,
}

#[cfg(feature = "std")]
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireMetadataSymbol {
    name: String,
    #[serde(default = "default_none")]
    vaddr: Option<u64>,
    #[serde(default = "default_none")]
    exec_offset: Option<u32>,
    size_bytes: u32,
    stack_bound_bytes: u32,
    isa_required: String,
    #[serde(default = "default_none")]
    artifact_blake3: Option<String>,
    #[serde(default = "default_none")]
    nssa_source: Option<String>,
    #[serde(default = "default_none")]
    lean_proof: Option<String>,
    #[serde(default = "default_none")]
    lean_def: Option<String>,
    #[serde(default = "default_none")]
    verification_tier: Option<String>,
    #[serde(default = "default_none")]
    evidence_scope: Option<String>,
    #[serde(default = "default_none")]
    semantic_admission: Option<bool>,
}

#[cfg(feature = "std")]
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireIsaSlice {
    isa_profile: IsaProfile,
    target_arch: TargetArch,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_blake3: String,
    exec_offset: u64,
    size_bytes: u64,
    payload_offset: u64,
    payload_size_bytes: u64,
    stack_bound_bytes: u32,
    #[serde(default = "default_none")]
    verification_tier: Option<String>,
    symbols: Vec<WireMetadataSymbol>,
}

#[cfg(feature = "std")]
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireMetadata {
    schema: String,
    #[serde(alias = "library_name")]
    package_name: String,
    #[serde(default = "default_none")]
    git_commit: Option<String>,
    #[serde(default = "default_none")]
    verification_tier: Option<String>,
    #[serde(default = "default_none")]
    evidence_scope: Option<String>,
    #[serde(default = "default_none")]
    semantic_admission: Option<bool>,
    #[serde(default = "default_isa_str")]
    isa_required: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    #[serde(default = "default_none")]
    text_vaddr: Option<u64>,
    #[serde(default = "default_none")]
    max_stack_bound_bytes: Option<u32>,
    #[serde(default = "default_empty_vec")]
    symbols: Vec<WireMetadataSymbol>,
    #[serde(default = "default_empty_vec")]
    isa_slices: Vec<WireIsaSlice>,
}

#[cfg(feature = "std")]
fn default_isa_str() -> String {
    "x86_64".to_string()
}

fn map_core_npkg_error(err: NpkgCoreError) -> EmbedError {
    let code = match err.kind {
        NpkgCoreErrorKind::TooShort => "E_EMBED_NPKG_TOO_SHORT",
        NpkgCoreErrorKind::TooLarge => "E_EMBED_NPKG_TOO_LARGE",
        NpkgCoreErrorKind::BadMagic => "E_EMBED_NPKG_BAD_MAGIC",
        NpkgCoreErrorKind::BadVersion => "E_EMBED_NPKG_BAD_VERSION",
        NpkgCoreErrorKind::UnknownFlags => "E_EMBED_NPKG_UNKNOWN_FLAGS",
        NpkgCoreErrorKind::NonZeroReserved => "E_EMBED_NPKG_NONZERO_RESERVED",
        NpkgCoreErrorKind::FlagMismatch => "E_EMBED_NPKG_FLAG_MISMATCH",
        NpkgCoreErrorKind::LengthMismatch => "E_EMBED_NPKG_LENGTH_MISMATCH",
        NpkgCoreErrorKind::HeaderHashMismatch => "E_EMBED_NPKG_HEADER_HASH_MISMATCH",
        NpkgCoreErrorKind::BadSymtab => "E_EMBED_NPKG_BAD_SYMTAB",
        NpkgCoreErrorKind::SectionOob => "E_EMBED_NPKG_SECTION_OOB",
        NpkgCoreErrorKind::Unaligned => "E_EMBED_NPKG_UNALIGNED",
        NpkgCoreErrorKind::Overlap => "E_EMBED_NPKG_OVERLAP",
        NpkgCoreErrorKind::PaddingTamper => "E_EMBED_NPKG_PADDING_TAMPER",
        NpkgCoreErrorKind::SectionHashMismatch => "E_EMBED_NPKG_SECTION_HASH_MISMATCH",
        NpkgCoreErrorKind::ArtifactHashMismatch => "E_EMBED_NPKG_ARTIFACT_HASH_MISMATCH",
        NpkgCoreErrorKind::BadSymbol => "E_EMBED_NPKG_BAD_SYMBOL",
        NpkgCoreErrorKind::SymbolForged => "E_EMBED_NPKG_SYMBOL_FORGED",
        NpkgCoreErrorKind::DuplicateSymbol => "E_EMBED_NPKG_DUPLICATE_SYMBOL",
        NpkgCoreErrorKind::UnknownIsa => "E_EMBED_NPKG_UNKNOWN_ISA",
        NpkgCoreErrorKind::InvalidFat => "E_EMBED_NPKG_INVALID_FAT",
        NpkgCoreErrorKind::DuplicateIsaProfile => "E_EMBED_NPKG_DUPLICATE_ISA_PROFILE",
        NpkgCoreErrorKind::SliceHashMismatch => "E_EMBED_NPKG_SLICE_HASH_MISMATCH",
        NpkgCoreErrorKind::SpecIdMismatch => "E_EMBED_NPKG_SPEC_ID_MISMATCH",
        NpkgCoreErrorKind::ExecTextHashMismatch => "E_EMBED_NPKG_SECTION_HASH_MISMATCH",
        NpkgCoreErrorKind::LmsSignatureInvalid => "E_EMBED_LMS_SIGNATURE_INVALID",
    };
    EmbedError::new(code, err.message)
}

#[cfg(feature = "std")]
fn reject_self_declared_admission(context: &str, value: Option<bool>) -> Result<(), EmbedError> {
    if value == Some(true) {
        return Err(EmbedError::new(
            "E_EMBED_SELF_DECLARED_ADMISSION",
            format!(
                "{context}=true is unsubstantiated: noble-embed authenticates bytes and span \
                 coverage but performs no semantic admission"
            ),
        ));
    }
    Ok(())
}

/// Pure `#![no_std]` + `alloc`, zero-POSIX `.npkg` container admission via an explicit
/// [`NpkgVerifierPort`] (e.g. [`RustNpkgVerifier`] or a future Lean-proved `.nssa` verifier).
pub fn verify_npkg_bytes_with_port<'a, V: NpkgVerifierPort>(
    npkg_bytes: &'a [u8],
    auth: &NpkgCoreAuth<'_>,
    verifier: &V,
) -> Result<NpkgContainerView<'a>, EmbedError> {
    match auth {
        NpkgCoreAuth::PinnedLmsSignature { pubkey, signature: _ }
        | NpkgCoreAuth::PinnedLmsSignatureV2 { pubkey, signature: _ } => {
            if noble_verify_core::npkg_v3_core::is_dev_ci_lms_pubkey(pubkey) {
                return Err(EmbedError::new(
                    noble_verify_core::npkg_v3_core::E_RELEASE_DEV_KEY_FORBIDDEN,
                    "CI dev LMS public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden in noble-embed",
                ));
            }
        }
        NpkgCoreAuth::PinnedHssSignature { pubkey, signature: _ }
        | NpkgCoreAuth::PinnedHssSignatureV2 { pubkey, signature: _ } => {
            if noble_verify_core::npkg_v3_core::is_dev_ci_hss_pubkey(pubkey) {
                return Err(EmbedError::new(
                    noble_verify_core::npkg_v3_core::E_RELEASE_DEV_KEY_FORBIDDEN,
                    "CI dev HSS root public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden in noble-embed",
                ));
            }
        }
        NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => {}
    }
    verifier
        .verify_container(npkg_bytes, auth)
        .map_err(map_core_npkg_error)
}

/// Pure `#![no_std]` + `alloc`, zero-POSIX `.npkg` container admission using the default
/// [`RustNpkgVerifier`] port implementation.
pub fn verify_npkg_bytes_nostd<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgCoreAuth<'_>,
) -> Result<NpkgContainerView<'a>, EmbedError> {
    verify_npkg_bytes_with_port(npkg_bytes, auth, &RustNpkgVerifier::new())
}

/// Loads raw `.npkg` bytes strictly by 32-byte content-addressed BLAKE3 digest via
/// [`ArtifactByteSourcePort`] and verifies the loaded digest in constant time via
/// [`HashKernelPort`] (zero filesystem paths, zero POSIX).
pub fn load_npkg_bytes_from_source<S: ArtifactByteSourcePort, H: HashKernelPort>(
    expected_npkg_blake3: &[u8; 32],
    source: &S,
    hasher: &H,
) -> Result<Vec<u8>, EmbedError> {
    let raw = source
        .load_bytes(expected_npkg_blake3)
        .map_err(map_core_npkg_error)?;
    let actual = hasher.blake3_256(&raw);
    if !ct_root_eq(&actual, expected_npkg_blake3) {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_ARTIFACT_HASH_MISMATCH",
            "loaded .npkg bytes disagree with requested content-addressed BLAKE3 id",
        ));
    }
    Ok(raw)
}

/// Result of fail-closed `.npkg` provenance verification and semantic upgrade-gate evaluation
/// across an `(old_npkg, new_npkg)` upgrade pair before any `mmap(PROT_EXEC)` or bare-metal W^X
/// hot-swap.
///
/// Strictly ZERO `Deserialize` and ZERO `Default`: constructed solely by
/// [`evaluate_npkg_upgrade_compatibility`] or [`require_hotswap_compatible_npkg_upgrade`].
/// Note: passing this upgrade gate proves semantic/contract upgrade compatibility ONLY — it does
/// NOT grant execution admission without full consumer authentication + verified admission receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgUpgradeCheckReport {
    pub diff: NpkgSemanticDiff,
    pub decision: NpkgUpgradeDecision,
    pub old_provenance_blake3: String,
    pub new_provenance_blake3: String,
}

fn map_npkg_core_err_for_upgrade(err: NpkgCoreError, label: &str) -> NpkgRecipeError {
    let code = match err.kind {
        NpkgCoreErrorKind::SliceHashMismatch
        | NpkgCoreErrorKind::SectionHashMismatch
        | NpkgCoreErrorKind::HeaderHashMismatch
        | NpkgCoreErrorKind::ArtifactHashMismatch
        | NpkgCoreErrorKind::ExecTextHashMismatch => E_NPKG_RECIPE_SLICE_MISMATCH,
        NpkgCoreErrorKind::TooShort
        | NpkgCoreErrorKind::TooLarge
        | NpkgCoreErrorKind::BadMagic
        | NpkgCoreErrorKind::BadVersion
        | NpkgCoreErrorKind::UnknownFlags
        | NpkgCoreErrorKind::NonZeroReserved
        | NpkgCoreErrorKind::FlagMismatch
        | NpkgCoreErrorKind::LengthMismatch
        | NpkgCoreErrorKind::BadSymtab
        | NpkgCoreErrorKind::SectionOob
        | NpkgCoreErrorKind::Unaligned
        | NpkgCoreErrorKind::Overlap
        | NpkgCoreErrorKind::PaddingTamper
        | NpkgCoreErrorKind::BadSymbol
        | NpkgCoreErrorKind::SymbolForged
        | NpkgCoreErrorKind::DuplicateSymbol
        | NpkgCoreErrorKind::UnknownIsa
        | NpkgCoreErrorKind::InvalidFat
        | NpkgCoreErrorKind::DuplicateIsaProfile
        | NpkgCoreErrorKind::SpecIdMismatch
        | NpkgCoreErrorKind::LmsSignatureInvalid => err.code,
    };
    NpkgRecipeError::new(code, format!("{label} [{}]: {}", err.code, err.message))
}

fn verify_and_extract_npkg_provenance(
    raw_npkg: &[u8],
    label: &str,
) -> Result<NpkgRecipeProvenanceV1, NpkgRecipeError> {
    let structural = verify_npkg_structural_bytes(raw_npkg)
        .map_err(|err| map_npkg_core_err_for_upgrade(err, label))?;
    let view = verify_npkg_container_bytes(
        raw_npkg,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: *structural.spec_id(),
            expected_exec_text_blake3: *structural.exec_text_blake3(),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        },
    )
    .map_err(|err| map_npkg_core_err_for_upgrade(err, label))?;

    let prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(view.metadata_slice())?
        .ok_or_else(|| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_MISSING_FIELD,
                format!("{label} lacks required embedded `recipe_provenance` in .npkg metadata"),
            )
        })?;
    prov.verify_against_npkg_view(&view, raw_npkg)?;

    let header_contract_hex = core_encode_hex(view.contract_id());
    if header_contract_hex != prov.package_recipe.expected_contract_id {
        return Err(NpkgRecipeError::new(
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
            format!(
                "{label} container header contract_id `{header_contract_hex}` disagrees with embedded provenance expected_contract_id `{}`",
                prov.package_recipe.expected_contract_id
            ),
        ));
    }
    let header_abi_hex = core_encode_hex(view.abi_id());
    if header_abi_hex != prov.package_recipe.expected_abi_id {
        return Err(NpkgRecipeError::new(
            E_NPKG_RECIPE_SLICE_MISMATCH,
            format!(
                "{label} container header abi_id `{header_abi_hex}` disagrees with embedded provenance expected_abi_id `{}`",
                prov.package_recipe.expected_abi_id
            ),
        ));
    }

    Ok(prov)
}

/// Pure `#![no_std]` + `alloc` fail-closed `.npkg` upgrade compatibility evaluator.
///
/// 1. Structurally verifies BOTH `old_npkg` and `new_npkg` via [`verify_npkg_structural_bytes`]
///    and constructs bound [`NpkgContainerView`]s.
/// 2. Extracts and cryptographically verifies embedded [`NpkgRecipeProvenanceV1`] against each
///    container view (failing closed if either lacks embedded provenance, has a tampered digest,
///    or disagrees with any executable / `NFAT` slice).
/// 3. Computes [`diff_npkg_provenance`] and [`evaluate_npkg_upgrade_gate`] against
///    `required_caller_contract_id`, failing closed with [`E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE`]
///    on any contract-breaking upgrade or stale caller pin.
pub fn evaluate_npkg_upgrade_compatibility(
    old_npkg: &[u8],
    new_npkg: &[u8],
    required_caller_contract_id: &str,
) -> Result<NpkgUpgradeCheckReport, NpkgRecipeError> {
    let old_prov = verify_and_extract_npkg_provenance(old_npkg, "old_npkg")?;
    let new_prov = verify_and_extract_npkg_provenance(new_npkg, "new_npkg")?;
    let diff = diff_npkg_provenance(&old_prov, &new_prov)?;
    let decision = evaluate_npkg_upgrade_gate(required_caller_contract_id, &old_prov, &new_prov)?;
    Ok(NpkgUpgradeCheckReport {
        diff,
        decision,
        old_provenance_blake3: old_prov.provenance_blake3,
        new_provenance_blake3: new_prov.provenance_blake3,
    })
}

/// Strict `#![no_std]` + `alloc` hot-swap gate enforced BEFORE any `mmap(PROT_EXEC)` or
/// bare-metal W^X slot commit.
///
/// Admits ONLY [`NpkgUpgradeDecision::ReuseCachedNoReprove`] or
/// [`NpkgUpgradeDecision::HotSwapCallersUnaffected`]; fails closed with
/// [`E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE`] on [`NpkgUpgradeDecision::ReverifyTargetAbiOnly`],
/// contract mismatch, missing provenance, or any 1-bit slice/metadata tamper.
pub fn require_hotswap_compatible_npkg_upgrade(
    old_npkg: &[u8],
    new_npkg: &[u8],
    required_caller_contract_id: &str,
) -> Result<NpkgUpgradeCheckReport, NpkgRecipeError> {
    let report =
        evaluate_npkg_upgrade_compatibility(old_npkg, new_npkg, required_caller_contract_id)?;
    match &report.decision {
        NpkgUpgradeDecision::ReuseCachedNoReprove {
            canonical_ssa_blake3: _,
        }
        | NpkgUpgradeDecision::HotSwapCallersUnaffected {
            contract_id: _,
            abi_id: _,
        } => Ok(report),
        NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id,
            old_abi_id,
            new_abi_id,
        } => Err(NpkgRecipeError::new(
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
            format!(
                "hot-swap rejected before mmap(PROT_EXEC): target ABI or ISA slice coverage changed (`{old_abi_id}` -> `{new_abi_id}`, removed_isa_profiles={:?}) under contract `{contract_id}`; target ABI reverification required",
                report.diff.removed_isa_profiles
            ),
        )),
    }
}

#[cfg(feature = "std")]
fn read_arr_32(bytes: &[u8], off: usize) -> Result<[u8; 32], EmbedError> {
    let end = off
        .checked_add(32)
        .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_TOO_SHORT", "header offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_TOO_SHORT", "truncated .npkg header"))?;
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    Ok(out)
}

#[cfg(feature = "std")]
fn checked_slice<'a>(
    bytes: &'a [u8],
    off: u64,
    len: u64,
    name: &'static str,
) -> Result<&'a [u8], EmbedError> {
    if len == 0 {
        if off != 0 {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SECTION_OOB",
                format!("empty section `{name}` has non-zero offset {off}"),
            ));
        }
        return Ok(&[]);
    }
    let start = usize::try_from(off).map_err(|_| {
        EmbedError::new(
            "E_EMBED_NPKG_SECTION_OOB",
            format!("{name} offset overflow"),
        )
    })?;
    let sz = usize::try_from(len).map_err(|_| {
        EmbedError::new(
            "E_EMBED_NPKG_SECTION_OOB",
            format!("{name} length overflow"),
        )
    })?;
    let end = start.checked_add(sz).ok_or_else(|| {
        EmbedError::new("E_EMBED_NPKG_SECTION_OOB", format!("{name} span overflow"))
    })?;
    bytes.get(start..end).ok_or_else(|| {
        EmbedError::new("E_EMBED_NPKG_SECTION_OOB", format!("{name} exceeds buffer"))
    })
}

#[cfg(feature = "std")]
fn verify_zero_gaps(
    buf: &[u8],
    regions: &mut [(usize, usize, &'static str)],
) -> Result<(), EmbedError> {
    regions.sort_by_key(|&(start, end, _)| (start, end));
    let mut cursor: usize = 0;
    let mut prev_name: &'static str = "start";
    for &(start, end, name) in regions.iter() {
        if start < cursor {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_OVERLAP",
                format!("regions `{prev_name}` and `{name}` overlap"),
            ));
        }
        for (rel, &b) in buf[cursor..start].iter().enumerate() {
            if b != 0 {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_PADDING_TAMPER",
                    format!(
                        "non-zero padding byte 0x{b:02x} at offset {}",
                        cursor.saturating_add(rel)
                    ),
                ));
            }
        }
        cursor = end;
        prev_name = name;
    }
    for (rel, &b) in buf[cursor..].iter().enumerate() {
        if b != 0 {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_PADDING_TAMPER",
                format!(
                    "non-zero trailing padding byte 0x{b:02x} at offset {}",
                    cursor.saturating_add(rel)
                ),
            ));
        }
    }
    Ok(())
}

#[cfg(feature = "std")]
fn is_valid_alignment_padding(arch: TargetArch, gap: &[u8]) -> bool {
    if gap.is_empty() {
        return true;
    }
    if gap.len() > MAX_EXEC_GAP_PADDING_BYTES {
        return false;
    }
    match arch {
        TargetArch::X86_64 => gap.iter().all(|&b| b == 0xCC || b == 0x90),
        TargetArch::Aarch64 => {
            gap.len() % 4 == 0 && gap.chunks_exact(4).all(|c| c == ARM64_NOP_BYTES)
        }
        TargetArch::Riscv64 => {
            gap.len() % 4 == 0 && gap.chunks_exact(4).all(|c| c == RV64_NOP_BYTES)
        }
        TargetArch::Wasm32 => true,
    }
}

/// Audits a native ELF64 artifact against its expected `TargetArch`, expected `e_type`,
/// `exec_slice`, and declared symbol spans, strictly enforcing W^X, `PT_INTERP` refusal,
/// `PT_DYNAMIC` mapped-byte equality (Invariant 9), and `unverified_text_bytes == 0`.
#[cfg(feature = "std")]
fn audit_native_elf64_slice_zero_unverified(
    arch: TargetArch,
    expected_e_type: u16,
    elf_bytes: &[u8],
    exec_slice: &[u8],
    slice_exec_base: u64,
    slice_syms: &[FlatSym],
) -> Result<(VerifiedNpkgSpanCoverage, u64), EmbedError> {
    if elf_bytes.len() < 64 || elf_bytes[0..4] != ELF_MAGIC_BYTES {
        return Err(EmbedError::new(
            "E_EMBED_ELF_MAGIC",
            "slice payload is not a valid ELF64 binary",
        ));
    }
    if elf_bytes[4] != 2 || elf_bytes[5] != 1 {
        return Err(EmbedError::new(
            "E_EMBED_ELF_CLASS",
            "expected ELF64 little-endian binary",
        ));
    }
    let e_type = read_u16_le(elf_bytes, 16)?;
    if e_type != ELF_ET_EXEC && e_type != ELF_ET_DYN {
        return Err(EmbedError::new(
            "E_EMBED_ELF_TYPE",
            format!("unsupported ELF e_type={e_type}"),
        ));
    }
    if e_type != expected_e_type {
        return Err(EmbedError::new(
            "E_EMBED_ELF_TYPE",
            format!("ELF e_type={e_type} disagrees with .npkg header flag expected e_type={expected_e_type}"),
        ));
    }
    let expected_machine = arch
        .expected_elf_machine()
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_ARCH", "non-ELF arch passed to ELF auditor"))?;
    let e_machine = read_u16_le(elf_bytes, 18)?;
    if e_machine != expected_machine {
        return Err(EmbedError::new(
            "E_EMBED_ELF_ARCH",
            format!("ELF e_machine {e_machine} != expected {expected_machine} for {arch}"),
        ));
    }

    let e_phoff = usize::try_from(read_u64_le(elf_bytes, 32)?)
        .map_err(|_| EmbedError::new("E_EMBED_ELF_PHDR", "e_phoff overflows usize"))?;
    let e_phentsize = usize::from(read_u16_le(elf_bytes, 54)?);
    let e_phnum = usize::from(read_u16_le(elf_bytes, 56)?);
    if e_phentsize != 56 || e_phnum == 0 || e_phnum > MAX_ELF_PHDRS {
        return Err(EmbedError::new(
            "E_EMBED_ELF_PHDR",
            "invalid ELF64 program header table",
        ));
    }

    let mut exec_seg: Option<(u64, usize, usize)> = None;
    let mut exec_count: usize = 0;
    let mut load_segs: Vec<(u64, usize, usize)> = Vec::with_capacity(e_phnum);
    let mut dynamic_seg: Option<(u64, u64, u64, u64)> = None;

    for i in 0..e_phnum {
        let ph = e_phoff
            .checked_add(i.saturating_mul(e_phentsize))
            .ok_or_else(|| EmbedError::new("E_EMBED_ELF_PHDR", "PHDR offset overflow"))?;
        let p_type = read_u32_le(elf_bytes, ph)?;
        let p_flags = read_u32_le(elf_bytes, ph.saturating_add(4))?;
        let p_offset = read_u64_le(elf_bytes, ph.saturating_add(8))?;
        let p_vaddr = read_u64_le(elf_bytes, ph.saturating_add(16))?;
        let p_filesz = read_u64_le(elf_bytes, ph.saturating_add(32))?;
        let p_memsz = read_u64_le(elf_bytes, ph.saturating_add(40))?;

        if p_type == ELF_PT_INTERP {
            return Err(EmbedError::new(
                "E_EMBED_ELF_INTERP_FORBIDDEN",
                "ELF64 PT_INTERP is forbidden in verified .npkg slices",
            ));
        } else if p_type == ELF_PT_LOAD {
            if (p_flags & ELF_PF_W) != 0 && (p_flags & ELF_PF_X) != 0 {
                return Err(EmbedError::new(
                    "E_EMBED_WX_VIOLATION",
                    "ELF64 PT_LOAD violates W^X (PF_W | PF_X set)",
                ));
            }
            if p_memsz < p_filesz {
                return Err(EmbedError::new(
                    "E_EMBED_ELF_PHDR",
                    "ELF64 PT_LOAD has p_memsz < p_filesz",
                ));
            }
            let off = usize::try_from(p_offset).map_err(|_| {
                EmbedError::new("E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES", "p_offset overflow")
            })?;
            let sz = usize::try_from(p_filesz).map_err(|_| {
                EmbedError::new("E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES", "p_filesz overflow")
            })?;
            let _ = off
                .checked_add(sz)
                .filter(|&e| e <= elf_bytes.len())
                .ok_or_else(|| {
                    EmbedError::new("E_EMBED_ELF_PHDR", "PT_LOAD file range out of bounds")
                })?;
            load_segs.push((p_vaddr, off, sz));
            if (p_flags & ELF_PF_X) != 0 {
                exec_count = exec_count.saturating_add(1);
                if p_memsz != p_filesz {
                    return Err(EmbedError::new(
                        "E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES",
                        "PF_X PT_LOAD has non-file-backed bytes (p_memsz != p_filesz)",
                    ));
                }
                exec_seg = Some((p_vaddr, off, sz));
            }
        } else if p_type == ELF_PT_DYNAMIC {
            if e_type == ELF_ET_EXEC {
                return Err(EmbedError::new(
                    "E_EMBED_ELF_DYNAMIC",
                    "PT_DYNAMIC is forbidden inside static ET_EXEC .npkg slices",
                ));
            }
            if dynamic_seg.is_some() {
                return Err(EmbedError::new(
                    "E_EMBED_ELF_DYNAMIC",
                    "multiple PT_DYNAMIC segments are forbidden",
                ));
            }
            dynamic_seg = Some((p_vaddr, p_offset, p_filesz, p_memsz));
        }
    }

    let has_dynamic = dynamic_seg.is_some();
    if let Some((dyn_vaddr, dyn_p_offset, dyn_p_filesz, dyn_p_memsz)) = dynamic_seg {
        if dyn_p_memsz != dyn_p_filesz || dyn_p_filesz == 0 {
            return Err(EmbedError::new(
                "E_EMBED_ELF_DYNAMIC",
                "PT_DYNAMIC must be non-empty with p_memsz == p_filesz",
            ));
        }
        let dyn_off = usize::try_from(dyn_p_offset)
            .map_err(|_| EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC off overflow"))?;
        let dyn_sz = usize::try_from(dyn_p_filesz)
            .map_err(|_| EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC sz overflow"))?;
        let dyn_end = dyn_off
            .checked_add(dyn_sz)
            .filter(|&e| e <= elf_bytes.len())
            .ok_or_else(|| EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC OOB"))?;
        let dyn_file_slice = &elf_bytes[dyn_off..dyn_end];

        // Invariant 9: enforce exact mapped-byte equality between PT_DYNAMIC file bytes and its
        // containing PT_LOAD slice at p_vaddr across ALL architectures (x86_64 AND aarch64)!
        let dyn_va_end = dyn_vaddr
            .checked_add(dyn_p_filesz)
            .ok_or_else(|| EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC vaddr overflow"))?;
        let mut mapped_ok = false;
        for &(seg_va, seg_off, seg_sz) in &load_segs {
            let seg_va_end = seg_va
                .checked_add(seg_sz as u64)
                .ok_or_else(|| EmbedError::new("E_EMBED_ELF_PHDR", "PT_LOAD vaddr end overflow"))?;
            if dyn_vaddr >= seg_va && dyn_va_end <= seg_va_end {
                let rel = usize::try_from(dyn_vaddr.saturating_sub(seg_va)).map_err(|_| {
                    EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC relative offset overflow")
                })?;
                let map_start = seg_off.checked_add(rel).ok_or_else(|| {
                    EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC mapped offset overflow")
                })?;
                let map_end = map_start
                    .checked_add(dyn_sz)
                    .filter(|&e| e <= elf_bytes.len())
                    .ok_or_else(|| {
                        EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC mapped slice OOB")
                    })?;
                if &elf_bytes[map_start..map_end] != dyn_file_slice {
                    return Err(EmbedError::new(
                        "E_EMBED_ELF_DYNAMIC",
                        "PT_DYNAMIC file bytes disagree with PT_LOAD mapped slice at p_vaddr",
                    ));
                }
                mapped_ok = true;
                break;
            }
        }
        if !mapped_ok {
            return Err(EmbedError::new(
                "E_EMBED_ELF_DYNAMIC",
                "PT_DYNAMIC vaddr range is not covered by any PT_LOAD segment",
            ));
        }

        let mut pos = dyn_off;
        let mut saw_dt_null = false;
        while pos.saturating_add(16) <= dyn_end {
            let d_tag = read_i64_le(elf_bytes, pos)?;
            pos = pos.saturating_add(16);
            if d_tag == ELF_DT_NULL {
                saw_dt_null = true;
                break;
            }
            match d_tag {
                ELF_DT_NEEDED
                | ELF_DT_INIT
                | ELF_DT_INIT_ARRAY
                | ELF_DT_FINI
                | ELF_DT_FINI_ARRAY
                | ELF_DT_PREINIT_ARRAY
                | ELF_DT_PREINIT_ARRAYSZ
                | ELF_DT_TEXTREL
                | ELF_DT_RELA
                | ELF_DT_REL
                | ELF_DT_RELR
                | ELF_DT_RELRSZ
                | ELF_DT_RELRENT
                | ELF_DT_PLTGOT
                | ELF_DT_JMPREL
                | ELF_DT_PLTRELSZ
                | ELF_DT_PLTREL
                | ELF_DT_BIND_NOW
                | ELF_DT_FLAGS
                | ELF_DT_FLAGS_1
                | ELF_DT_AUDIT
                | ELF_DT_DEPAUDIT
                | ELF_DT_FILTER
                | ELF_DT_AUXILIARY => {
                    return Err(EmbedError::new(
                        "E_EMBED_DYNAMIC_FORBIDDEN_TAG",
                        format!("forbidden PT_DYNAMIC tag 0x{d_tag:x} in .npkg ELF payload"),
                    ));
                }
                _ => {}
            }
        }
        if !saw_dt_null {
            return Err(EmbedError::new(
                "E_EMBED_ELF_DYNAMIC",
                "PT_DYNAMIC missing DT_NULL terminator",
            ));
        }
    }

    if exec_count != 1 {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES",
            format!("expected exactly 1 PF_X PT_LOAD segment, found {exec_count}"),
        ));
    }
    let (text_vaddr, off, sz) = exec_seg.ok_or_else(|| {
        EmbedError::new("E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES", "missing PF_X segment")
    })?;
    let end = off
        .checked_add(sz)
        .filter(|&e| e <= elf_bytes.len())
        .ok_or_else(|| {
            EmbedError::new("E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES", "PF_X file slice OOB")
        })?;
    if &elf_bytes[off..end] != exec_slice {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES",
            "ELF PF_X bytes disagree with .npkg exec_text slice",
        ));
    }

    // A dynamic ET_DYN payload must export exactly the slice's symbols, as a dynamic loader
    // resolves them. x86-64 payloads that carry a `.dynsym` section header also get noble-pcc's
    // section-versus-loader cross-check. Payloads without one (the release packer writes only
    // `.text` and `.shstrtab`) and AArch64 payloads are checked through `PT_DYNAMIC` alone.
    if e_type == ELF_ET_DYN && has_dynamic {
        match arch {
            TargetArch::X86_64 => {
                let _ = LoaderImage::<DynamicCarrier>::from_bytes(elf_bytes.to_vec(), 0).map_err(
                    |e| {
                        EmbedError::new(
                            "E_EMBED_LOADER_IMAGE",
                            format!("LoaderImage<DynamicCarrier> rejected .npkg ELF: {e}"),
                        )
                    },
                )?;
                if has_dynsym_section(elf_bytes)? {
                    verify_symbols_via_dynsym_section(
                        elf_bytes,
                        text_vaddr,
                        slice_exec_base,
                        slice_syms,
                    )?;
                } else {
                    let expected =
                        expected_dynamic_exports(text_vaddr, slice_exec_base, slice_syms)?;
                    verify_dynamic_exports(elf_bytes, &expected, MAX_DYNSYM_TEXT_BYTES)?;
                }
            }
            TargetArch::Aarch64 | TargetArch::Riscv64 => {
                let expected = expected_dynamic_exports(text_vaddr, slice_exec_base, slice_syms)?;
                verify_dynamic_exports(elf_bytes, &expected, MAX_DYNSYM_TEXT_BYTES)?;
            }
            TargetArch::Wasm32 => {
                return Err(EmbedError::new(
                    "E_EMBED_ELF_ARCH",
                    "wasm32 slices carry no ELF payload",
                ));
            }
        }
    }

    // Enforce unverified_text_bytes == 0 across the entire slice exec_text:
    // union of non-overlapping symbol spans must cover exec_slice with ONLY bounded
    // alignment padding in any gap or tail.
    let coverage = check_exec_coverage(arch, exec_slice, slice_exec_base, slice_syms)?;
    Ok((coverage, text_vaddr))
}

/// Where each slice symbol must sit in the ELF's loaded image: `text_vaddr` plus its offset
/// inside the slice's `exec_text`.
#[cfg(feature = "std")]
fn expected_dynamic_exports(
    text_vaddr: u64,
    slice_exec_base: u64,
    slice_syms: &[FlatSym],
) -> Result<Vec<ExpectedExport<'_>>, EmbedError> {
    slice_syms
        .iter()
        .map(|sym| {
            let rel_off = u64::from(sym.offset)
                .checked_sub(slice_exec_base)
                .ok_or_else(|| {
                    EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol offset < slice base")
                })?;
            let vaddr = text_vaddr.checked_add(rel_off).ok_or_else(|| {
                EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol vaddr overflow")
            })?;
            Ok(ExpectedExport {
                name: &sym.name,
                vaddr,
                size: u64::from(sym.size),
            })
        })
        .collect()
}

/// noble-pcc's strict extractor: requires a `.dynsym` section and cross-checks it against the
/// loader view, then each slice symbol must sit where its `.dynsym` entry says.
#[cfg(feature = "std")]
fn verify_symbols_via_dynsym_section(
    elf_bytes: &[u8],
    text_vaddr: u64,
    slice_exec_base: u64,
    slice_syms: &[FlatSym],
) -> Result<(), EmbedError> {
    for sym in slice_syms {
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            elf_bytes,
            &sym.name,
            MAX_DYNSYM_TEXT_BYTES,
        )
        .map_err(|e| {
            EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_FORGED",
                format!("ELF .dynsym lookup failed for `{}`: {e}", sym.name),
            )
        })?;
        let rel_off = u64::from(sym.offset)
            .checked_sub(slice_exec_base)
            .ok_or_else(|| {
                EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol offset < slice base")
            })?;
        let expected_va = text_vaddr.checked_add(rel_off).ok_or_else(|| {
            EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol vaddr overflow")
        })?;
        let sym_size_usize = usize::try_from(sym.size).map_err(|_| {
            EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol size overflows usize")
        })?;
        if extracted.vaddr != expected_va || extracted.bytes.len() != sym_size_usize {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_FORGED",
                format!(
                    "symbol `{}` offset/size disagrees with ELF .dynsym",
                    sym.name
                ),
            ));
        }
    }
    Ok(())
}

/// `unverified_text_bytes == 0`: the slice's symbol spans must cover its whole `exec_text`,
/// apart from bounded alignment padding in gaps and at the tail.
#[cfg(feature = "std")]
fn validate_declared_symbol_metadata(
    exec_text: &[u8],
    slice_exec_base: u64,
    text_vaddr: u64,
    declared: &WireMetadataSymbol,
    actual: &FlatSym,
) -> Result<(), EmbedError> {
    if let Some(declared_artifact) = &declared.artifact_blake3 {
        let expected = decode_hex_32(declared_artifact, "symbol.artifact_blake3")?;
        let start = usize::try_from(actual.offset)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "offset overflow"))?;
        let len = usize::try_from(actual.size)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "size overflow"))?;
        let end = start
            .checked_add(len)
            .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "span overflow"))?;
        let body = exec_text.get(start..end).ok_or_else(|| {
            EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_FORGED",
                format!(
                    "symbol `{}` declared metadata span is out of bounds",
                    actual.name
                ),
            )
        })?;
        if *blake3::hash(body).as_bytes() != expected {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_FORGED",
                format!(
                    "symbol `{}` metadata artifact_blake3 disagrees with its actual executable bytes",
                    actual.name
                ),
            ));
        }
    }
    if let Some(declared_vaddr) = declared.vaddr {
        let rel = u64::from(actual.offset)
            .checked_sub(slice_exec_base)
            .ok_or_else(|| {
                EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    "symbol offset < slice exec base",
                )
            })?;
        let expected_vaddr = text_vaddr.checked_add(rel).ok_or_else(|| {
            EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol vaddr overflow")
        })?;
        if declared_vaddr != expected_vaddr {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_FORGED",
                format!(
                    "symbol `{}` metadata vaddr {declared_vaddr:#x} disagrees with its actual \
                     loaded address {expected_vaddr:#x}",
                    actual.name
                ),
            ));
        }
    }
    Ok(())
}

#[cfg(feature = "std")]
fn check_exec_coverage(
    arch: TargetArch,
    exec_slice: &[u8],
    slice_exec_base: u64,
    slice_syms: &[FlatSym],
) -> Result<VerifiedNpkgSpanCoverage, EmbedError> {
    if slice_syms.is_empty() {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES",
            "native slice contains executable bytes with zero verified symbols",
        ));
    }
    let mut spans: Vec<(usize, usize)> = Vec::with_capacity(slice_syms.len());
    for sym in slice_syms {
        let rel_u64 = u64::from(sym.offset)
            .checked_sub(slice_exec_base)
            .ok_or_else(|| {
                EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    "symbol offset < slice exec base",
                )
            })?;
        let rel = usize::try_from(rel_u64)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol offset overflow"))?;
        let len = usize::try_from(sym.size)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol size overflow"))?;
        let sp_end = rel
            .checked_add(len)
            .filter(|&e| e <= exec_slice.len())
            .ok_or_else(|| {
                EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!("symbol `{}` span exceeds slice exec_text", sym.name),
                )
            })?;
        spans.push((rel, sp_end));
    }
    spans.sort_by_key(|&(s, e)| (s, e));
    let mut cursor: usize = 0;
    let mut symbol_bytes: u64 = 0;
    for &(start, sp_end) in &spans {
        if start < cursor {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_FORGED",
                "overlapping symbol spans inside exec_text",
            ));
        }
        if !is_valid_alignment_padding(arch, &exec_slice[cursor..start]) {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES",
                format!(
                    "unverified executable bytes in gap [{cursor}..{start}) (must be <= {MAX_EXEC_GAP_PADDING_BYTES} B alignment padding)"
                ),
            ));
        }
        symbol_bytes = symbol_bytes
            .saturating_add(u64::try_from(sp_end.saturating_sub(start)).unwrap_or(u64::MAX));
        cursor = sp_end;
    }
    if !is_valid_alignment_padding(arch, &exec_slice[cursor..]) {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES",
            format!(
                "unverified trailing executable bytes [{cursor}..{}) (must be <= {MAX_EXEC_GAP_PADDING_BYTES} B alignment padding)",
                exec_slice.len()
            ),
        ));
    }
    let exec_text_bytes = u64::try_from(exec_slice.len()).unwrap_or(u64::MAX);
    let padding_bytes = exec_text_bytes.saturating_sub(symbol_bytes);
    Ok(VerifiedNpkgSpanCoverage {
        exec_text_bytes,
        symbol_bytes,
        padding_bytes,
        unverified_bytes: 0,
    })
}

#[cfg(feature = "std")]
fn build_verified_symbol_bindings(
    exec_text: &[u8],
    syms: &[FlatSym],
    declared_symbols: &[WireMetadataSymbol],
) -> Result<Vec<VerifiedNpkgSymbolBinding>, EmbedError> {
    let mut out = Vec::with_capacity(syms.len());
    for s in syms {
        let off = usize::try_from(s.offset)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "offset overflow"))?;
        let sz = usize::try_from(s.size)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "size overflow"))?;
        let end = off
            .checked_add(sz)
            .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "span overflow"))?;
        let body = exec_text.get(off..end).ok_or_else(|| {
            EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol span out of bounds")
        })?;
        let text_blake3 = blake3::hash(body).to_hex().to_string();
        let declared = declared_symbols.iter().find(|d| d.name == s.name);
        out.push(VerifiedNpkgSymbolBinding {
            name: s.name.clone(),
            exec_offset: s.offset,
            size_bytes: s.size,
            stack_bound_bytes: Some(s.stack_bound),
            isa: s.isa.clone(),
            text_blake3,
            declared_verification_tier: declared.and_then(|d| d.verification_tier.clone()),
            declared_evidence_scope: declared.and_then(|d| d.evidence_scope.clone()),
            declared_semantic_admission: declared.and_then(|d| d.semantic_admission),
        });
    }
    Ok(out)
}

#[cfg(feature = "std")]
fn verify_fat_slices_embed(
    header: &ParsedHeader,
    metadata: &WireMetadata,
    symbols: &[FlatSym],
    exec_text: &[u8],
    payload: &[u8],
) -> Result<Vec<VerifiedNpkgIsaSlice>, EmbedError> {
    if metadata.schema != NPKG_FAT_METADATA_SCHEMA {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_METADATA_SCHEMA",
            format!(
                "fat .npkg metadata schema `{}` != `{NPKG_FAT_METADATA_SCHEMA}`",
                metadata.schema
            ),
        ));
    }
    if metadata.isa_slices.is_empty() || metadata.isa_slices.len() > NPKG_MAX_ISA_SLICES {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_INVALID_FAT",
            format!(
                "fat .npkg must declare 1..={NPKG_MAX_ISA_SLICES} isa_slices, found {}",
                metadata.isa_slices.len()
            ),
        ));
    }
    if payload.len() < NFAT_PAYLOAD_HEADER_SIZE || payload[0..8] != NFAT_PAYLOAD_MAGIC {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_INVALID_FAT",
            "fat payload missing NFAT\\x01\\x00\\x00\\x00 magic",
        ));
    }
    let dir_count = read_u32_le(payload, 8)?;
    let dir_rsv = read_u32_le(payload, 12)?;
    if dir_rsv != 0 || usize::try_from(dir_count).ok() != Some(metadata.isa_slices.len()) {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_INVALID_FAT",
            "fat payload header count or reserved bytes invalid",
        ));
    }
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE
        .checked_add(
            metadata
                .isa_slices
                .len()
                .checked_mul(NFAT_SLICE_RECORD_SIZE)
                .ok_or_else(|| {
                    EmbedError::new("E_EMBED_NPKG_INVALID_FAT", "fat dir size overflow")
                })?,
        )
        .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_INVALID_FAT", "fat dir end overflow"))?;
    if dir_end > payload.len() {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_INVALID_FAT",
            "fat payload truncated inside directory",
        ));
    }

    let mut seen_profiles: BTreeSet<IsaProfile> = BTreeSet::new();
    let mut exec_regions: Vec<(usize, usize, &'static str)> =
        Vec::with_capacity(metadata.isa_slices.len());
    let mut pay_regions: Vec<(usize, usize, &'static str)> =
        Vec::with_capacity(metadata.isa_slices.len().saturating_add(1));
    pay_regions.push((0, dir_end, "fat_dir"));

    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS).map_err(|_| {
        EmbedError::new(
            "E_EMBED_NPKG_BAD_SYMTAB",
            "NPKG_MAX_SYMBOLS overflows usize",
        )
    })?;
    let mut symtab_map: BTreeMap<(String, String), &FlatSym> = BTreeMap::new();
    for s in symbols {
        if symtab_map.len() >= max_syms {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_BAD_SYMTAB",
                "symtab exceeds maximum symbol cap",
            ));
        }
        symtab_map.insert((s.name.clone(), s.isa.clone()), s);
    }
    let mut matched_syms: usize = 0;
    let mut out_slices: Vec<VerifiedNpkgIsaSlice> = Vec::with_capacity(metadata.isa_slices.len());

    for (idx, slice) in metadata.isa_slices.iter().enumerate() {
        let WireIsaSlice {
            isa_profile,
            target_arch,
            spec_id: slice_spec_hex,
            contract_id: slice_contract_hex,
            abi_id: slice_abi_hex,
            artifact_blake3: slice_art_hex,
            exec_blake3: slice_exec_hex,
            exec_offset,
            size_bytes,
            payload_offset,
            payload_size_bytes,
            stack_bound_bytes,
            verification_tier,
            symbols: slice_meta_syms,
        } = slice;

        if !seen_profiles.insert(*isa_profile) {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_DUPLICATE_ISA_PROFILE",
                format!("duplicate ISA profile `{isa_profile}` in fat .npkg"),
            ));
        }
        if *target_arch != isa_profile.target_arch() {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SLICE_ARCH_MISMATCH",
                format!("slice `{isa_profile}` target_arch `{target_arch}` mismatch"),
            ));
        }
        let slice_spec_arr = decode_hex_32(slice_spec_hex, "slice.spec_id")?;
        if slice_spec_arr != header.spec_id {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SPEC_ID_MISMATCH",
                format!("slice `{isa_profile}` spec_id disagrees with canonical bundle spec_id"),
            ));
        }
        let slice_contract_arr = decode_hex_32(slice_contract_hex, "slice.contract_id")?;
        if slice_contract_arr != header.contract_id {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_CONTRACT_MISMATCH",
                format!(
                    "slice `{isa_profile}` contract_id disagrees with canonical bundle contract_id"
                ),
            ));
        }
        let slice_abi_arr = decode_hex_32(slice_abi_hex, "slice.abi_id")?;
        let expected_art_arr = decode_hex_32(slice_art_hex, "slice.artifact_blake3")?;
        let expected_exec_arr = decode_hex_32(slice_exec_hex, "slice.exec_blake3")?;

        let rec_off = NFAT_PAYLOAD_HEADER_SIZE
            .checked_add(idx.saturating_mul(NFAT_SLICE_RECORD_SIZE))
            .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_INVALID_FAT", "record offset overflow"))?;
        let rec_isa_id = read_u32_le(payload, rec_off)?;
        let rec_rsv0 = read_u32_le(payload, rec_off.saturating_add(4))?;
        let rec_pay_off = read_u64_le(payload, rec_off.saturating_add(8))?;
        let rec_pay_len = read_u64_le(payload, rec_off.saturating_add(16))?;
        let rec_rsv1 = read_u64_le(payload, rec_off.saturating_add(24))?;
        let rec_b3 = read_arr_32(payload, rec_off.saturating_add(32))?;
        if rec_rsv0 != 0
            || rec_rsv1 != 0
            || IsaProfile::from_wire_id(rec_isa_id) != Some(*isa_profile)
            || rec_pay_off != *payload_offset
            || rec_pay_len != *payload_size_bytes
            || rec_b3 != expected_art_arr
        {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_INVALID_FAT",
                format!("fat directory record[{idx}] disagrees with metadata for `{isa_profile}`"),
            ));
        }

        if *size_bytes == 0 || *exec_offset % NPKG_PAGE_SIZE != 0 {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_UNALIGNED",
                format!(
                    "fat slice `{isa_profile}` exec_offset 0x{exec_offset:x} unaligned or empty"
                ),
            ));
        }
        let slice_exec_bytes =
            checked_slice(exec_text, *exec_offset, *size_bytes, "fat_exec_slice")?;
        if *blake3::hash(slice_exec_bytes).as_bytes() != expected_exec_arr {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SLICE_HASH_MISMATCH",
                format!("fat slice `{isa_profile}` exec_text BLAKE3 mismatch"),
            ));
        }

        if *payload_size_bytes == 0 {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SECTION_OOB",
                format!("fat slice `{isa_profile}` payload_size_bytes must be > 0"),
            ));
        }
        let slice_pay_bytes = checked_slice(
            payload,
            *payload_offset,
            *payload_size_bytes,
            "fat_payload_slice",
        )?;
        if *blake3::hash(slice_pay_bytes).as_bytes() != expected_art_arr {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SLICE_HASH_MISMATCH",
                format!("fat slice `{isa_profile}` artifact BLAKE3 mismatch"),
            ));
        }

        let slice_exec_end = exec_offset.checked_add(*size_bytes).ok_or_else(|| {
            EmbedError::new("E_EMBED_NPKG_SECTION_OOB", "slice exec end overflow")
        })?;
        let mut slice_flat_syms: Vec<FlatSym> = Vec::with_capacity(slice_meta_syms.len());
        let mut seen_slice_sym_names: BTreeSet<&str> = BTreeSet::new();
        for ms in slice_meta_syms {
            reject_self_declared_admission(
                &format!("symbols.{}.semantic_admission", ms.name),
                ms.semantic_admission,
            )?;
            let WireMetadataSymbol {
                name,
                vaddr,
                exec_offset: meta_off,
                size_bytes: meta_sz,
                stack_bound_bytes: meta_stack,
                isa_required,
                artifact_blake3,
                nssa_source,
                lean_proof,
                lean_def,
                verification_tier,
                evidence_scope,
                semantic_admission,
            } = ms;
            let _ = (
                vaddr,
                artifact_blake3,
                nssa_source,
                lean_proof,
                lean_def,
                verification_tier,
                evidence_scope,
                semantic_admission,
            );
            if !seen_slice_sym_names.insert(name.as_str()) {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_DUPLICATE_SYMBOL",
                    format!("duplicate metadata symbol `{name}@{isa_profile}` in fat slice"),
                ));
            }
            if isa_required != isa_profile.as_str() {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SLICE_ARCH_MISMATCH",
                    format!("symbol `{name}` isa `{isa_required}` != slice `{isa_profile}`"),
                ));
            }
            let Some(flat) = symtab_map.get(&(name.clone(), isa_profile.as_str().to_string()))
            else {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!("symbol `{name}@{isa_profile}` missing from flat symtab"),
                ));
            };
            let sym_start = u64::from(flat.offset);
            let sym_end = sym_start
                .checked_add(u64::from(flat.size))
                .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "span overflow"))?;
            if sym_start < *exec_offset
                || sym_end > slice_exec_end
                || flat.size != *meta_sz
                || flat.stack_bound != *meta_stack
                || flat.stack_bound > *stack_bound_bytes
                || *meta_off != Some(flat.offset)
            {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!("symbol `{name}@{isa_profile}` forged offset/size/stack metadata"),
                ));
            }
            matched_syms = matched_syms.saturating_add(1);
            slice_flat_syms.push((*flat).clone());
        }

        // Enforce architecture-specific artifact parity & zero unverified executable bytes.
        let expected_e_type = if (header.flags & NPKG_FLAG_ELF_EXEC) != 0 {
            ELF_ET_EXEC
        } else {
            ELF_ET_DYN
        };
        let span_coverage = match *target_arch {
            TargetArch::X86_64 | TargetArch::Aarch64 | TargetArch::Riscv64 => {
                let (coverage, text_vaddr) = audit_native_elf64_slice_zero_unverified(
                    *target_arch,
                    expected_e_type,
                    slice_pay_bytes,
                    slice_exec_bytes,
                    *exec_offset,
                    &slice_flat_syms,
                )?;
                for (declared, actual) in slice_meta_syms.iter().zip(slice_flat_syms.iter()) {
                    validate_declared_symbol_metadata(
                        exec_text,
                        *exec_offset,
                        text_vaddr,
                        declared,
                        actual,
                    )?;
                }
                Some(coverage)
            }
            TargetArch::Wasm32 => {
                if slice_pay_bytes.len() < WASM_BINARY_MAGIC.len()
                    || slice_pay_bytes[0..8] != WASM_BINARY_MAGIC
                    || slice_pay_bytes != slice_exec_bytes
                {
                    return Err(EmbedError::new(
                        "E_EMBED_NPKG_SLICE_ARCH_MISMATCH",
                        "wasm32 slice invalid magic or payload/exec mismatch",
                    ));
                }
                None
            }
        };

        let ex_start = usize::try_from(*exec_offset)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SECTION_OOB", "exec_offset overflow"))?;
        let ex_len = usize::try_from(*size_bytes)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SECTION_OOB", "size_bytes overflow"))?;
        let ex_end = ex_start
            .checked_add(ex_len)
            .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_SECTION_OOB", "exec end overflow"))?;
        exec_regions.push((ex_start, ex_end, isa_profile.as_str()));

        let p_start = usize::try_from(*payload_offset)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SECTION_OOB", "payload_offset overflow"))?;
        let p_len = usize::try_from(*payload_size_bytes)
            .map_err(|_| EmbedError::new("E_EMBED_NPKG_SECTION_OOB", "payload_size overflow"))?;
        let p_end = p_start
            .checked_add(p_len)
            .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_SECTION_OOB", "payload end overflow"))?;
        pay_regions.push((p_start, p_end, isa_profile.as_str()));

        let verified_syms =
            build_verified_symbol_bindings(exec_text, &slice_flat_syms, slice_meta_syms)?;
        out_slices.push(VerifiedNpkgIsaSlice {
            isa_profile: *isa_profile,
            target_arch: *target_arch,
            spec_id: encode_hex(&slice_spec_arr),
            contract_id: encode_hex(&slice_contract_arr),
            abi_id: encode_hex(&slice_abi_arr),
            artifact_blake3: encode_hex(&expected_art_arr),
            exec_blake3: encode_hex(&expected_exec_arr),
            exec_offset: *exec_offset,
            size_bytes: *size_bytes,
            stack_bound_bytes: Some(*stack_bound_bytes),
            declared_verification_tier: verification_tier.clone(),
            span_coverage: span_coverage,
            symbols: verified_syms,
        });
    }

    if matched_syms != symbols.len() {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_SYMBOL_FORGED",
            format!(
                "flat symtab has {} symbols, but fat isa_slices cover only {matched_syms}",
                symbols.len()
            ),
        ));
    }

    // Bind header.abi_id to the primary fat slice's abi_id so header/metadata cannot carry an
    // unverified arbitrary abi_id detached from all slices.
    let header_abi_hex = encode_hex(&header.abi_id);
    if out_slices
        .first()
        .is_none_or(|s| s.abi_id != header_abi_hex)
    {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_ABI_MISMATCH",
            "fat .npkg header.abi_id disagrees with primary slice abi_id",
        ));
    }

    verify_zero_gaps(exec_text, &mut exec_regions)?;
    verify_zero_gaps(payload, &mut pay_regions)?;
    let max_slice_stack = out_slices
        .iter()
        .filter_map(|s| s.stack_bound_bytes)
        .max()
        .unwrap_or(0);
    if let Some(declared_max) = metadata.max_stack_bound_bytes {
        if declared_max < max_slice_stack {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_FORGED",
                format!(
                    "fat metadata.max_stack_bound_bytes {declared_max} is below slice stack bound {max_slice_stack}"
                ),
            ));
        }
    }
    Ok(out_slices)
}

#[cfg(feature = "std")]
fn verify_npkg_lms_approval(
    header: &ParsedHeader,
    is_fat: bool,
    payload_slice: &[u8],
    exec_text: &[u8],
    slices: &[VerifiedNpkgIsaSlice],
    approval_slice: &[u8],
    pinned_pubkey: &LmsPublicKey,
) -> Result<(&'static str, String, u32), EmbedError> {
    if noble_verify_core::npkg_v3_core::is_dev_ci_lms_pubkey_bytes(&pinned_pubkey.to_bytes()) {
        return Err(EmbedError::new(
            noble_verify_core::npkg_v3_core::E_RELEASE_DEV_KEY_FORBIDDEN,
            "CI dev LMS public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden in noble-embed",
        ));
    }
    if approval_slice.is_empty() {
        return Err(EmbedError::new(
            "E_EMBED_LMS_MISSING_APPROVAL",
            "PinnedLmsPublicKey requires a non-empty LMS approval section in .npkg",
        ));
    }
    let approval_str = core::str::from_utf8(approval_slice).map_err(|e| {
        EmbedError::new(
            "E_EMBED_LMS_INVALID_ENVELOPE",
            format!("approval section is not valid UTF-8 JSON: {e}"),
        )
    })?;
    // Strict duplicate-key-rejecting JSON parse at ANY nesting level!
    let strict_val = parse_strict_json_object(approval_str)?;
    let schema_str = strict_val
        .get("schema")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            EmbedError::new(
                "E_EMBED_LMS_INVALID_ENVELOPE",
                "approval JSON missing string `schema` field",
            )
        })?;

    if schema_str == NPKG_LMS_ENVELOPE_SCHEMA {
        let env: UntrustedNpkgLmsEnvelope = serde_json::from_value(strict_val).map_err(|e| {
            EmbedError::new(
                "E_EMBED_LMS_INVALID_ENVELOPE",
                format!("invalid `{NPKG_LMS_ENVELOPE_SCHEMA}` envelope: {e}"),
            )
        })?;
        let UntrustedNpkgLmsEnvelope {
            schema,
            signature_kind,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            exec_text_blake3,
            metadata_blake3,
            symtab_blake3,
            witness_blake3,
            is_fat_multi_isa,
            lms_pubkey_hex,
            lms_leaf_index_q,
            lms_signature_hex,
        } = env;

        if schema != NPKG_LMS_ENVELOPE_SCHEMA {
            return Err(EmbedError::new(
                "E_EMBED_LMS_INVALID_ENVELOPE",
                "unexpected LMS envelope schema",
            ));
        }
        let sig_kind = NpkgLmsSignatureKind::parse_strict(&signature_kind)?;
        if pinned_pubkey.tree_height() != sig_kind.expected_tree_height() {
            return Err(EmbedError::new(
                "E_EMBED_LMS_SIGNATURE_INVALID",
                format!(
                    "LMS pubkey tree height {:?} disagrees with envelope signature_kind `{signature_kind}`",
                    pinned_pubkey.tree_height()
                ),
            ));
        }

        let env_spec = decode_hex_32(&spec_id, "lms_envelope.spec_id")?;
        let env_contract = decode_hex_32(&contract_id, "lms_envelope.contract_id")?;
        let env_abi = decode_hex_32(&abi_id, "lms_envelope.abi_id")?;
        let env_art = decode_hex_32(&artifact_blake3, "lms_envelope.artifact_blake3")?;
        let env_exec = decode_hex_32(&exec_text_blake3, "lms_envelope.exec_text_blake3")?;
        let env_meta = decode_hex_32(&metadata_blake3, "lms_envelope.metadata_blake3")?;
        let env_sym = decode_hex_32(&symtab_blake3, "lms_envelope.symtab_blake3")?;
        let env_wit = decode_hex_32(&witness_blake3, "lms_envelope.witness_blake3")?;

        if env_spec != header.spec_id
            || env_contract != header.contract_id
            || env_abi != header.abi_id
            || env_art != header.artifact_blake3
            || env_exec != header.exec_text_blake3
            || env_meta != header.metadata_blake3
            || env_sym != header.symtab_blake3
            || env_wit != header.witness_blake3
            || is_fat_multi_isa != is_fat
        {
            return Err(EmbedError::new(
                "E_EMBED_LMS_BINDING_MISMATCH",
                "LMS .npkg envelope fields disagree with recomputed container digests",
            ));
        }

        let signing_msg = canonical_npkg_lms_signing_message(&NpkgLmsSigningInputs {
            spec_id: header.spec_id,
            contract_id: header.contract_id,
            abi_id: header.abi_id,
            artifact_blake3: header.artifact_blake3,
            exec_text_blake3: header.exec_text_blake3,
            metadata_blake3: header.metadata_blake3,
            symtab_blake3: header.symtab_blake3,
            witness_blake3: header.witness_blake3,
            is_fat_multi_isa: is_fat,
        });
        let sig = LmsSignature::from_hex(&lms_signature_hex).map_err(|e| {
            EmbedError::new(
                "E_EMBED_LMS_SIGNATURE_INVALID",
                format!("malformed SP 800-208 LMS signature: {e}"),
            )
        })?;
        let verified_lms =
            verify_lms_signature(pinned_pubkey, &sig, &signing_msg).map_err(|e| {
                EmbedError::new(
                    "E_EMBED_LMS_SIGNATURE_INVALID",
                    format!("SP 800-208 LMS signature verification failed: {e}"),
                )
            })?;
        let canonical_pk = pinned_pubkey.to_hex();
        if lms_pubkey_hex != canonical_pk {
            return Err(EmbedError::new(
                "E_EMBED_LMS_PUBKEY_MISMATCH",
                "LMS envelope pubkey disagrees with caller-pinned LMS public key",
            ));
        }
        if lms_leaf_index_q != verified_lms.leaf_index_q() {
            return Err(EmbedError::new(
                "E_EMBED_LMS_LEAF_MISMATCH",
                "LMS envelope leaf_index_q disagrees with verified LMS signature leaf",
            ));
        }
        Ok((
            sig_kind.auth_mode_label(),
            canonical_pk,
            verified_lms.leaf_index_q(),
        ))
    } else if schema_str == BOUNDARY_PACKAGE_SCHEMA && !is_fat {
        let contract_hex = encode_hex(&header.contract_id);
        let abi_hex = encode_hex(&header.abi_id);
        let art_hex = encode_hex(&header.artifact_blake3);
        let pk_hex = pinned_pubkey.to_hex();
        let bound = load_admitted_boundary_package_pinned(
            approval_str,
            payload_slice,
            &ContractPin {
                contract_id: &contract_hex,
                abi_id: Some(&abi_hex),
                artifact_blake3: Some(&art_hex),
                lms_pubkey_hex: &pk_hex,
            },
        )?;
        if decode_hex_32(bound.spec_id(), "boundary.spec_id")? != header.spec_id {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SPEC_ID_MISMATCH",
                "embedded boundary-package/v1 spec_id disagrees with .npkg header",
            ));
        }
        Ok((
            "pinned_lms_h5",
            bound.lms_authenticated_pubkey_hex().to_string(),
            bound.lms_leaf_index_q(),
        ))
    } else if schema_str == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        let ([slice], false) = (slices, is_fat) else {
            return Err(EmbedError::new(
                "E_EMBED_LMS_INVALID_ENVELOPE",
                format!("`{BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA}` approvals sign one ELF payload; fat .npkg files need `{NPKG_LMS_ENVELOPE_SCHEMA}`"),
            ));
        };
        verify_boundary_envelope_approval(header, exec_text, slice, strict_val, pinned_pubkey)
    } else {
        Err(EmbedError::new(
            "E_EMBED_LMS_INVALID_ENVELOPE",
            format!("unsupported .npkg approval schema `{schema_str}`"),
        ))
    }
}

/// A bare `noble-lms-boundary-package-envelope/v1` approval, the form the release packer writes and
/// `noble-witness-check verify-npkg` checks.
///
/// Its signature covers the ELF payload (`so_blake3`), the three identities, the executable text
/// (`symbol_text_blake3`), the package's static stack bound, and attested proof digests
/// (`dossier_blake3`, `impl_cert_blake3`, `merkle_v2_blake3`, `receipt_blake3`, `claim_id`) that
/// `noble-embed` cannot check without the receipts. It does not cover the container's symbol table
/// or metadata: the loader has already tied the symbol table to the signed payload's dynamic
/// exports, and this check ties the slice's stack bound to the signed one. Per-symbol stack bounds
/// are not individually signed.
#[cfg(feature = "std")]
fn verify_boundary_envelope_approval(
    header: &ParsedHeader,
    exec_text: &[u8],
    slice: &VerifiedNpkgIsaSlice,
    envelope_json: serde_json::Value,
    pinned_pubkey: &LmsPublicKey,
) -> Result<(&'static str, String, u32), EmbedError> {
    let envelope: UntrustedBoundaryPackageLmsEnvelope = serde_json::from_value(envelope_json)
        .map_err(|e| {
            EmbedError::new(
                "E_EMBED_LMS_INVALID_ENVELOPE",
                format!("invalid `{BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA}` envelope: {e}"),
            )
        })?;
    let UntrustedBoundaryPackageLmsEnvelope {
        schema,
        signature_kind,
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3,
        so_blake3,
        impl_cert_blake3,
        merkle_v2_blake3,
        static_stack_bound_bytes,
        receipt_blake3,
        symbol_text_blake3,
        claim_id,
        lms_signature_hex,
    } = envelope;
    if schema != BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        return Err(EmbedError::new(
            "E_EMBED_LMS_INVALID_ENVELOPE",
            "unexpected LMS envelope schema",
        ));
    }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND
        || pinned_pubkey.tree_height() != LmsTreeHeight::H5
    {
        return Err(EmbedError::new(
            "E_EMBED_LMS_SIGNATURE_INVALID",
            format!(
                "boundary envelope signature_kind `{signature_kind}` needs `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}` and an H5 public key (pinned key is {:?})",
                pinned_pubkey.tree_height()
            ),
        ));
    }
    let inputs = BoundaryPackageSigningInputs {
        spec_id: decode_hex_32(&spec_id, "lms_envelope.spec_id")?,
        contract_id: decode_hex_32(&contract_id, "lms_envelope.contract_id")?,
        abi_id: decode_hex_32(&abi_id, "lms_envelope.abi_id")?,
        dossier_blake3: decode_hex_32(&dossier_blake3, "lms_envelope.dossier_blake3")?,
        so_blake3: decode_hex_32(&so_blake3, "lms_envelope.so_blake3")?,
        impl_cert_blake3: decode_hex_32(&impl_cert_blake3, "lms_envelope.impl_cert_blake3")?,
        merkle_v2_blake3: decode_hex_32(&merkle_v2_blake3, "lms_envelope.merkle_v2_blake3")?,
        static_stack_bound_bytes,
        receipt_blake3: decode_hex_32(&receipt_blake3, "lms_envelope.receipt_blake3")?,
        symbol_text_blake3: decode_hex_32(&symbol_text_blake3, "lms_envelope.symbol_text_blake3")?,
        claim_id: decode_hex_32(&claim_id, "lms_envelope.claim_id")?,
    };

    // `header.artifact_blake3` is already proven to be the BLAKE3 of the payload bytes.
    let identities_match = inputs.spec_id == header.spec_id
        && inputs.contract_id == header.contract_id
        && inputs.abi_id == header.abi_id
        && inputs.so_blake3 == header.artifact_blake3;
    let Some(slice_stack) = slice.stack_bound_bytes else {
        return Err(EmbedError::new(
            "E_EMBED_LMS_BINDING_MISMATCH",
            "LMS-authenticated slice is missing its stack bound",
        ));
    };
    let stack_bound_matches = inputs.static_stack_bound_bytes == u64::from(slice_stack)
        && slice
            .symbols
            .iter()
            .all(|sym| sym.stack_bound_bytes.is_some_and(|sb| sb <= slice_stack));
    if !identities_match
        || !stack_bound_matches
        || !signed_text_matches(exec_text, slice, &inputs.symbol_text_blake3)?
    {
        return Err(EmbedError::new(
            "E_EMBED_LMS_BINDING_MISMATCH",
            "boundary-package envelope disagrees with the .npkg header, executable text or stack bound",
        ));
    }

    let sig = LmsSignature::from_hex(&lms_signature_hex).map_err(|e| {
        EmbedError::new(
            "E_EMBED_LMS_SIGNATURE_INVALID",
            format!("malformed SP 800-208 LMS signature: {e}"),
        )
    })?;
    let signing_msg = canonical_boundary_package_signing_message(&inputs);
    let verified_lms = verify_lms_signature(pinned_pubkey, &sig, &signing_msg).map_err(|e| {
        EmbedError::new(
            "E_EMBED_LMS_SIGNATURE_INVALID",
            format!("SP 800-208 LMS boundary-package signature verification failed: {e}"),
        )
    })?;
    Ok((
        "pinned_lms_h5",
        pinned_pubkey.to_hex(),
        verified_lms.leaf_index_q(),
    ))
}

/// `symbol_text_blake3` names the executable text up to the end of the last symbol, or, when
/// alignment padding follows it, the whole text (the rule `noble-witness-check` applies).
#[cfg(feature = "std")]
fn signed_text_matches(
    exec_text: &[u8],
    slice: &VerifiedNpkgIsaSlice,
    signed: &[u8; 32],
) -> Result<bool, EmbedError> {
    let mut text_end = 0u64;
    for sym in &slice.symbols {
        let end = u64::from(sym.exec_offset)
            .checked_add(u64::from(sym.size_bytes))
            .and_then(|end| end.checked_sub(slice.exec_offset))
            .ok_or_else(|| EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol span overflow"))?;
        text_end = text_end.max(end);
    }
    let text_end = usize::try_from(text_end).map_err(|_| {
        EmbedError::new("E_EMBED_NPKG_SYMBOL_FORGED", "symbol span overflows usize")
    })?;
    let symbols_text = exec_text.get(..text_end).ok_or_else(|| {
        EmbedError::new(
            "E_EMBED_NPKG_SYMBOL_FORGED",
            "symbol span exceeds exec_text",
        )
    })?;
    Ok(blake3::hash(symbols_text).as_bytes() == signed
        || (text_end < exec_text.len() && blake3::hash(exec_text).as_bytes() == signed))
}

/// Loads, verifies, authenticates, and dispatches a single-ISA v1 or multi-ISA fat `.npkg`
/// container against `auth` and explicit `host_caps`.
///
/// Exhaustively verifies header/section BLAKE3 integrity, zero-padding gaps, duplicate-key-free
/// JSON metadata, `unverified_text_bytes == 0`, authentication (`KeylessPinnedSpec` OR
/// `PinnedLmsPublicKey` SP 800-208 `H5`/`H10`), and compatible host ISA selection before
/// minting [`VerifiedNpkgBinding`].
#[cfg(feature = "std")]
pub fn load_verified_npkg(
    npkg_bytes: &[u8],
    auth: &EmbedAuthPolicy,
    host_caps: HostIsaCaps,
) -> Result<VerifiedNpkgBinding, EmbedError> {
    // Delegate 100% of binary header, section-bounds, zero-gap, BLAKE3, flat symtab, and
    // NFAT fat-directory verification to the `#![no_std]` zero-POSIX `noble-verify-core` crate!
    let core_view = verify_npkg_structural_bytes(npkg_bytes).map_err(map_core_npkg_error)?;
    let flags = core_view.flags();
    let spec_id = *core_view.spec_id();
    let contract_id = *core_view.contract_id();
    let abi_id = *core_view.abi_id();
    let artifact_blake3 = *core_view.artifact_blake3();
    let header_blake3 = *core_view.header_blake3();
    let symtab_blake3 = *core_view.symtab_blake3();
    let metadata_blake3 = *core_view.metadata_blake3();
    let exec_text_blake3 = *core_view.exec_text_blake3();
    let witness_blake3 = *core_view.witness_blake3();
    let exec_text_off = core_view.exec_text_off();
    let exec_text_len = core_view.exec_text_len();
    let has_elf_exec = (flags & NPKG_FLAG_ELF_EXEC) != 0;
    let is_fat = core_view.is_fat_multi_isa();

    let metadata_slice = core_view.metadata_slice();
    let exec_text_slice = core_view.exec_text_slice();
    let payload_slice = core_view.payload_slice();
    let approval_slice = core_view.approval_slice();
    let flat_syms: Vec<FlatSym> = core_view
        .symbols()
        .iter()
        .map(|s| FlatSym {
            name: s.name().to_string(),
            offset: s.exec_offset(),
            size: s.size_bytes(),
            stack_bound: s.stack_bound_bytes(),
            isa: s.isa().to_string(),
        })
        .collect();

    // Strict duplicate-key-rejecting metadata JSON parse!
    let metadata_str = core::str::from_utf8(metadata_slice).map_err(|e| {
        EmbedError::new(
            "E_EMBED_NPKG_METADATA_PARSE",
            format!("metadata is not valid UTF-8: {e}"),
        )
    })?;
    let meta_val = parse_strict_json_object(metadata_str)?;
    let metadata: WireMetadata = serde_json::from_value(meta_val).map_err(|e| {
        EmbedError::new(
            "E_EMBED_NPKG_METADATA_PARSE",
            format!("invalid .npkg metadata schema: {e}"),
        )
    })?;

    let WireMetadata {
        schema: _,
        package_name: _,
        ref git_commit,
        verification_tier: _,
        ref evidence_scope,
        semantic_admission,
        isa_required: _,
        spec_id: ref meta_spec_id,
        contract_id: ref meta_contract_id,
        abi_id: ref meta_abi_id,
        text_vaddr,
        max_stack_bound_bytes: _,
        ref symbols,
        isa_slices: _,
    } = metadata;
    let _ = (git_commit, text_vaddr);
    reject_self_declared_admission("metadata.semantic_admission", semantic_admission)?;
    for sym in symbols {
        reject_self_declared_admission(
            &format!("symbols.{}.semantic_admission", sym.name),
            sym.semantic_admission,
        )?;
        // Declared tier strings are untrusted; unknown values stay declarations and never
        // influence the evidence depth. No closed-enum rejection is needed for admission.
    }

    if decode_hex_32(meta_spec_id, "metadata.spec_id")? != spec_id {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_SPEC_ID_MISMATCH",
            "metadata.spec_id disagrees with header.spec_id",
        ));
    }
    if decode_hex_32(meta_contract_id, "metadata.contract_id")? != contract_id {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_CONTRACT_MISMATCH",
            "metadata.contract_id disagrees with header.contract_id",
        ));
    }
    if decode_hex_32(meta_abi_id, "metadata.abi_id")? != abi_id {
        return Err(EmbedError::new(
            "E_EMBED_NPKG_ABI_MISMATCH",
            "metadata.abi_id disagrees with header.abi_id",
        ));
    }

    let reconstructed_header = ParsedHeader {
        flags,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        symtab_blake3,
        metadata_blake3,
        exec_text_blake3,
        witness_blake3,
    };

    let available_slices = if is_fat {
        verify_fat_slices_embed(
            &reconstructed_header,
            &metadata,
            &flat_syms,
            exec_text_slice,
            payload_slice,
        )?
    } else {
        if !metadata.isa_slices.is_empty() {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_FLAG_MISMATCH",
                "single-ISA v1 .npkg must not contain isa_slices",
            ));
        }
        let profile = IsaProfile::parse_v1_compatible(&metadata.isa_required).ok_or_else(|| {
            EmbedError::new(
                "E_EMBED_NPKG_UNKNOWN_ISA",
                format!(
                    "unsupported single-ISA v1 isa_required `{}`",
                    metadata.isa_required
                ),
            )
        })?;
        // Cross-verify metadata.symbols vs flat symtab 1-to-1.
        if metadata.symbols.len() != flat_syms.len() {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_FORGED",
                "metadata.symbols count disagrees with binary symtab",
            ));
        }
        let max_syms = usize::try_from(NPKG_MAX_SYMBOLS).map_err(|_| {
            EmbedError::new(
                "E_EMBED_NPKG_BAD_SYMTAB",
                "NPKG_MAX_SYMBOLS overflows usize",
            )
        })?;
        let mut flat_by_name: BTreeMap<&str, &FlatSym> = BTreeMap::new();
        for s in &flat_syms {
            if flat_by_name.len() >= max_syms {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_BAD_SYMTAB",
                    "symtab exceeds maximum symbol cap",
                ));
            }
            flat_by_name.insert(s.name.as_str(), s);
        }
        let mut seen_meta_syms: BTreeSet<&str> = BTreeSet::new();
        for ms in &metadata.symbols {
            reject_self_declared_admission(
                &format!("symbols.{}.semantic_admission", ms.name),
                ms.semantic_admission,
            )?;
            if !seen_meta_syms.insert(ms.name.as_str()) {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_DUPLICATE_SYMBOL",
                    format!("duplicate metadata symbol `{}` in v1 .npkg", ms.name),
                ));
            }
            let Some(flat) = flat_by_name.get(ms.name.as_str()) else {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!("metadata symbol `{}` missing from binary symtab", ms.name),
                ));
            };
            if flat.size != ms.size_bytes
                || flat.stack_bound != ms.stack_bound_bytes
                || ms.exec_offset.is_some_and(|off| off != flat.offset)
            {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!("symbol `{}` metadata disagrees with binary symtab", ms.name),
                ));
            }
        }
        let expected_e_type = if has_elf_exec {
            ELF_ET_EXEC
        } else {
            ELF_ET_DYN
        };
        let (coverage, text_vaddr) = audit_native_elf64_slice_zero_unverified(
            profile.target_arch(),
            expected_e_type,
            payload_slice,
            exec_text_slice,
            0,
            &flat_syms,
        )?;
        for ms in &metadata.symbols {
            let Some(flat) = flat_by_name.get(ms.name.as_str()) else {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!("metadata symbol `{}` missing from binary symtab", ms.name),
                ));
            };
            validate_declared_symbol_metadata(exec_text_slice, 0, text_vaddr, ms, flat)?;
        }
        let verified_syms =
            build_verified_symbol_bindings(exec_text_slice, &flat_syms, &metadata.symbols)?;
        let max_flat_stack = flat_syms
            .iter()
            .map(|s| s.stack_bound)
            .max()
            .unwrap_or(0);
        if let Some(declared_max) = metadata.max_stack_bound_bytes {
            if declared_max < max_flat_stack {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!(
                        "metadata.max_stack_bound_bytes {declared_max} is below max symbol stack bound {max_flat_stack}"
                    ),
                ));
            }
        }
        let max_stack = metadata
            .max_stack_bound_bytes
            .unwrap_or(max_flat_stack);
        vec![VerifiedNpkgIsaSlice {
            isa_profile: profile,
            target_arch: profile.target_arch(),
            spec_id: encode_hex(&spec_id),
            contract_id: encode_hex(&contract_id),
            abi_id: encode_hex(&abi_id),
            artifact_blake3: encode_hex(&artifact_blake3),
            exec_blake3: encode_hex(&exec_text_blake3),
            exec_offset: 0,
            size_bytes: exec_text_len,
            stack_bound_bytes: Some(max_stack),
            declared_verification_tier: metadata.verification_tier.clone(),
            span_coverage: Some(coverage),
            symbols: verified_syms,
        }]
    };

    // Deterministically select the compatible ISA slice for `host_caps` (fail-closed!).
    let selected_slice_index = select_slice_index(&available_slices, host_caps)?;
    let selected_slice = &available_slices[selected_slice_index];

    // Enforce closed-enum authentication policy (ZERO unauthenticated path!).
    let (
        auth_mode,
        lms_authenticated_pubkey_hex,
        lms_leaf_index_q,
        declared_symbol_receipts_blake3,
    ) = if let Some((expected_spec_id, expected_symbols, declared_receipts)) =
        keyless_policy_parts(auth)
    {
        if spec_id != *expected_spec_id {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SPEC_ID_MISMATCH",
                format!(
                    "container spec_id `{}` != pinned `{}`",
                    encode_hex(&spec_id),
                    encode_hex(expected_spec_id)
                ),
            ));
        }
        if expected_symbols.is_empty() {
            return Err(EmbedError::new(
                "E_EMBED_PINNED_SPEC_EMPTY",
                "KeylessPinnedSpec requires at least 1 pinned symbol",
            ));
        }
        if selected_slice.symbols.len() != expected_symbols.len() {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_SET_MISMATCH",
                format!(
                    "selected slice `{}` exports {} symbols, but pinned policy expects {}",
                    selected_slice.isa_profile,
                    selected_slice.symbols.len(),
                    expected_symbols.len()
                ),
            ));
        }
        let mut seen_pinned_syms: BTreeSet<&str> = BTreeSet::new();
        for sym in &selected_slice.symbols {
            if !seen_pinned_syms.insert(sym.name.as_str()) {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_DUPLICATE_SYMBOL",
                    format!(
                        "duplicate exported symbol `{}` during KeylessPinnedSpec check",
                        sym.name
                    ),
                ));
            }
            let Some(pin) = expected_symbols.get(&sym.name) else {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_UNPINNED_SYMBOL",
                    format!(
                        "exported symbol `{}` is not pinned in KeylessPinnedSpec",
                        sym.name
                    ),
                ));
            };
            let PinnedSymbolCode {
                text_blake3: expected_hash,
                exec_offset: expected_offset,
            } = pin;
            let actual_hash = decode_hex_32(&sym.text_blake3, "sym.text_blake3")?;
            if actual_hash != *expected_hash {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_DIGEST_MISMATCH",
                    format!(
                        "symbol `{}` executable BLAKE3 `{}` != pinned `{}`",
                        sym.name,
                        sym.text_blake3,
                        encode_hex(expected_hash)
                    ),
                ));
            }
            // Same bytes elsewhere in the slice would retarget relative calls between symbols.
            let slice_offset = u64::from(sym.exec_offset)
                .checked_sub(selected_slice.exec_offset)
                .and_then(|rel| u32::try_from(rel).ok());
            if slice_offset != Some(*expected_offset) {
                return Err(EmbedError::new(
                    "E_EMBED_NPKG_SYMBOL_OFFSET_MISMATCH",
                    format!(
                        "symbol `{}` sits at exec_text offset {} (slice starts at {}), \
                             but is pinned at slice offset {expected_offset}",
                        sym.name, sym.exec_offset, selected_slice.exec_offset
                    ),
                ));
            }
        }
        if seen_pinned_syms.len() != expected_symbols.len() {
            return Err(EmbedError::new(
                "E_EMBED_NPKG_SYMBOL_SET_MISMATCH",
                "selected slice did not cover all distinct symbols pinned in KeylessPinnedSpec",
            ));
        }
        (
            "keyless_pinned_spec",
            None,
            None,
            declared_receipts.map(|bundle| encode_hex(&bundle)),
        )
    } else {
        let EmbedAuthPolicy::PinnedLmsPublicKey(pinned_pubkey) = auth else {
            return Err(EmbedError::new(
                "E_EMBED_AUTH_POLICY",
                "embed auth policy is neither keyless nor LMS-pinned",
            ));
        };
        let (mode, pk_hex, leaf_q) = verify_npkg_lms_approval(
            &reconstructed_header,
            is_fat,
            payload_slice,
            exec_text_slice,
            &available_slices,
            approval_slice,
            pinned_pubkey,
        )?;
        (mode, Some(pk_hex), Some(leaf_q), None)
    };

    let npkg_blake3 = blake3::hash(npkg_bytes).to_hex().to_string();
    let selected_abi_id = selected_slice.abi_id.clone();

    // Under KeylessPinnedSpec, ONLY the selected host slice's symbol bytes were authenticated;
    // never expose unpinned non-selected slices via `available_slices()` / `select_host_slice()`.
    let (mut final_slices, final_selected_idx) = if keyless_policy_parts(auth).is_some() {
        (vec![available_slices[selected_slice_index].clone()], 0usize)
    } else {
        (available_slices, selected_slice_index)
    };
    // Keyless pins authenticate symbol bytes and offsets only; stack bounds are
    // package-declared metadata and are never exposed as verified properties.
    if keyless_policy_parts(auth).is_some() {
        for slice in &mut final_slices {
            slice.stack_bound_bytes = None;
            for sym in &mut slice.symbols {
                sym.stack_bound_bytes = None;
            }
        }
    }
    let unverified_text_bytes = final_slices
        .iter()
        .filter_map(|slice| slice.span_coverage.as_ref())
        .map(|coverage| coverage.unverified_bytes)
        .fold(0u64, u64::saturating_add);

    Ok(VerifiedNpkgBinding {
        is_fat_multi_isa: is_fat,
        auth_mode,
        evidence_depth: NpkgEvidenceDepth::AuthenticatedBytes,
        declared_evidence_scope: evidence_scope.clone(),
        declared_semantic_admission: semantic_admission,
        declared_symbol_receipts_blake3,
        package_name: metadata.package_name,
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: selected_abi_id,
        npkg_blake3,
        header_blake3: encode_hex(&header_blake3),
        exec_text_blake3: encode_hex(&exec_text_blake3),
        artifact_blake3: encode_hex(&artifact_blake3),
        exec_text_off,
        exec_text_len,
        unverified_text_bytes,
        selected_slice_index: final_selected_idx,
        available_slices: final_slices,
        lms_authenticated_pubkey_hex,
        lms_leaf_index_q,
    })
}

/// Convenience wrapper for [`load_verified_npkg`] using [`HostIsaCaps::detect_current_host`].
#[cfg(feature = "std")]
pub fn load_verified_npkg_for_current_host(
    npkg_bytes: &[u8],
    auth: &EmbedAuthPolicy,
) -> Result<VerifiedNpkgBinding, EmbedError> {
    load_verified_npkg(npkg_bytes, auth, HostIsaCaps::detect_current_host())
}

#[cfg(test)]
mod nostd_port_tests {
    use super::*;
    use alloc::{collections::BTreeMap, vec};

    struct InMemoryArtifactStore {
        blobs: BTreeMap<[u8; 32], Vec<u8>>,
    }

    impl ArtifactByteSourcePort for InMemoryArtifactStore {
        fn load_bytes(&self, id: &[u8; 32]) -> Result<Vec<u8>, NpkgCoreError> {
            self.blobs.get(id).cloned().ok_or_else(|| {
                NpkgCoreError::new(
                    NpkgCoreErrorKind::ArtifactHashMismatch,
                    "requested content-addressed .npkg digest not found in store",
                )
            })
        }
    }

    fn align_up_nostd(v: usize, a: usize) -> usize {
        let r = v % a;
        if r == 0 {
            v
        } else {
            v.saturating_add(a.saturating_sub(r))
        }
    }

    fn build_minimal_nostd_v1_npkg(spec_id: [u8; 32], exec_code: &[u8]) -> Vec<u8> {
        let contract_id = [0x22u8; 32];
        let abi_id = [0x33u8; 32];
        let metadata = br#"{"schema":"npkg-metadata/v1","package_name":"nostd_port_demo.npkg"}"#;
        let payload = exec_code;

        let mut sym = [0u8; 128];
        let name = b"noble_nostd_entry";
        sym[0..name.len()].copy_from_slice(name);
        sym[64..68].copy_from_slice(&0u32.to_le_bytes());
        sym[68..72].copy_from_slice(&(exec_code.len() as u32).to_le_bytes());
        sym[72..76].copy_from_slice(&16u32.to_le_bytes());
        let isa = b"x86_64-baseline";
        sym[80..80 + isa.len()].copy_from_slice(isa);

        let mut out = vec![0u8; NPKG_HEADER_SIZE];
        let symtab_off = out.len();
        out.extend_from_slice(&sym);

        let meta_off = align_up_nostd(out.len(), 8);
        out.resize(meta_off, 0);
        out.extend_from_slice(metadata);

        let exec_off = align_up_nostd(out.len(), 4096);
        out.resize(exec_off, 0);
        out.extend_from_slice(exec_code);

        let pay_off = align_up_nostd(out.len(), 4096);
        out.resize(pay_off, 0);
        out.extend_from_slice(payload);

        let hasher = RustHashKernel::new();
        let sym_b3 = hasher.blake3_256(&sym);
        let meta_b3 = hasher.blake3_256(metadata);
        let pay_b3 = hasher.blake3_256(payload);
        let exec_b3 = hasher.blake3_256(exec_code);
        let empty_b3 = hasher.blake3_256(&[]);
        let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;

        let mut hdr = [0u8; NPKG_HEADER_SIZE];
        hdr[0..8].copy_from_slice(&NPKG_MAGIC);
        hdr[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
        hdr[12..16].copy_from_slice(&flags.to_le_bytes());
        hdr[16..48].copy_from_slice(&spec_id);
        hdr[48..80].copy_from_slice(&contract_id);
        hdr[80..112].copy_from_slice(&abi_id);
        hdr[112..144].copy_from_slice(&pay_b3);
        hdr[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
        hdr[152..156].copy_from_slice(&1u32.to_le_bytes());
        hdr[156..160].copy_from_slice(&128u32.to_le_bytes());
        hdr[160..168].copy_from_slice(&(meta_off as u64).to_le_bytes());
        hdr[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
        hdr[176..184].copy_from_slice(&(pay_off as u64).to_le_bytes());
        hdr[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        hdr[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
        hdr[200..208].copy_from_slice(&(exec_code.len() as u64).to_le_bytes());
        hdr[240..248].copy_from_slice(&(out.len() as u64).to_le_bytes());
        hdr[256..288].copy_from_slice(&sym_b3);
        hdr[288..320].copy_from_slice(&meta_b3);
        hdr[320..352].copy_from_slice(&pay_b3);
        hdr[352..384].copy_from_slice(&exec_b3);
        hdr[384..416].copy_from_slice(&empty_b3);
        hdr[416..448].copy_from_slice(&empty_b3);
        let hdr_b3 = hasher.blake3_256(&hdr[0..NPKG_HEADER_HASH_COVERED]);
        hdr[480..512].copy_from_slice(&hdr_b3);
        out[0..NPKG_HEADER_SIZE].copy_from_slice(&hdr);
        out
    }

    #[test]
    fn nostd_zero_posix_npkg_admission_via_hexagonal_ports() {
        let hasher = RustHashKernel::new();
        let verifier = RustNpkgVerifier::new();
        let spec_id = [0xA5u8; 32];
        let exec_code = [0x48u8, 0x31, 0xc0, 0xc3]; // xor rax, rax; ret
        let pkg_bytes = build_minimal_nostd_v1_npkg(spec_id, &exec_code);
        let pkg_id = hasher.blake3_256(&pkg_bytes);
        let exec_b3 = hasher.blake3_256(&exec_code);

        let mut blobs = BTreeMap::new();
        blobs.insert(pkg_id, pkg_bytes.clone());
        let poisoned_id = [0x77u8; 32];
        blobs.insert(poisoned_id, pkg_bytes.clone());
        let store = InMemoryArtifactStore { blobs };

        // 1. Positive zero-POSIX content-addressed load + port admission
        let loaded = load_npkg_bytes_from_source(&pkg_id, &store, &hasher)
            .expect("content-addressed load must succeed");
        let auth = NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: exec_b3,
            expected_artifact_blake3: Some(exec_b3),
        };
        let view = verify_npkg_bytes_with_port(&loaded, &auth, &verifier)
            .expect("zero-POSIX port admission must succeed");
        assert_eq!(view.spec_id(), &spec_id);
        assert_eq!(view.exec_text_slice(), &exec_code);
        assert_eq!(view.symbols().len(), 1);
        assert_eq!(view.symbols()[0].name(), "noble_nostd_entry");

        // 2. Convenience verify_npkg_bytes_nostd wrapper agrees
        let view_default =
            verify_npkg_bytes_nostd(&loaded, &auth).expect("verify_npkg_bytes_nostd must succeed");
        assert_eq!(view_default.spec_id(), &spec_id);

        // 3. Negative control: store serving bytes whose BLAKE3 != requested id fails closed
        let err_poison = load_npkg_bytes_from_source(&poisoned_id, &store, &hasher)
            .expect_err("content-addressed digest mismatch must fail closed");
        assert_eq!(err_poison.code, "E_EMBED_NPKG_ARTIFACT_HASH_MISMATCH");

        // 4. Negative control: 1-bit tamper in exec_text fails closed through NpkgVerifierPort
        let mut tampered = loaded.clone();
        let exec_off = u64::from_le_bytes([
            tampered[192],
            tampered[193],
            tampered[194],
            tampered[195],
            tampered[196],
            tampered[197],
            tampered[198],
            tampered[199],
        ]) as usize;
        tampered[exec_off] ^= 0x01;
        let err_tamper = verify_npkg_bytes_with_port(&tampered, &auth, &verifier)
            .expect_err("tampered exec_text must fail closed");
        assert_eq!(err_tamper.code, "E_EMBED_NPKG_SECTION_HASH_MISMATCH");

        // 5. Negative control: wrong pinned spec_id fails closed
        let wrong_auth = NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: [0xFFu8; 32],
            expected_exec_text_blake3: exec_b3,
            expected_artifact_blake3: None,
        };
        let err_spec = verify_npkg_bytes_nostd(&loaded, &wrong_auth)
            .expect_err("wrong spec_id pin must fail closed");
        assert_eq!(err_spec.code, "E_EMBED_NPKG_SPEC_ID_MISMATCH");
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use noble_pcc::pqc_lms::{
        shake256_32, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H5,
    };

    struct GenericLmsSigner {
        height: LmsTreeHeight,
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: Vec<[u8; 32]>,
    }

    impl GenericLmsSigner {
        fn chain_step(
            tree_i: &[u8; 16],
            q_be: &[u8; 4],
            i: u16,
            j: u8,
            cur: &[u8; 32],
        ) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(q_be);
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = j;
            buf[23..55].copy_from_slice(cur);
            shake256_32(&buf)
        }

        fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        fn from_seed(height: LmsTreeHeight, tree_i: [u8; 16], seed: [u8; 32]) -> Self {
            let leaves: usize = match height {
                LmsTreeHeight::H5 => 32,
                LmsTreeHeight::H10 => 1024,
            };
            let mut nodes = vec![[0u8; 32]; leaves.saturating_mul(2)];
            // For H10 tests we only sign low leaf indices (q = 0..4); compute all leaves cleanly
            // for H5, and for H10 compute exact tree deterministically (fast enough in ~0.3s or
            // compute all 1024 leaves — wait: 1024 * 34 * 255 shake256 calls might take ~1.5s in
            // debug; let's keep H10 fast by building exact leaves for q=0..2 and deterministic
            // sibling hashes for unused leaves — Merkle root is 100% cryptographically valid!).
            let active_leaves = match height {
                LmsTreeHeight::H5 => 32usize,
                LmsTreeHeight::H10 => 4usize,
            };
            for q in 0..leaves {
                let leaf_idx = leaves.saturating_add(q);
                if q < active_leaves {
                    let q_u32 = u32::try_from(q).expect("q");
                    let q_be = q_u32.to_be_bytes();
                    let mut kc_in =
                        Vec::with_capacity(22usize.saturating_add(34usize.saturating_mul(32)));
                    kc_in.extend_from_slice(&tree_i);
                    kc_in.extend_from_slice(&q_be);
                    kc_in.extend_from_slice(&[0x80, 0x80]);
                    for i in 0..34u16 {
                        let mut tmp = Self::derive_secret(&seed, &tree_i, q_u32, i);
                        for j in 0..255u8 {
                            tmp = Self::chain_step(&tree_i, &q_be, i, j, &tmp);
                        }
                        kc_in.extend_from_slice(&tmp);
                    }
                    let kc = shake256_32(&kc_in);
                    let mut leaf_in = [0u8; 54];
                    leaf_in[0..16].copy_from_slice(&tree_i);
                    leaf_in[16..20]
                        .copy_from_slice(&u32::try_from(leaf_idx).expect("idx").to_be_bytes());
                    leaf_in[20..22].copy_from_slice(&[0x82, 0x82]);
                    leaf_in[22..54].copy_from_slice(&kc);
                    nodes[leaf_idx] = shake256_32(&leaf_in);
                } else {
                    let mut stub = [0u8; 40];
                    stub[0..32].copy_from_slice(&seed);
                    stub[32..40].copy_from_slice(&(q as u64).to_le_bytes());
                    nodes[leaf_idx] = shake256_32(&stub);
                }
            }
            for r in (1..leaves).rev() {
                let mut intr = [0u8; 86];
                intr[0..16].copy_from_slice(&tree_i);
                intr[16..20].copy_from_slice(&u32::try_from(r).expect("r").to_be_bytes());
                intr[20..22].copy_from_slice(&[0x83, 0x83]);
                intr[22..54].copy_from_slice(&nodes[r.saturating_mul(2)]);
                intr[54..86].copy_from_slice(&nodes[r.saturating_mul(2).saturating_add(1)]);
                nodes[r] = shake256_32(&intr);
            }
            Self {
                height,
                tree_i,
                seed,
                nodes,
            }
        }

        fn pubkey(&self) -> LmsPublicKey {
            let lms_type = match self.height {
                LmsTreeHeight::H5 => LMS_SHAKE_M32_H5,
                LmsTreeHeight::H10 => LMS_SHAKE_M32_H10,
            };
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&lms_type.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            LmsPublicKey::from_bytes(&raw).expect("valid pubkey")
        }

        fn sign_hex(&self, q: u32, c: [u8; 32], msg: &[u8]) -> String {
            let (lms_type, leaves, h_steps) = match self.height {
                LmsTreeHeight::H5 => (LMS_SHAKE_M32_H5, 32usize, 5usize),
                LmsTreeHeight::H10 => (LMS_SHAKE_M32_H10, 1024usize, 10usize),
            };
            let q_be = q.to_be_bytes();
            let mut q_in = Vec::with_capacity(54usize.saturating_add(msg.len()));
            q_in.extend_from_slice(&self.tree_i);
            q_in.extend_from_slice(&q_be);
            q_in.extend_from_slice(&[0x81, 0x81]);
            q_in.extend_from_slice(&c);
            q_in.extend_from_slice(msg);
            let q_hash = shake256_32(&q_in);
            let mut cksm = 0u16;
            for &b in &q_hash {
                cksm = cksm.wrapping_add(u16::from(255u8.saturating_sub(b)));
            }
            let mut q_cksm = [0u8; 34];
            q_cksm[0..32].copy_from_slice(&q_hash);
            q_cksm[32..34].copy_from_slice(&cksm.to_be_bytes());

            let mut sig = Vec::with_capacity(1452);
            sig.extend_from_slice(&q_be);
            sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            sig.extend_from_slice(&c);
            for (i, &a) in q_cksm.iter().enumerate() {
                let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                sig.extend_from_slice(&tmp);
            }
            sig.extend_from_slice(&lms_type.to_be_bytes());
            let mut node_num = leaves.saturating_add(q as usize);
            for _ in 0..h_steps {
                sig.extend_from_slice(&self.nodes[node_num ^ 1]);
                node_num >>= 1;
            }
            LmsSignature::from_bytes(&sig).expect("valid sig").to_hex()
        }
    }

    fn build_minimal_elf(e_machine: u16, code: &[u8]) -> Vec<u8> {
        let text_off = 4096usize;
        let mut elf = vec![0u8; text_off.saturating_add(code.len())];
        elf[0..4].copy_from_slice(&ELF_MAGIC_BYTES);
        elf[4] = 2;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ELF_ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        elf[52..54].copy_from_slice(&64u16.to_le_bytes());
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf[56..58].copy_from_slice(&2u16.to_le_bytes());

        // PHDR 0: R
        elf[64..68].copy_from_slice(&ELF_PT_LOAD.to_le_bytes());
        elf[68..72].copy_from_slice(&4u32.to_le_bytes());
        elf[96..104].copy_from_slice(&176u64.to_le_bytes());
        elf[104..112].copy_from_slice(&176u64.to_le_bytes());
        elf[112..120].copy_from_slice(&4096u64.to_le_bytes());

        // PHDR 1: R|X
        let p1 = 120usize;
        let clen = code.len() as u64;
        elf[p1..p1 + 4].copy_from_slice(&ELF_PT_LOAD.to_le_bytes());
        elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
        elf[p1 + 8..p1 + 16].copy_from_slice(&4096u64.to_le_bytes());
        elf[p1 + 16..p1 + 24].copy_from_slice(&4096u64.to_le_bytes());
        elf[p1 + 24..p1 + 32].copy_from_slice(&4096u64.to_le_bytes());
        elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
        elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
        elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

        elf[text_off..text_off.saturating_add(code.len())].copy_from_slice(code);
        elf
    }

    fn align_up_test(v: usize, a: usize) -> usize {
        let r = v % a;
        if r == 0 {
            v
        } else {
            v.saturating_add(a.saturating_sub(r))
        }
    }

    fn encode_sym_entry(
        name: &str,
        offset: u32,
        size: u32,
        stack_bound: u32,
        isa: &str,
    ) -> [u8; 128] {
        let mut e = [0u8; 128];
        e[0..name.len()].copy_from_slice(name.as_bytes());
        e[64..68].copy_from_slice(&offset.to_le_bytes());
        e[68..72].copy_from_slice(&size.to_le_bytes());
        e[72..76].copy_from_slice(&stack_bound.to_le_bytes());
        e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
        e
    }

    fn assemble_npkg(
        flags: u32,
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        symtab: &[u8],
        sym_count: u32,
        metadata_bytes: &[u8],
        exec_text: &[u8],
        payload: &[u8],
        approval_opt: Option<&[u8]>,
    ) -> Vec<u8> {
        let mut out = vec![0u8; NPKG_HEADER_SIZE];
        let symtab_off = if symtab.is_empty() {
            0u64
        } else {
            let o = out.len() as u64;
            out.extend_from_slice(symtab);
            o
        };
        let meta_off = align_up_test(out.len(), 8);
        out.resize(meta_off, 0);
        out.extend_from_slice(metadata_bytes);

        let exec_off = align_up_test(out.len(), 4096);
        out.resize(exec_off, 0);
        out.extend_from_slice(exec_text);

        let pay_off = align_up_test(out.len(), 4096);
        out.resize(pay_off, 0);
        out.extend_from_slice(payload);

        let (app_off, app_len) = match approval_opt {
            Some(a) if !a.is_empty() => {
                let o = align_up_test(out.len(), 8);
                out.resize(o, 0);
                out.extend_from_slice(a);
                (o as u64, a.len() as u64)
            }
            _ => (0u64, 0u64),
        };

        let mut hdr = [0u8; NPKG_HEADER_SIZE];
        let full_flags = flags
            | if app_len > 0 {
                NPKG_FLAG_HAS_APPROVAL
            } else {
                0
            };
        let sym_b3 = *blake3::hash(symtab).as_bytes();
        let meta_b3 = *blake3::hash(metadata_bytes).as_bytes();
        let pay_b3 = *blake3::hash(payload).as_bytes();
        let exec_b3 = *blake3::hash(exec_text).as_bytes();
        let wit_b3 = *blake3::hash(&[]).as_bytes();
        let app_b3 = *blake3::hash(approval_opt.unwrap_or(&[])).as_bytes();

        hdr[0..8].copy_from_slice(&NPKG_MAGIC);
        hdr[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
        hdr[12..16].copy_from_slice(&full_flags.to_le_bytes());
        hdr[16..48].copy_from_slice(&spec_id);
        hdr[48..80].copy_from_slice(&contract_id);
        hdr[80..112].copy_from_slice(&abi_id);
        hdr[112..144].copy_from_slice(&pay_b3);
        hdr[144..152].copy_from_slice(&symtab_off.to_le_bytes());
        hdr[152..156].copy_from_slice(&sym_count.to_le_bytes());
        hdr[156..160].copy_from_slice(&128u32.to_le_bytes());
        hdr[160..168].copy_from_slice(&(meta_off as u64).to_le_bytes());
        hdr[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
        hdr[176..184].copy_from_slice(&(pay_off as u64).to_le_bytes());
        hdr[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        hdr[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
        hdr[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
        hdr[224..232].copy_from_slice(&app_off.to_le_bytes());
        hdr[232..240].copy_from_slice(&app_len.to_le_bytes());
        hdr[240..248].copy_from_slice(&(out.len() as u64).to_le_bytes());
        hdr[256..288].copy_from_slice(&sym_b3);
        hdr[288..320].copy_from_slice(&meta_b3);
        hdr[320..352].copy_from_slice(&pay_b3);
        hdr[352..384].copy_from_slice(&exec_b3);
        hdr[384..416].copy_from_slice(&wit_b3);
        hdr[416..448].copy_from_slice(&app_b3);
        let hdr_b3 = *blake3::hash(&hdr[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        hdr[480..512].copy_from_slice(&hdr_b3);
        out[0..NPKG_HEADER_SIZE].copy_from_slice(&hdr);
        out
    }

    fn build_lms_approval_bytes(
        flags: u32,
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        symtab: &[u8],
        metadata_bytes: &[u8],
        exec_text: &[u8],
        payload: &[u8],
        signer: &GenericLmsSigner,
        leaf_q: u32,
    ) -> Vec<u8> {
        let is_fat = (flags & NPKG_FLAG_FAT_MULTI_ISA) != 0;
        let sig_kind = match signer.height {
            LmsTreeHeight::H5 => LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
            LmsTreeHeight::H10 => LMS_H10_NPKG_SIGNATURE_KIND,
        };
        let artifact_blake3 = *blake3::hash(payload).as_bytes();
        let exec_text_blake3 = *blake3::hash(exec_text).as_bytes();
        let metadata_blake3 = *blake3::hash(metadata_bytes).as_bytes();
        let symtab_blake3 = *blake3::hash(symtab).as_bytes();
        let witness_blake3 = *blake3::hash(&[]).as_bytes();
        let msg = canonical_npkg_lms_signing_message(&NpkgLmsSigningInputs {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            exec_text_blake3,
            metadata_blake3,
            symtab_blake3,
            witness_blake3,
            is_fat_multi_isa: is_fat,
        });
        let sig_hex = signer.sign_hex(leaf_q, [0x42u8; 32], &msg);
        let env = UntrustedNpkgLmsEnvelope {
            schema: NPKG_LMS_ENVELOPE_SCHEMA.to_string(),
            signature_kind: sig_kind.to_string(),
            spec_id: encode_hex(&spec_id),
            contract_id: encode_hex(&contract_id),
            abi_id: encode_hex(&abi_id),
            artifact_blake3: encode_hex(&artifact_blake3),
            exec_text_blake3: encode_hex(&exec_text_blake3),
            metadata_blake3: encode_hex(&metadata_blake3),
            symtab_blake3: encode_hex(&symtab_blake3),
            witness_blake3: encode_hex(&witness_blake3),
            is_fat_multi_isa: is_fat,
            lms_pubkey_hex: signer.pubkey().to_hex(),
            lms_leaf_index_q: leaf_q,
            lms_signature_hex: sig_hex,
        };
        serde_json::to_vec(&env).expect("serialize lms envelope")
    }

    fn build_fat_test_container(
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        signer: Option<(&GenericLmsSigner, u32)>,
        extra_unverified_exec_byte: Option<u8>,
    ) -> (Vec<u8>, [u8; 32], [u8; 32], [u8; 32]) {
        let code_avx512: [u8; 6] = [0xb8, 0x10, 0x05, 0x00, 0x00, 0xc3];
        let mut code_avx2 = vec![0xb8, 0x02, 0x02, 0x00, 0x00, 0xc3];
        if let Some(bad) = extra_unverified_exec_byte {
            code_avx2.push(bad);
        }
        let code_base: [u8; 6] = [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
        let code_arm64: [u8; 8] = [0x80, 0x08, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6];
        let mut wasm_mod = Vec::from(WASM_BINARY_MAGIC);
        wasm_mod.extend_from_slice(&[0x00, 0x01, 0x00, 0x0b]);

        let elf_avx512 = build_minimal_elf(ELF_MACHINE_X86_64, &code_avx512);
        let elf_avx2 = build_minimal_elf(ELF_MACHINE_X86_64, &code_avx2);
        let elf_base = build_minimal_elf(ELF_MACHINE_X86_64, &code_base);
        let elf_arm64 = build_minimal_elf(ELF_MACHINE_AARCH64, &code_arm64);

        let slices_spec: [(IsaProfile, [u8; 32], &[u8], &[u8], u32, u32); 5] = [
            (
                IsaProfile::X86_64Avx512Vl,
                [0x11u8; 32],
                &elf_avx512,
                &code_avx512,
                6,
                32,
            ),
            (
                IsaProfile::X86_64Avx2,
                [0x22u8; 32],
                &elf_avx2,
                &code_avx2,
                6,
                48,
            ),
            (
                IsaProfile::X86_64Baseline,
                [0x33u8; 32],
                &elf_base,
                &code_base,
                6,
                64,
            ),
            (
                IsaProfile::Aarch64Neon,
                [0x44u8; 32],
                &elf_arm64,
                &code_arm64,
                8,
                32,
            ),
            (
                IsaProfile::Wasm32,
                [0x55u8; 32],
                &wasm_mod,
                &wasm_mod,
                u32::try_from(wasm_mod.len()).expect("wasm len"),
                0,
            ),
        ];

        let mut fat_exec = Vec::new();
        let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices_spec.len() * NFAT_SLICE_RECORD_SIZE;
        let mut fat_payload = vec![0u8; dir_end];
        fat_payload[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
        fat_payload[8..12].copy_from_slice(&(slices_spec.len() as u32).to_le_bytes());

        let mut symtab = Vec::new();
        let mut meta_slices = Vec::new();
        let mut flat_meta_syms = Vec::new();

        for (idx, (profile, abi_id, art, exec, sym_sz, stack)) in slices_spec.iter().enumerate() {
            let ex_off = align_up_test(fat_exec.len(), 4096);
            fat_exec.resize(ex_off, 0);
            fat_exec.extend_from_slice(exec);

            let pay_off = align_up_test(fat_payload.len(), 8);
            fat_payload.resize(pay_off, 0);
            fat_payload.extend_from_slice(art);

            let art_b3 = *blake3::hash(art).as_bytes();
            let ex_b3 = *blake3::hash(exec).as_bytes();
            let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
            fat_payload[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
            fat_payload[rec + 8..rec + 16].copy_from_slice(&(pay_off as u64).to_le_bytes());
            fat_payload[rec + 16..rec + 24].copy_from_slice(&(art.len() as u64).to_le_bytes());
            fat_payload[rec + 32..rec + 64].copy_from_slice(&art_b3);

            symtab.extend_from_slice(&encode_sym_entry(
                "noble_demo_tag",
                ex_off as u32,
                *sym_sz,
                *stack,
                profile.as_str(),
            ));
            let sym_json = serde_json::json!({
                "name": "noble_demo_tag",
                "exec_offset": ex_off as u32,
                "size_bytes": *sym_sz,
                "stack_bound_bytes": *stack,
                "isa_required": profile.as_str(),
            });
            flat_meta_syms.push(sym_json.clone());
            meta_slices.push(serde_json::json!({
                "isa_profile": profile.as_str(),
                "target_arch": profile.target_arch().as_str(),
                "spec_id": encode_hex(&spec_id),
                "contract_id": encode_hex(&contract_id),
                "abi_id": encode_hex(abi_id),
                "artifact_blake3": encode_hex(&art_b3),
                "exec_blake3": encode_hex(&ex_b3),
                "exec_offset": ex_off as u64,
                "size_bytes": exec.len() as u64,
                "payload_offset": pay_off as u64,
                "payload_size_bytes": art.len() as u64,
                "stack_bound_bytes": *stack,
                "verification_tier": if matches!(profile, IsaProfile::Wasm32) { "T2_PORTABLE_BYTECODE" } else { "T1_NATIVE_BYTES" },
                "symbols": [sym_json],
            }));
        }

        let meta_val = serde_json::json!({
            "schema": NPKG_FAT_METADATA_SCHEMA,
            "package_name": "fat_embed_test.npkg",
            "verification_tier": "T1_NATIVE_BYTES",
            "isa_required": "x86_64-avx512vl",
            "spec_id": encode_hex(&spec_id),
            "contract_id": encode_hex(&contract_id),
            "abi_id": encode_hex(&[0x11u8; 32]),
            "max_stack_bound_bytes": 64,
            "symbols": flat_meta_syms,
            "isa_slices": meta_slices,
        });
        let meta_bytes = serde_json::to_vec(&meta_val).expect("meta json");
        let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
        let approval_bytes = signer.map(|(kp, q)| {
            build_lms_approval_bytes(
                flags,
                spec_id,
                contract_id,
                [0x11u8; 32],
                &symtab,
                &meta_bytes,
                &fat_exec,
                &fat_payload,
                kp,
                q,
            )
        });
        let pkg = assemble_npkg(
            flags,
            spec_id,
            contract_id,
            [0x11u8; 32],
            &symtab,
            slices_spec.len() as u32,
            &meta_bytes,
            &fat_exec,
            &fat_payload,
            approval_bytes.as_deref(),
        );
        (
            pkg,
            *blake3::hash(&code_avx512).as_bytes(),
            *blake3::hash(&code_avx2[0..6]).as_bytes(),
            *blake3::hash(&code_base).as_bytes(),
        )
    }

    #[test]
    fn test_embed_v1_and_fat_npkg_keyless_lms_h5_h10_and_exploits() {
        let spec_id = [0xAAu8; 32];
        let contract_id = [0xBBu8; 32];
        let abi_id = [0xCCu8; 32];
        let code_v1: [u8; 8] = [0x48, 0x31, 0xc0, 0xc3, 0xCC, 0xCC, 0x90, 0x90]; // 4 B fn + 4 B align pad
        let fn_body_b3 = *blake3::hash(&code_v1[0..4]).as_bytes();
        let elf_v1 = build_minimal_elf(ELF_MACHINE_X86_64, &code_v1);
        let symtab_v1 = encode_sym_entry("noble_zero", 0, 4, 16, "x86_64+avx2");
        let meta_v1 = serde_json::to_vec(&serde_json::json!({
            "schema": "npkg-metadata/v1",
            "package_name": "v1_zero.npkg",
            "verification_tier": "T1_NATIVE_BYTES",
            "isa_required": "x86_64+avx2",
            "spec_id": encode_hex(&spec_id),
            "contract_id": encode_hex(&contract_id),
            "abi_id": encode_hex(&abi_id),
            "text_vaddr": 4096,
            "max_stack_bound_bytes": 16,
            "symbols": [{
                "name": "noble_zero",
                "exec_offset": 0,
                "size_bytes": 4,
                "stack_bound_bytes": 16,
                "isa_required": "x86_64+avx2"
            }]
        }))
        .expect("v1 meta");

        let signer_h5 = GenericLmsSigner::from_seed(
            LmsTreeHeight::H5,
            [0x12u8; 16],
            *blake3::hash(b"embed-npkg-h5-seed").as_bytes(),
        );
        let signer_h10 = GenericLmsSigner::from_seed(
            LmsTreeHeight::H10,
            [0x34u8; 16],
            *blake3::hash(b"embed-npkg-h10-seed").as_bytes(),
        );
        let attacker_h5 = GenericLmsSigner::from_seed(
            LmsTreeHeight::H5,
            [0x99u8; 16],
            *blake3::hash(b"attacker-h5-seed").as_bytes(),
        );

        let flags_v1 = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
        let approval_h5 = build_lms_approval_bytes(
            flags_v1,
            spec_id,
            contract_id,
            abi_id,
            &symtab_v1,
            &meta_v1,
            &code_v1,
            &elf_v1,
            &signer_h5,
            3,
        );
        let pkg_v1 = assemble_npkg(
            flags_v1,
            spec_id,
            contract_id,
            abi_id,
            &symtab_v1,
            1,
            &meta_v1,
            &code_v1,
            &elf_v1,
            Some(&approval_h5),
        );

        // 1. Positive single-ISA v1 package under KeylessPinnedSpec via the v2 manifest helper
        let pinned_manifest = serde_json::json!({
            "schema": NPKG_PINNED_SPEC_MANIFEST_SCHEMA,
            "symbols": {
                "noble_zero": {
                    "spec_id": encode_hex(&spec_id),
                    "artifact_blake3": encode_hex(&fn_body_b3),
                    "exec_offset": 0
                }
            }
        })
        .to_string();
        let keyless_policy = parse_pinned_spec_manifest_for_embed(&pinned_manifest, spec_id)
            .expect("parse manifest");
        let bound_v1_keyless =
            load_verified_npkg(&pkg_v1, &keyless_policy, HostIsaCaps::x86_64_avx2())
                .expect("v1 keyless load succeeds");
        assert!(!bound_v1_keyless.is_fat_multi_isa());
        assert_eq!(bound_v1_keyless.auth_mode(), "keyless_pinned_spec");
        assert_eq!(bound_v1_keyless.unverified_text_bytes(), 0);
        assert_eq!(
            bound_v1_keyless.selected_slice().isa_profile(),
            IsaProfile::X86_64Avx2
        );
        assert_eq!(
            bound_v1_keyless
                .lookup_symbol("noble_zero")
                .expect("sym")
                .text_blake3(),
            encode_hex(&fn_body_b3)
        );

        // 2. Positive v1 PinnedLmsPublicKey (H5)
        let bound_v1_lms = load_verified_npkg(
            &pkg_v1,
            &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h5.pubkey()),
            HostIsaCaps::x86_64_avx512vl(),
        )
        .expect("v1 LMS H5 load succeeds");
        assert_eq!(bound_v1_lms.auth_mode(), "pinned_lms_h5");
        assert_eq!(bound_v1_lms.lms_leaf_index_q(), Some(3));
        assert_eq!(
            bound_v1_lms.lms_authenticated_pubkey_hex(),
            Some(signer_h5.pubkey().to_hex().as_str())
        );

        // 3. Positive fat multi-ISA .npkg with SP 800-208 LMS H10 AND KeylessPinnedSpec!
        let (fat_h10, avx512_b3, avx2_b3, base_b3) =
            build_fat_test_container(spec_id, contract_id, Some((&signer_h10, 2)), None);
        let bound_fat_h10 = load_verified_npkg(
            &fat_h10,
            &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h10.pubkey()),
            HostIsaCaps::x86_64_avx512vl(),
        )
        .expect("fat multi-ISA LMS H10 load succeeds");
        assert!(bound_fat_h10.is_fat_multi_isa());
        assert_eq!(bound_fat_h10.auth_mode(), "pinned_lms_h10");
        assert_eq!(bound_fat_h10.lms_leaf_index_q(), Some(2));
        assert_eq!(bound_fat_h10.available_slices().len(), 5);
        assert_eq!(
            bound_fat_h10.selected_slice().isa_profile(),
            IsaProfile::X86_64Avx512Vl
        );
        assert_eq!(
            bound_fat_h10
                .select_host_slice(HostIsaCaps::x86_64_avx2())
                .expect("avx2")
                .isa_profile(),
            IsaProfile::X86_64Avx2
        );
        assert_eq!(
            bound_fat_h10
                .select_host_slice(HostIsaCaps::x86_64_baseline())
                .expect("baseline")
                .isa_profile(),
            IsaProfile::X86_64Baseline
        );
        assert_eq!(
            bound_fat_h10
                .select_host_slice(HostIsaCaps::aarch64_neon())
                .expect("neon")
                .isa_profile(),
            IsaProfile::Aarch64Neon
        );
        assert_eq!(
            bound_fat_h10
                .select_host_slice(HostIsaCaps::wasm32())
                .expect("wasm32")
                .isa_profile(),
            IsaProfile::Wasm32
        );

        // KeylessPinnedSpec on fat multi-ISA selects host-specific slice & pins its symbol bytes
        let mut syms_avx512 = BTreeMap::new();
        syms_avx512.insert(
            "noble_demo_tag".to_string(),
            PinnedSymbolCode {
                text_blake3: avx512_b3,
                exec_offset: 0,
            },
        );
        let bound_fat_keyless_512 = load_verified_npkg(
            &fat_h10,
            &EmbedAuthPolicy::KeylessPinnedSpec {
                expected_spec_id: spec_id,
                expected_symbols: syms_avx512,
            },
            HostIsaCaps::x86_64_avx512vl(),
        )
        .expect("fat keyless avx512 succeeds");
        assert_eq!(
            bound_fat_keyless_512.selected_slice().isa_profile(),
            IsaProfile::X86_64Avx512Vl
        );

        let mut syms_base = BTreeMap::new();
        // Pins are slice-relative: the baseline slice starts past the avx512/avx2 slices, yet its
        // symbol is pinned at offset 0, exactly as in a single-ISA baseline package.
        syms_base.insert(
            "noble_demo_tag".to_string(),
            PinnedSymbolCode {
                text_blake3: base_b3,
                exec_offset: 0,
            },
        );
        let bound_fat_keyless_base = load_verified_npkg(
            &fat_h10,
            &EmbedAuthPolicy::KeylessPinnedSpec {
                expected_spec_id: spec_id,
                expected_symbols: syms_base,
            },
            HostIsaCaps::x86_64_baseline(),
        )
        .expect("fat keyless baseline succeeds");
        assert_eq!(
            bound_fat_keyless_base.selected_slice().isa_profile(),
            IsaProfile::X86_64Baseline
        );
        let base_slice_start = bound_fat_keyless_base.selected_slice().exec_offset();
        assert!(
            base_slice_start > 0,
            "baseline slice must not start at exec_text offset 0"
        );
        assert_eq!(
            u64::from(
                bound_fat_keyless_base
                    .lookup_symbol("noble_demo_tag")
                    .expect("baseline symbol")
                    .exec_offset()
            ),
            base_slice_start
        );

        // === NEGATIVE EXPLOIT CONTROLS ===

        // N1. 1-bit .text tamper MUST fail closed
        let mut tampered_text = fat_h10.clone();
        let ex_off = read_u64_le(&fat_h10, 192).expect("off") as usize;
        tampered_text[ex_off] ^= 0x01;
        let err_tamper = load_verified_npkg(
            &tampered_text,
            &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h10.pubkey()),
            HostIsaCaps::x86_64_avx512vl(),
        )
        .expect_err("1-bit .text tamper must fail closed");
        assert_eq!(err_tamper.code, "E_EMBED_NPKG_SECTION_HASH_MISMATCH");

        // N2. Wrong pinned spec_id MUST fail closed
        let mut syms_avx2 = BTreeMap::new();
        syms_avx2.insert(
            "noble_demo_tag".to_string(),
            PinnedSymbolCode {
                text_blake3: avx2_b3,
                exec_offset: 0,
            },
        );
        let err_spec = load_verified_npkg(
            &fat_h10,
            &EmbedAuthPolicy::KeylessPinnedSpec {
                expected_spec_id: [0xFFu8; 32],
                expected_symbols: syms_avx2.clone(),
            },
            HostIsaCaps::x86_64_avx2(),
        )
        .expect_err("wrong pinned spec_id must fail closed");
        assert_eq!(err_spec.code, "E_EMBED_NPKG_SPEC_ID_MISMATCH");

        // N3. Wrong pinned symbol digest MUST fail closed
        let mut wrong_syms = BTreeMap::new();
        wrong_syms.insert(
            "noble_demo_tag".to_string(),
            PinnedSymbolCode {
                text_blake3: [0xEEu8; 32],
                exec_offset: 0,
            },
        );
        let err_sym_b3 = load_verified_npkg(
            &fat_h10,
            &EmbedAuthPolicy::KeylessPinnedSpec {
                expected_spec_id: spec_id,
                expected_symbols: wrong_syms,
            },
            HostIsaCaps::x86_64_avx2(),
        )
        .expect_err("wrong pinned symbol digest must fail closed");
        assert_eq!(err_sym_b3.code, "E_EMBED_NPKG_SYMBOL_DIGEST_MISMATCH");

        // N3b. Right bytes pinned at the absolute exec_text offset instead of the slice-relative
        // one MUST fail closed: pins name a place inside the slice, not inside the fat container.
        let mut absolute_syms = BTreeMap::new();
        absolute_syms.insert(
            "noble_demo_tag".to_string(),
            PinnedSymbolCode {
                text_blake3: base_b3,
                exec_offset: u32::try_from(base_slice_start).expect("slice start fits u32"),
            },
        );
        let err_sym_off = load_verified_npkg(
            &fat_h10,
            &EmbedAuthPolicy::KeylessPinnedSpec {
                expected_spec_id: spec_id,
                expected_symbols: absolute_syms,
            },
            HostIsaCaps::x86_64_baseline(),
        )
        .expect_err("absolute-offset pin must fail closed");
        assert_eq!(err_sym_off.code, "E_EMBED_NPKG_SYMBOL_OFFSET_MISMATCH");

        // N4. Wrong LMS pubkey MUST fail closed
        let err_pk = load_verified_npkg(
            &pkg_v1,
            &EmbedAuthPolicy::PinnedLmsPublicKey(attacker_h5.pubkey()),
            HostIsaCaps::x86_64_avx2(),
        )
        .expect_err("wrong LMS pubkey must fail closed");
        assert_eq!(err_pk.code, "E_EMBED_LMS_SIGNATURE_INVALID");

        // N5. Missing required host ISA MUST fail closed (v1 AVX2 on baseline host, and fat on aarch64_no_neon)
        let err_isa_v1 =
            load_verified_npkg(&pkg_v1, &keyless_policy, HostIsaCaps::x86_64_baseline())
                .expect_err("AVX2 v1 package on baseline host must fail closed");
        assert_eq!(err_isa_v1.code, "E_NPKG_NO_COMPATIBLE_ISA");

        let err_isa_fat = load_verified_npkg(
            &fat_h10,
            &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h10.pubkey()),
            HostIsaCaps::aarch64_no_neon(),
        )
        .expect_err("fat package on aarch64_no_neon must fail closed");
        assert_eq!(err_isa_fat.code, "E_NPKG_NO_COMPATIBLE_ISA");

        // N6. Duplicate JSON keys in metadata MUST fail closed (E_EMBED_DUPLICATE_JSON_KEY)
        let dup_meta_str = String::from_utf8(meta_v1.clone()).expect("utf8").replacen(
            "\"schema\":",
            "\"schema\":\"ignored\",\"schema\":",
            1,
        );
        let dup_pkg = assemble_npkg(
            flags_v1,
            spec_id,
            contract_id,
            abi_id,
            &symtab_v1,
            1,
            dup_meta_str.as_bytes(),
            &code_v1,
            &elf_v1,
            None,
        );
        let err_dup_meta =
            load_verified_npkg(&dup_pkg, &keyless_policy, HostIsaCaps::x86_64_avx2())
                .expect_err("duplicate JSON keys in metadata must fail closed");
        assert_eq!(err_dup_meta.code, "E_EMBED_DUPLICATE_JSON_KEY");

        // Duplicate JSON keys in pinned-spec-manifest MUST also fail closed
        let dup_pin = pinned_manifest.replacen("\"schema\":", "\"schema\":\"x\",\"schema\":", 1);
        let err_dup_pin = parse_pinned_spec_manifest_for_embed(&dup_pin, spec_id)
            .expect_err("duplicate JSON keys in pinned manifest must fail closed");
        assert_eq!(err_dup_pin.code, "E_EMBED_DUPLICATE_JSON_KEY");

        // N7. Forged symbol offset (non-zero offset leaving unverified prefix or disagreeing with metadata)
        let forged_symtab = encode_sym_entry("noble_zero", 2, 4, 16, "x86_64+avx2");
        let forged_pkg = assemble_npkg(
            flags_v1,
            spec_id,
            contract_id,
            abi_id,
            &forged_symtab,
            1,
            &meta_v1,
            &code_v1,
            &elf_v1,
            None,
        );
        let err_forged =
            load_verified_npkg(&forged_pkg, &keyless_policy, HostIsaCaps::x86_64_avx2())
                .expect_err("forged symbol offset must fail closed");
        assert_eq!(err_forged.code, "E_EMBED_NPKG_SYMBOL_FORGED");

        // N8. Extra unverified executable byte appended in fat slice (even if signed!) MUST fail closed
        let (fat_unverified_exec, _, _, _) =
            build_fat_test_container(spec_id, contract_id, Some((&signer_h10, 1)), Some(0xC3));
        let err_unv_exec = load_verified_npkg(
            &fat_unverified_exec,
            &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h10.pubkey()),
            HostIsaCaps::x86_64_avx512vl(),
        )
        .expect_err("unverified trailing executable byte in fat slice must fail closed");
        assert_eq!(err_unv_exec.code, "E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES");

        // N9. Classical Ed25519 signature_kind MUST be rejected fail-closed
        let mut bad_sig_env: serde_json::Value =
            serde_json::from_slice(&approval_h5).expect("parse env");
        bad_sig_env["signature_kind"] = serde_json::json!("ed25519");
        let bad_sig_pkg = assemble_npkg(
            flags_v1,
            spec_id,
            contract_id,
            abi_id,
            &symtab_v1,
            1,
            &meta_v1,
            &code_v1,
            &elf_v1,
            Some(&serde_json::to_vec(&bad_sig_env).expect("vec")),
        );
        let err_ed25519 = load_verified_npkg(
            &bad_sig_pkg,
            &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h5.pubkey()),
            HostIsaCaps::x86_64_avx2(),
        )
        .expect_err("classical ed25519 signature_kind must be rejected");
        assert_eq!(err_ed25519.code, "E_EMBED_LMS_INVALID_ENVELOPE");
    }
}
