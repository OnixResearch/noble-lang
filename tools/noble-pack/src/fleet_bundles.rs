#![forbid(unsafe_code)]
//! Canonical Fleet Security TCB `.npkg` v3 Bundle Catalog & Admission Policy
//! (`r[FLTTCB-WIRE-01]`, `r[FLTTCB-CRYPTO-01]`, `r[FLTTCB-GATE-01]`,
//! `r[FLTTCB-STORE-01]`, `r[FLTTCB-DECISION-01]`).
//!
//! Pure `#![no_std]` + `alloc` module with zero OS/network/compiler dependencies.
//! Enforces the production fleet admission contract over Verus-verified
//! `noble-pcc-core` primitives:
//! - Exclusive fat multi-arch (`x86_64` + `aarch64`) `.npkg` v3 (`NPKG\x03\x00\x00\x00`,
//!   `FLAG_FAT_MULTI_ISA`, 576 B header, `SPEC_VERIFIED` depth).
//! - Fail-closed rejection of unverified `.unpkg` (`UNPK\x01\x00\x00\x00`), legacy v1/v2
//!   unreplayed containers, single-ISA bundles, and `DEV_CI_LMS_PUBKEY_BLAKE3`.
//! - Verus-verified 1-to-1 `(isa_slice, exported_symbol) -> NLD1` proof-table bijection
//!   (`NPTB`) with non-empty valid `NLD1` wire envelopes and zero-gap checks.
//! - Deterministic 4-level BLAKE3 pins (`spec_id`, `contract_id`, `abi_id`, `impl_cert`).
//!
//! Note on trust boundaries: structural policy checks here are complementary to —
//! and NEVER a substitute for — unconditional `#![no_std]` `NoStdLeanKernel` CIC replay
//! against consumer-owned `expected_statements` before `mmap`/`mprotect(RX)`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use noble_pcc_core::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, read_u64_le, validate_isa_code_slice, TargetIsa,
    ELF_MAGIC,
};
use noble_pcc_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, parse_nld1_header_envelope,
    verify_nfat_slice_table_and_zero_gaps, NfatSliceEntry, MAX_NLD1_WIRE_BYTES, NFAT_HEADER_BYTES,
    NFAT_MAGIC, NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8, NLD1_HEADER_BYTES, NLD1_HEADER_PREFIX_BYTES,
};
use noble_pcc_core::npkg_header_core::{
    parse_npkg_v3_proof_table_header, validate_npkg_header_geometry,
    validate_npkg_v3_proof_bijection, validate_npkg_v3_proof_table_zero_gaps,
    validate_npkg_v3_section_layout, NpkgV3ProofEntryGeom, NPKG_FLAG_HAS_PROOF_TABLE,
    NPKG_MAGIC_V3, NPKG_MAX_V3_PROOF_ENTRIES, NPKG_PROOF_ENTRY_BYTES,
    NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_V3_DEPTH_SPEC_VERIFIED, NPKG_V3_HEADER_SIZE,
    NPKG_VERSION_V3,
};
use noble_verify_core::npkg_v3_core::NpkgV3CodeBound;
use serde::{Deserialize, Serialize};

use crate::format::{
    hex_encode, FLAG_ELF_DYN, FLAG_ELF_EXEC, FLAG_FAT_MULTI_ISA, FLAG_HAS_APPROVAL,
    FLAG_HAS_EXEC_TEXT, FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC,
    NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX, NPKG_VERSION,
};
use crate::isa::{IsaProfile, TargetArch};
use crate::unpkg::{is_unpkg_magic, E_UNPKG_NOT_NPKG};
use crate::v3::{
    PackV3Error, E_NPKG_V3_INVALID, E_NPKG_V3_MISSING_EMBEDDED_NLD1,
    NPKG_V3_EXT_HEADER_DIGEST_DOMAIN,
};

const NPKG_MAGIC_V2: [u8; 8] = *b"NPKG\x02\x00\x00\x00";
const NPKG_VERSION_V2: u32 = 2;

/// Canonical dual-architecture requirement for every Fleet Security TCB `.npkg` v3 bundle.
pub const FLEET_REQUIRED_ISAS: [TargetArch; 2] = [TargetArch::X86_64, TargetArch::Aarch64];

/// Exact BLAKE3-256 of the deterministic CI dev `LMS_SHAKE_M32_H5` 56-byte public key.
/// Rejected fail-closed by [`validate_fleet_bundle_admission`] (`E_FLEET_DEV_KEY_FORBIDDEN`).
pub const DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    0x68, 0xb0, 0x37, 0xbd, 0x70, 0xad, 0xb2, 0xf7, 0x5b, 0x65, 0x67, 0x68, 0x00, 0xf5, 0xb6, 0xb3,
    0x62, 0x38, 0x52, 0xfc, 0x83, 0x98, 0x41, 0x52, 0x76, 0x36, 0x8c, 0xce, 0x70, 0xf5, 0x4a, 0xd8,
];

pub const FLEET_SPEC_ID_DOMAIN: &str = "noble-fleet-tcb-spec-id/v1";
pub const FLEET_CONTRACT_ID_DOMAIN: &str = "noble-fleet-tcb-contract-id/v1";
pub const FLEET_ABI_ID_DOMAIN: &str = "noble-fleet-tcb-abi-id/v1";
pub const FLEET_IMPL_CERT_DOMAIN: &str = "noble-fleet-tcb-impl-cert/v1";
pub const FLEET_SYMBOL_SPEC_DOMAIN: &str = "noble-fleet-tcb-symbol-spec/v1";

pub const E_FLEET_UNPKG_REJECTED: &str = E_UNPKG_NOT_NPKG;
pub const E_FLEET_LEGACY_VERSION_REJECTED: &str = "E_NPKG_LEGACY_UNREPLAYED_RETIRED";
pub const E_FLEET_DEV_KEY_FORBIDDEN: &str = "E_FLEET_DEV_KEY_FORBIDDEN";
pub const E_FLEET_LMS_PUBKEY_REQUIRED: &str = "E_FLEET_LMS_PUBKEY_REQUIRED";
pub const E_FLEET_INVALID_LMS_PUBKEY: &str = "E_FLEET_INVALID_LMS_PUBKEY";
pub const E_FLEET_UNKNOWN_FLAGS: &str = "E_FLEET_UNKNOWN_FLAGS";
pub const E_FLEET_NOT_FAT_MULTI_ISA: &str = "E_FLEET_NOT_FAT_MULTI_ISA";
pub const E_FLEET_MISSING_REQUIRED_ISA: &str = "E_FLEET_MISSING_REQUIRED_ISA";
pub const E_FLEET_MISSING_EMBEDDED_NLD1: &str = E_NPKG_V3_MISSING_EMBEDDED_NLD1;
pub const E_FLEET_PROOF_TAMPERED: &str = "E_NPKG_V3_PROOF_TAMPERED";
pub const E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN: &str = "E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN";
pub const E_FLEET_INVALID_CONTAINER: &str = E_NPKG_V3_INVALID;
pub const E_FLEET_SYMBOL_COVERAGE_INCOMPLETE: &str = "E_FLEET_SYMBOL_COVERAGE_INCOMPLETE";

/// Exact bitmask of valid `.npkg` v3 header flags bits; any bit outside this mask fails closed
/// with [`E_FLEET_UNKNOWN_FLAGS`].
pub const KNOWN_V3_FLAGS_MASK: u32 = FLAG_HAS_EXEC_TEXT
    | FLAG_HAS_WITNESS
    | FLAG_HAS_APPROVAL
    | FLAG_ELF_EXEC
    | FLAG_ELF_DYN
    | FLAG_FAT_MULTI_ISA
    | NPKG_FLAG_HAS_PROOF_TABLE;

/// Honest verification provenance tier of one `(ISA, symbol)` slice of a Fleet kernel.
///
/// Prevents proof-theater conflation between machine-code-bound Lean proofs, unlinked
/// hand-written Lean models, and unproved/resource-skipped prototypes. A package earns
/// `MachineByteCodeBound` for a slice only through [`derive_provenance_tier`] (audit F6).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ProofProvenanceTier {
    /// Exact loader-view machine code bytes are formally proved in Lean to refine the spec.
    MachineByteCodeBound,
    /// Hand-written Lean 4.35 model proof exists and replays as real `NLD1`, but is NOT
    /// formally linked in Lean to `.nssa` or machine bytes (differential-test evidence only).
    ModelOnlyUnlinked,
    /// No functional Lean proof exists (unproved prototype, resource-skipped, or rejected).
    Unproved,
}

/// Closed tier classification for Fleet Security TCB bundles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FleetBundleTier {
    /// Existing pure-`.nssa` kernels under `kernels/{crypto,gatekeeper,os}/`.
    Tier1ExistingKernels,
    /// Lowered `#![no_std]` fleet decision & Lean 4.35 Anti-Lockout kernels under `kernels/fleet/`.
    Tier2LoweredDecisionKernels,
}

/// Closed identifier for the four orthogonal Fleet Security TCB `.npkg` v3 bundles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FleetBundleId {
    /// Bundle 1 (`fleet-crypto-tcb.npkg` v3): PQ & constant-time crypto primitives.
    CryptoPqcTcb,
    /// Bundle 2 (`fleet-gatekeeper-compositor-tcb.npkg` v3): Agent/MCP egress & compositor auth.
    GatekeeperCompositorTcb,
    /// Bundle 3 (`fleet-storage-sqlite-tcb.npkg` v3 — legacy wire name): storage/CAFS prototype
    /// kernels (`os_bao_stream`, `os_merkle_cafs`, `os_blake3_auth`).
    /// EXPLICIT NON-CLAIM: Contains ZERO SQLite kernels, `os_bao_stream` is a prototype (NOT
    /// cryptographic Bao), `os_blake3_auth` is an ARX MAC prototype (NOT standard BLAKE3), and
    /// all 3 kernels are currently [`ProofProvenanceTier::Unproved`].
    StorageCafsTcb,
    /// Bundle 4 (`fleet-decision-antilockout-tcb.npkg` v3): Fleet policy & Anti-Lockout kernels.
    DecisionAntiLockoutTcb,
}

impl FleetBundleId {
    pub const ALL: [Self; 4] = [
        Self::CryptoPqcTcb,
        Self::GatekeeperCompositorTcb,
        Self::StorageCafsTcb,
        Self::DecisionAntiLockoutTcb,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CryptoPqcTcb => "fleet-crypto-tcb",
            Self::GatekeeperCompositorTcb => "fleet-gatekeeper-compositor-tcb",
            Self::StorageCafsTcb => "fleet-storage-sqlite-tcb",
            Self::DecisionAntiLockoutTcb => "fleet-decision-antilockout-tcb",
        }
    }

    pub const fn filename(self) -> &'static str {
        match self {
            Self::CryptoPqcTcb => "fleet-crypto-tcb.npkg",
            Self::GatekeeperCompositorTcb => "fleet-gatekeeper-compositor-tcb.npkg",
            Self::StorageCafsTcb => "fleet-storage-sqlite-tcb.npkg",
            Self::DecisionAntiLockoutTcb => "fleet-decision-antilockout-tcb.npkg",
        }
    }

    pub const fn rule_id(self) -> &'static str {
        match self {
            Self::CryptoPqcTcb => "FLTTCB-CRYPTO-01",
            Self::GatekeeperCompositorTcb => "FLTTCB-GATE-01",
            Self::StorageCafsTcb => "FLTTCB-STORE-01",
            Self::DecisionAntiLockoutTcb => "FLTTCB-DECISION-01",
        }
    }

    pub const fn tier(self) -> FleetBundleTier {
        match self {
            Self::CryptoPqcTcb | Self::GatekeeperCompositorTcb | Self::StorageCafsTcb => {
                FleetBundleTier::Tier1ExistingKernels
            }
            Self::DecisionAntiLockoutTcb => FleetBundleTier::Tier2LoweredDecisionKernels,
        }
    }

    pub const fn consumer_repos(self) -> &'static [&'static str] {
        match self {
            Self::CryptoPqcTcb => &["brittonr/aspen", "OnixResearch/mantle"],
            Self::GatekeeperCompositorTcb => &["brittonr/tile", "OnixResearch/noble-lang"],
            Self::StorageCafsTcb => &[
                "OnixResearch/mantle",
                "OnixResearch/onix-mesh",
                "brittonr/tile",
            ],
            Self::DecisionAntiLockoutTcb => &[
                "OnixResearch/onix-core",
                "brittonr/aspen",
                "OnixResearch/mantle",
                "OnixResearch/onix-mesh",
                "OnixResearch/kiln",
            ],
        }
    }
}

impl fmt::Display for FleetBundleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Canonical specification for one kernel belonging to a Fleet Security TCB `.npkg` v3 bundle.
///
/// Provenance is per `(ISA, symbol)` (audit F6). `byte_proof_isas` lists the ISAs for which this
/// repository holds a Lean proof about the kernel's exact machine bytes, and `unbound_tier` is
/// what holds for any slice those proofs are not bound to. Neither field certifies a package:
/// [`derive_provenance_tier`] reports `MachineByteCodeBound` only from a code-bound replay.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FleetKernelSpec {
    pub symbol: &'static str,
    pub nssa_rel_path: &'static str,
    pub bundle: FleetBundleId,
    pub required_isas: [TargetArch; 2],
    pub consumer_repos: &'static [&'static str],
    pub byte_proof_isas: &'static [TargetArch],
    pub unbound_tier: ProofProvenanceTier,
}

/// Machine-byte proof coverage per ISA (audit F6 — add an ISA only together with a triple-kernel
/// verified Lean 4.35 proof over that ISA's exact emitted machine bytes):
/// - `X86_64_BYTE_PROOF`: x86-64 machine-byte proof only.
/// - `DUAL_ISA_BYTE_PROOF`: x86-64 proof plus AArch64 proof in
///   `verification/gpu-lower/proofs/NobleAarch64FleetByteProof.lean`.
/// - `AARCH64_BYTE_PROOF`: AArch64 machine-byte proof in
///   `verification/gpu-lower/proofs/NobleAarch64FleetByteProof.lean`.
const X86_64_BYTE_PROOF: &[TargetArch] = &[TargetArch::X86_64];
const DUAL_ISA_BYTE_PROOF: &[TargetArch] = &[TargetArch::X86_64, TargetArch::Aarch64];
const AARCH64_BYTE_PROOF: &[TargetArch] = &[TargetArch::Aarch64];
const NO_BYTE_PROOF: &[TargetArch] = &[];

impl FleetKernelSpec {
    /// The strongest tier this repository's proofs can support for `arch`: a ceiling, not a
    /// certification. `MachineByteCodeBound` only for ISAs in `byte_proof_isas`.
    pub fn catalog_tier_ceiling(&self, arch: TargetArch) -> ProofProvenanceTier {
        if self.byte_proof_isas.contains(&arch) {
            ProofProvenanceTier::MachineByteCodeBound
        } else {
            self.unbound_tier
        }
    }

    /// Deterministic Lean theorem target root name (`< 64` ASCII bytes for `NPTB` wire header).
    pub fn lean_target_root(&self, isa: IsaProfile) -> String {
        let isa_tag = match isa.target_arch() {
            TargetArch::X86_64 => "x64",
            TargetArch::Aarch64 => "a64",
            TargetArch::Riscv64 => "rv64",
            TargetArch::Wasm32 => "w32",
        };
        format!("FleetTcb.{isa_tag}.{}", self.symbol)
    }

    /// Deterministic per-symbol `spec_id` bound to bundle ID, symbol, relative `.nssa` path,
    /// and canonical `.nssa` source bytes.
    pub fn compute_symbol_spec_id(&self, nssa_source: &[u8]) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(FLEET_SYMBOL_SPEC_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(self.bundle.as_str().as_bytes());
        h.update(&[0u8]);
        h.update(self.symbol.as_bytes());
        h.update(&[0u8]);
        h.update(self.nssa_rel_path.as_bytes());
        h.update(&[0u8]);
        h.update(nssa_source);
        *h.finalize().as_bytes()
    }
}

const CRYPTO_CONSUMERS: &[&str] = &["brittonr/aspen", "OnixResearch/mantle"];
const GATEKEEPER_CONSUMERS: &[&str] = &["brittonr/tile", "OnixResearch/noble-lang"];
const STORAGE_CONSUMERS: &[&str] = &[
    "OnixResearch/mantle",
    "OnixResearch/onix-mesh",
    "brittonr/tile",
];
const DECISION_CONSUMERS: &[&str] = &[
    "OnixResearch/onix-core",
    "brittonr/aspen",
    "OnixResearch/mantle",
    "OnixResearch/onix-mesh",
    "OnixResearch/kiln",
];

/// Canonical Fleet Security TCB kernel catalog covering all Tier 1 existing kernels
/// (`kernels/crypto/*`, `kernels/gatekeeper/*`, and the 5 `kernels/os/` TCB kernels)
/// plus all 5 Tier 2 fleet anti-lockout & promotion-gate decision kernels (`kernels/fleet/*`).
pub const FLEET_TCB_KERNELS: &[FleetKernelSpec] = &[
    // --- Bundle 1: CryptoPqcTcb (`r[FLTTCB-CRYPTO-01]`) ---
    FleetKernelSpec {
        symbol: "ml_dsa87_verify_gate_exec",
        nssa_rel_path: "kernels/crypto/ml_dsa87_verify_gate.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "mlkem1024_ct_select_exec",
        nssa_rel_path: "kernels/crypto/mlkem1024_ct_select.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: DUAL_ISA_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "mlkem1024_ntt_fast_exec",
        nssa_rel_path: "kernels/crypto/mlkem1024_ntt_fast.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "lms_verify_exec",
        nssa_rel_path: "kernels/crypto/lms_verify.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        // Resource-skipped in verification/pcc-route-coverage.json; no real byte proof yet.
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "lms_ct_root_eq_exec",
        nssa_rel_path: "kernels/crypto/lms_ct_root_eq.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: DUAL_ISA_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "rfc8439_aead_exec",
        nssa_rel_path: "kernels/crypto/chacha20_poly1305_aead.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        // Rejected in verification/pcc-route-coverage.json; Lean proofs cover a separate linked
        // image (`univAeadLinkedImage`), not the loader-view bytes of `chacha20_poly1305_aead.nssa`.
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "rfc8439_ct_verify_exec",
        nssa_rel_path: "kernels/crypto/rfc8439_ct_verify.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: DUAL_ISA_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "blake3_streaming_tree_exec",
        nssa_rel_path: "kernels/crypto/blake3_streaming_tree.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        // Rejected in verification/pcc-route-coverage.json; model-level proof only, not byte-bound.
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "noble_blake3_compress",
        nssa_rel_path: "kernels/crypto/blake3_compress.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "rfc8439_chacha20_exec",
        nssa_rel_path: "kernels/crypto/chacha20_block.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "rfc8439_poly1305_exec",
        nssa_rel_path: "kernels/crypto/poly1305_mac.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "keccak_f1600_exec",
        nssa_rel_path: "kernels/crypto/keccak_f1600.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        // Resource-skipped in verification/pcc-route-coverage.json; no real byte proof yet.
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "noble_adler32",
        nssa_rel_path: "kernels/crypto/adler32_swar.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        // Unproved non-cryptographic checksum kernel.
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "ml_dsa87_ntt_exec",
        nssa_rel_path: "kernels/crypto/ml_dsa87_ntt.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "ml_dsa87_ntt_fast_exec",
        nssa_rel_path: "kernels/crypto/ml_dsa87_ntt_fast.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "ml_dsa87_poly_exec",
        nssa_rel_path: "kernels/crypto/ml_dsa87_poly.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "mldsa87_acvp_codec_exec",
        nssa_rel_path: "kernels/crypto/mldsa87_acvp_codec.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        // Rejected in verification/pcc-route-coverage.json; `NobleFipsAcvpCodecSem.lean` is model-only.
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "mlkem1024_ntt_exec",
        nssa_rel_path: "kernels/crypto/mlkem1024_ntt.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "mlkem1024_poly_exec",
        nssa_rel_path: "kernels/crypto/mlkem1024_poly.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        byte_proof_isas: X86_64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "mlkem1024_acvp_codec_exec",
        nssa_rel_path: "kernels/crypto/mlkem1024_acvp_codec.nssa",
        bundle: FleetBundleId::CryptoPqcTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: CRYPTO_CONSUMERS,
        // Rejected in verification/pcc-route-coverage.json; `NobleFipsAcvpCodecSem.lean` is model-only.
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    // --- Bundle 2: GatekeeperCompositorTcb (`r[FLTTCB-GATE-01]`) ---
    FleetKernelSpec {
        symbol: "agent_eval_admit",
        nssa_rel_path: "kernels/gatekeeper/agent_eval_admit.nssa",
        bundle: FleetBundleId::GatekeeperCompositorTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: GATEKEEPER_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "mcp_egress_filter",
        nssa_rel_path: "kernels/gatekeeper/mcp_egress_filter.nssa",
        bundle: FleetBundleId::GatekeeperCompositorTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: GATEKEEPER_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "mcp_json_egress_gatekeeper",
        nssa_rel_path: "kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa",
        bundle: FleetBundleId::GatekeeperCompositorTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: GATEKEEPER_CONSUMERS,
        // Resource-skipped in verification/pcc-route-coverage.json; no real byte proof yet.
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "os_gpu_compositor_auth_exec",
        nssa_rel_path: "kernels/os/os_gpu_compositor_auth.nssa",
        bundle: FleetBundleId::GatekeeperCompositorTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: GATEKEEPER_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "os_cap_arena_exec",
        nssa_rel_path: "kernels/os/os_cap_arena.nssa",
        bundle: FleetBundleId::GatekeeperCompositorTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: GATEKEEPER_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    // --- Bundle 3: StorageCafsTcb (`r[FLTTCB-STORE-01]`) ---
    // Note: Contains NO SQLite kernel; `os_bao_stream` is a prototype (NOT cryptographic Bao);
    // `os_blake3_auth` is an ARX MAC prototype (NOT standard BLAKE3). All 3 are Unproved.
    FleetKernelSpec {
        symbol: "os_bao_stream_exec",
        nssa_rel_path: "kernels/os/os_bao_stream.nssa",
        bundle: FleetBundleId::StorageCafsTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: STORAGE_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "os_merkle_cafs_exec",
        nssa_rel_path: "kernels/os/os_merkle_cafs.nssa",
        bundle: FleetBundleId::StorageCafsTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: STORAGE_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    FleetKernelSpec {
        symbol: "os_blake3_auth_exec",
        nssa_rel_path: "kernels/os/os_blake3_auth.nssa",
        bundle: FleetBundleId::StorageCafsTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: STORAGE_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::Unproved,
    },
    // --- Bundle 4: DecisionAntiLockoutTcb (`r[FLTTCB-DECISION-01]`) ---
    // Hand-written Lean 4.35 models (replayed via real `NLD1`), NOT machine-byte-linked in Lean.
    FleetKernelSpec {
        symbol: "onixos_rescue_guard",
        nssa_rel_path: "kernels/fleet/onixos_rescue_guard.nssa",
        bundle: FleetBundleId::DecisionAntiLockoutTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: DECISION_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "aspen_quorum_auth",
        nssa_rel_path: "kernels/fleet/aspen_quorum_auth.nssa",
        bundle: FleetBundleId::DecisionAntiLockoutTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: DECISION_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "mantle_seal_verify",
        nssa_rel_path: "kernels/fleet/mantle_seal_verify.nssa",
        bundle: FleetBundleId::DecisionAntiLockoutTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: DECISION_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "onix_mesh_drop_transition",
        nssa_rel_path: "kernels/fleet/onix_mesh_drop_fsm.nssa",
        bundle: FleetBundleId::DecisionAntiLockoutTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: DECISION_CONSUMERS,
        byte_proof_isas: NO_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
    FleetKernelSpec {
        symbol: "rising_tide_promotion_gate",
        nssa_rel_path: "kernels/fleet/rising_tide_promotion_gate.nssa",
        bundle: FleetBundleId::DecisionAntiLockoutTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: DECISION_CONSUMERS,
        byte_proof_isas: AARCH64_BYTE_PROOF,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    },
];

/// Returns all canonical [`FleetKernelSpec`] entries assigned to `bundle`.
pub fn fleet_kernels_for_bundle(bundle: FleetBundleId) -> Vec<&'static FleetKernelSpec> {
    FLEET_TCB_KERNELS
        .iter()
        .filter(|k| k.bundle == bundle)
        .collect()
}

/// Looks up a canonical kernel spec by exported symbol name.
pub fn find_fleet_kernel_by_symbol(symbol: &str) -> Option<&'static FleetKernelSpec> {
    FLEET_TCB_KERNELS.iter().find(|k| k.symbol == symbol)
}

/// Looks up a canonical kernel spec by repository-relative `.nssa` path.
pub fn find_fleet_kernel_by_path(nssa_rel_path: &str) -> Option<&'static FleetKernelSpec> {
    FLEET_TCB_KERNELS
        .iter()
        .find(|k| k.nssa_rel_path == nssa_rel_path)
}

/// Deterministic 4-level BLAKE3 identity pin schema (`r[FLTTCB-WIRE-01]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct FleetFourLevelPins {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub impl_cert: [u8; 32],
}

impl FleetFourLevelPins {
    pub fn spec_id_hex(&self) -> String {
        hex_encode(&self.spec_id)
    }

    pub fn contract_id_hex(&self) -> String {
        hex_encode(&self.contract_id)
    }

    pub fn abi_id_hex(&self) -> String {
        hex_encode(&self.abi_id)
    }

    pub fn impl_cert_hex(&self) -> String {
        hex_encode(&self.impl_cert)
    }
}

/// Computes deterministic bundle-level `spec_id` from `(bundle, sorted (symbol, spec_id))`.
pub fn compute_fleet_bundle_spec_id(
    bundle: FleetBundleId,
    symbol_spec_ids: &[(&str, [u8; 32])],
) -> [u8; 32] {
    let mut ordered: Vec<(&str, [u8; 32])> = symbol_spec_ids.to_vec();
    ordered.sort_by_key(|(sym, _)| *sym);
    let mut h = blake3::Hasher::new();
    h.update(FLEET_SPEC_ID_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(bundle.as_str().as_bytes());
    h.update(&[0u8]);
    for (sym, sid) in ordered {
        h.update(sym.as_bytes());
        h.update(&[0u8]);
        h.update(&sid);
    }
    *h.finalize().as_bytes()
}

/// Computes deterministic bundle-level `contract_id` bound to bundle ID, rule ID, and consumer set.
pub fn compute_fleet_bundle_contract_id(bundle: FleetBundleId) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(FLEET_CONTRACT_ID_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(bundle.as_str().as_bytes());
    h.update(&[0u8]);
    h.update(bundle.rule_id().as_bytes());
    h.update(&[0u8]);
    for repo in bundle.consumer_repos() {
        h.update(repo.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

/// Computes deterministic bundle-level `abi_id` bound to the canonical fat `x86_64`+`aarch64`
/// calling convention(s) of `bundle`.
///
/// - Tier-1 bundles (`CryptoPqcTcb`, `GatekeeperCompositorTcb`, `StorageCafsTcb`) exclusively
///   export the 4-argument StoreWorld ABI `(buf.u8, buf.u8, i64, i64) -> i64`.
/// - `DecisionAntiLockoutTcb` binds the 4-argument StoreWorld ABI
///   (`onixos_rescue_guard`, `aspen_quorum_auth`, `mantle_seal_verify`), the 2-argument
///   scalar ABI `(i64, i64) -> i64` (`onix_mesh_drop_transition`), and the 6-argument
///   scalar ABI `(u64, u64, u64, u64, u64, u64) -> i64` (`rising_tide_promotion_gate`).
pub fn compute_fleet_bundle_abi_id(bundle: FleetBundleId) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(FLEET_ABI_ID_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(bundle.as_str().as_bytes());
    h.update(&[0u8]);
    match bundle {
        FleetBundleId::CryptoPqcTcb
        | FleetBundleId::GatekeeperCompositorTcb
        | FleetBundleId::StorageCafsTcb => {
            h.update(b"store_world_4arg_buf_buf_i64_i64_to_i64");
            h.update(&[0u8]);
        }
        FleetBundleId::DecisionAntiLockoutTcb => {
            h.update(b"store_world_4arg_buf_buf_i64_i64_to_i64:");
            h.update(b"onixos_rescue_guard,aspen_quorum_auth,mantle_seal_verify");
            h.update(&[0u8]);
            h.update(b"scalar_2arg_i64_i64_to_i64:");
            h.update(b"onix_mesh_drop_transition");
            h.update(&[0u8]);
            h.update(b"scalar_6arg_u64x6_to_i64:");
            h.update(b"rising_tide_promotion_gate");
            h.update(&[0u8]);
        }
    }
    for arch in FLEET_REQUIRED_ISAS {
        h.update(arch.as_str().as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

/// Computes deterministic 4th-level `impl_cert` binding container identity and proof-table roots.
pub fn compute_fleet_impl_cert(
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    exec_text_blake3: &[u8; 32],
    proof_table_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(FLEET_IMPL_CERT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(spec_id);
    h.update(contract_id);
    h.update(abi_id);
    h.update(artifact_blake3);
    h.update(exec_text_blake3);
    h.update(proof_table_blake3);
    *h.finalize().as_bytes()
}

/// Constant-time 32-byte digest comparison.
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for (x, y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

/// Returns `true` iff `pubkey_bytes` (56-byte LMS public key or 60-byte HSS root public key)
/// is all-zero (or an HSS root whose 56-byte top LMS public key is all-zero).
pub fn is_all_zero_lms_pubkey(pubkey_bytes: &[u8]) -> bool {
    match pubkey_bytes.len() {
        56 => pubkey_bytes.iter().all(|&b| b == 0),
        60 => pubkey_bytes.iter().all(|&b| b == 0) || pubkey_bytes[4..60].iter().all(|&b| b == 0),
        _ => false,
    }
}

/// Returns `true` iff `pubkey_bytes` (56-byte LMS public key or 60-byte HSS root public key)
/// matches [`DEV_CI_LMS_PUBKEY_BLAKE3`] in constant time.
pub fn is_dev_ci_lms_pubkey(pubkey_bytes: &[u8]) -> bool {
    let top_pk = match pubkey_bytes.len() {
        56 => pubkey_bytes,
        60 => &pubkey_bytes[4..60],
        _ => return false,
    };
    let digest = *blake3::hash(top_pk).as_bytes();
    ct_eq_32(&digest, &DEV_CI_LMS_PUBKEY_BLAKE3)
}

/// Builds a Verus-verified `NFAT\x01\x00\x00\x00` multi-ISA payload directory for fat `.npkg` v3.
///
/// Validates all slice alignments, ordering, unique ISA wire IDs, and zero-padding gaps via
/// `noble_pcc_core::nld1_nfat_core` before returning.
pub fn build_fat_nfat_payload(slices: &[(IsaProfile, &[u8])]) -> Result<Vec<u8>, PackV3Error> {
    if slices.is_empty() {
        return Err(PackV3Error::new(
            E_NPKG_V3_INVALID,
            "NFAT payload requires at least one ISA slice",
        ));
    }
    let slice_count = u32::try_from(slices.len())
        .map_err(|_| PackV3Error::new(E_NPKG_V3_INVALID, "NFAT slice count exceeds u32"))?;
    let dir_end = NFAT_HEADER_BYTES
        .checked_add(slices.len().saturating_mul(NFAT_RECORD_BYTES))
        .ok_or_else(|| PackV3Error::new(E_NPKG_V3_INVALID, "NFAT directory size overflow"))?;

    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_MAGIC);
    out[8..12].copy_from_slice(&slice_count.to_le_bytes());

    let mut seen_isa = BTreeSet::new();
    let mut entries = Vec::with_capacity(slices.len());
    for (idx, &(isa, blob)) in slices.iter().enumerate() {
        if blob.is_empty() {
            return Err(PackV3Error::new(
                E_NPKG_V3_INVALID,
                format!("NFAT slice `{}` is empty", isa.as_str()),
            ));
        }
        if !seen_isa.insert(isa.wire_id()) {
            return Err(PackV3Error::new(
                E_NPKG_V3_INVALID,
                format!("duplicate NFAT ISA slice `{}`", isa.as_str()),
            ));
        }
        let align = NFAT_SLICE_ALIGN_8 as usize;
        let rem = out.len() % align;
        if rem != 0 {
            out.resize(out.len().saturating_add(align - rem), 0);
        }
        let off = out.len() as u64;
        let len = blob.len() as u64;
        let digest = *blake3::hash(blob).as_bytes();
        out.extend_from_slice(blob);

        let rec_off = NFAT_HEADER_BYTES.saturating_add(idx.saturating_mul(NFAT_RECORD_BYTES));
        out[rec_off..rec_off + 4].copy_from_slice(&isa.wire_id().to_le_bytes());
        out[rec_off + 8..rec_off + 16].copy_from_slice(&off.to_le_bytes());
        out[rec_off + 16..rec_off + 24].copy_from_slice(&len.to_le_bytes());
        out[rec_off + 32..rec_off + 64].copy_from_slice(&digest);
        entries.push(NfatSliceEntry {
            isa_wire_id: isa.wire_id(),
            offset: off,
            len,
        });
    }

    let hdr = parse_nfat_header(&out)
        .map_err(|e| PackV3Error::new(E_NPKG_V3_INVALID, format!("verus nfat header: {e:?}")))?;
    verify_nfat_slice_table_and_zero_gaps(
        &out,
        hdr.dir_end,
        &entries,
        NFAT_SLICE_ALIGN_8,
        out.len() as u64,
    )
    .map_err(|e| PackV3Error::new(E_NPKG_V3_INVALID, format!("verus nfat table: {e:?}")))?;
    Ok(out)
}

/// Closed classification for Fleet Security TCB admission policy rejections.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FleetAdmissionErrorKind {
    UnpkgRejected,
    LegacyVersionRejected,
    DevKeyForbidden,
    LmsPubkeyRequired,
    InvalidLmsPubkey,
    UnknownFlags,
    NotFatMultiIsa,
    MissingRequiredIsa,
    MissingEmbeddedNld1,
    ProofTampered,
    TautologyProofForbidden,
    InvalidContainer,
    SymbolCoverageIncomplete,
}

impl FleetAdmissionErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::UnpkgRejected => E_FLEET_UNPKG_REJECTED,
            Self::LegacyVersionRejected => E_FLEET_LEGACY_VERSION_REJECTED,
            Self::DevKeyForbidden => E_FLEET_DEV_KEY_FORBIDDEN,
            Self::LmsPubkeyRequired => E_FLEET_LMS_PUBKEY_REQUIRED,
            Self::InvalidLmsPubkey => E_FLEET_INVALID_LMS_PUBKEY,
            Self::UnknownFlags => E_FLEET_UNKNOWN_FLAGS,
            Self::NotFatMultiIsa => E_FLEET_NOT_FAT_MULTI_ISA,
            Self::MissingRequiredIsa => E_FLEET_MISSING_REQUIRED_ISA,
            Self::MissingEmbeddedNld1 => E_FLEET_MISSING_EMBEDDED_NLD1,
            Self::ProofTampered => E_FLEET_PROOF_TAMPERED,
            Self::TautologyProofForbidden => E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN,
            Self::InvalidContainer => E_FLEET_INVALID_CONTAINER,
            Self::SymbolCoverageIncomplete => E_FLEET_SYMBOL_COVERAGE_INCOMPLETE,
        }
    }
}

/// Fail-closed error returned by [`validate_fleet_bundle_admission`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetAdmissionError {
    pub kind: FleetAdmissionErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl FleetAdmissionError {
    pub fn new(kind: FleetAdmissionErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for FleetAdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for FleetAdmissionError {}

/// Pure admission policy for verifying Fleet Security TCB `.npkg` v3 bundles (`r[FLTTCB-WIRE-01]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetAdmissionPolicy {
    pub bundle: FleetBundleId,
    /// Require `FLAG_FAT_MULTI_ISA` with both `x86_64` and `aarch64` slices + 1-to-1 symbol parity.
    pub require_fat_x86_64_and_aarch64: bool,
    /// Reject [`DEV_CI_LMS_PUBKEY_BLAKE3`] fail-closed.
    pub reject_dev_ci_lms_key: bool,
    /// Require a caller-supplied 56-byte LMS or 60-byte HSS production public key.
    pub require_production_lms_pubkey: bool,
    /// Reject synthetic tautology proofs (`∀ P : Prop, P → P`, `NobleBaseId`,
    /// `RisingTideGateStructuralBase`) fail-closed (`E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN`).
    pub forbid_tautology_proofs: bool,
    /// Optional exact set of required exported symbols (each must have both `x86_64` + `aarch64`
    /// slices and embedded `NLD1` proof deltas).
    pub required_symbols: Vec<String>,
}

impl FleetAdmissionPolicy {
    /// Strict production default: fat `x86_64` + `aarch64` `.npkg` v3 only, production LMS/HSS
    /// public key required, `DEV_CI_LMS_PUBKEY_BLAKE3` forbidden, and synthetic `∀ P, P → P`
    /// tautology proofs forbidden.
    pub fn production(bundle: FleetBundleId) -> Self {
        Self {
            bundle,
            require_fat_x86_64_and_aarch64: true,
            reject_dev_ci_lms_key: true,
            require_production_lms_pubkey: true,
            forbid_tautology_proofs: true,
            required_symbols: Vec::new(),
        }
    }

    /// Explicit wire-container test policy allowing synthetic structural harness `NLD1` blobs
    /// ONLY in container-framing tests (NEVER production admission or `MachineByteCodeBound`).
    pub fn structural_wire_test_only(bundle: FleetBundleId) -> Self {
        Self {
            bundle,
            require_fat_x86_64_and_aarch64: true,
            reject_dev_ci_lms_key: true,
            require_production_lms_pubkey: true,
            forbid_tautology_proofs: false,
            required_symbols: Vec::new(),
        }
    }

    pub fn with_required_symbols<I, S>(mut self, symbols: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.required_symbols = symbols.into_iter().map(Into::into).collect();
        self
    }
}

/// Banned tautology placeholder base identifiers that must NEVER appear in any verified or
/// `MachineByteCodeBound` `NLD1` proof delta.
pub const BANNED_TAUTOLOGY_BASE_NAMES: &[&str] = &[
    "NobleBaseId",
    "NobleFleetMantleBase",
    "RisingTideGateStructuralBase",
    "StructuralBaseId",
    "TautologyBase",
];

fn read_leb_u32(buf: &[u8], cur: &mut usize) -> Option<u32> {
    let mut out = 0u32;
    let mut shift = 0u32;
    for _ in 0..5 {
        let b = *buf.get(*cur)?;
        *cur = cur.saturating_add(1);
        out |= u32::from(b & 0x7F).checked_shl(shift)?;
        if (b & 0x80) == 0 {
            return Some(out);
        }
        shift = shift.saturating_add(7);
    }
    None
}

fn read_leb_u64(buf: &[u8], cur: &mut usize) -> Option<u64> {
    let mut out = 0u64;
    let mut shift = 0u32;
    for _ in 0..10 {
        let b = *buf.get(*cur)?;
        *cur = cur.saturating_add(1);
        out |= u64::from(b & 0x7F).checked_shl(shift)?;
        if (b & 0x80) == 0 {
            return Some(out);
        }
        shift = shift.saturating_add(7);
    }
    None
}

fn read_u8_at(buf: &[u8], cur: &mut usize) -> Option<u8> {
    let b = *buf.get(*cur)?;
    *cur = cur.saturating_add(1);
    Some(b)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MiniExpr {
    BVar(u64),
    Sort(u32),
    Const(u32),
    App {
        fn_expr: u32,
        arg_expr: u32,
    },
    Lam {
        ty: u32,
        body: u32,
    },
    Forall {
        ty: u32,
        body: u32,
    },
    LetE {
        ty: u32,
        val: u32,
        body: u32,
    },
    NatLit(u32),
    StrLit(u32),
    Proj {
        type_name: u32,
        idx: u64,
        struct_expr: u32,
    },
}

type TautEnv = Rc<Vec<TautEnvEntry>>;

#[derive(Clone, Debug)]
enum TautEnvEntry {
    /// Bound `∀` variable with a globally unique binder id.
    ForallVar { binder_id: usize },
    /// `let` binding or beta-reduced `App(Lam, arg)` closure carrying its own defining environment.
    LetBinding { expr_idx: u32, env: TautEnv },
}

#[derive(Clone, Debug)]
struct ScopedExpr {
    expr_idx: u32,
    env: TautEnv,
}

#[derive(Clone, Debug)]
enum ResolvedHead {
    BoundVar(usize),
    Sort(u32),
    Const(u32),
    App {
        fn_expr: ScopedExpr,
        arg_expr: ScopedExpr,
    },
    Lam {
        body: u32,
        env: TautEnv,
    },
    Forall {
        ty: u32,
        body: u32,
        env: TautEnv,
    },
    Atom,
    Exhausted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EqCheck {
    Equal,
    Distinct,
    Exhausted,
}

enum SyntacticNode {
    BoundVar(usize),
    Expr(MiniExpr, TautEnv),
}

const MAX_TAUT_UNFOLD_FUEL: usize = 128;
const MAX_TAUT_ENV_DEPTH: usize = 64;
const E_TAUT_EXHAUSTED: &str =
    "anti-tautology scanner exhausted unfold fuel/binder depth or encountered invalid expr_idx";

fn resolve_name_str(names: &[String], name_idx: u32) -> Option<&str> {
    if name_idx == 0 {
        return None;
    }
    names.get((name_idx - 1) as usize).map(String::as_str)
}

/// Resolve the head of `expr_idx` under closure environment `env`, unfolding local delta `Def`s
/// (with bounded fuel & explicit recursion depth), `LetE` bindings, `BVar` let-aliases, and
/// arbitrary curried beta-redexes `App(Lam, arg)` using explicit closure environments (zero
/// De Bruijn variable capture and zero unbounded recursion on cyclic `App` nodes).
fn resolve_taut_head(
    exprs: &[MiniExpr],
    delta_defs: &BTreeMap<u32, u32>,
    mut expr_idx: u32,
    mut env: TautEnv,
    depth: usize,
    fuel: &mut usize,
) -> ResolvedHead {
    if depth >= MAX_TAUT_ENV_DEPTH {
        return ResolvedHead::Exhausted;
    }
    loop {
        if *fuel == 0 {
            return ResolvedHead::Exhausted;
        }
        let Some(&node) = exprs.get(expr_idx as usize) else {
            return ResolvedHead::Exhausted;
        };
        match node {
            MiniExpr::BVar(k) => {
                let Ok(k_usize) = usize::try_from(k) else {
                    return ResolvedHead::Exhausted;
                };
                if k_usize >= env.len() {
                    return ResolvedHead::Exhausted;
                }
                match &env[env.len() - 1 - k_usize] {
                    TautEnvEntry::ForallVar { binder_id } => {
                        return ResolvedHead::BoundVar(*binder_id);
                    }
                    TautEnvEntry::LetBinding {
                        expr_idx: bound_expr,
                        env: bound_env,
                    } => {
                        *fuel -= 1;
                        let next_idx = *bound_expr;
                        let next_env = Rc::clone(bound_env);
                        expr_idx = next_idx;
                        env = next_env;
                    }
                }
            }
            MiniExpr::Sort(lvl) => return ResolvedHead::Sort(lvl),
            MiniExpr::Const(name_idx) => {
                if let Some(&def_val) = delta_defs.get(&name_idx) {
                    *fuel -= 1;
                    // Top-level delta definitions are closed terms (empty lexical environment).
                    expr_idx = def_val;
                    env = Rc::new(Vec::new());
                } else {
                    return ResolvedHead::Const(name_idx);
                }
            }
            MiniExpr::LetE { ty: _, val, body } => {
                if env.len() >= MAX_TAUT_ENV_DEPTH {
                    return ResolvedHead::Exhausted;
                }
                *fuel -= 1;
                let val_env = Rc::clone(&env);
                let mut next_env = (*env).clone();
                next_env.push(TautEnvEntry::LetBinding {
                    expr_idx: val,
                    env: val_env,
                });
                env = Rc::new(next_env);
                expr_idx = body;
            }
            MiniExpr::Lam { ty: _, body } => {
                return ResolvedHead::Lam { body, env };
            }
            MiniExpr::Forall { ty, body } => {
                return ResolvedHead::Forall { ty, body, env };
            }
            MiniExpr::App { fn_expr, arg_expr } => {
                if depth + 1 >= MAX_TAUT_ENV_DEPTH || *fuel == 0 {
                    return ResolvedHead::Exhausted;
                }
                *fuel -= 1;
                let caller_env = Rc::clone(&env);
                let fn_head = resolve_taut_head(
                    exprs,
                    delta_defs,
                    fn_expr,
                    Rc::clone(&caller_env),
                    depth + 1,
                    fuel,
                );
                match fn_head {
                    ResolvedHead::Exhausted => return ResolvedHead::Exhausted,
                    ResolvedHead::Lam { body, env: lam_env } => {
                        if lam_env.len() >= MAX_TAUT_ENV_DEPTH || *fuel == 0 {
                            return ResolvedHead::Exhausted;
                        }
                        *fuel -= 1;
                        // Push argument closure `(arg_expr, caller_env)` onto `lam_env` (NEVER
                        // onto `caller_env`) to avoid De Bruijn variable capture and support
                        // arbitrary curried N-arg `def`/`let` aliases!
                        let mut next_env = (*lam_env).clone();
                        next_env.push(TautEnvEntry::LetBinding {
                            expr_idx: arg_expr,
                            env: caller_env,
                        });
                        env = Rc::new(next_env);
                        expr_idx = body;
                    }
                    _ => {
                        return ResolvedHead::App {
                            fn_expr: ScopedExpr {
                                expr_idx: fn_expr,
                                env: Rc::clone(&caller_env),
                            },
                            arg_expr: ScopedExpr {
                                expr_idx: arg_expr,
                                env: caller_env,
                            },
                        };
                    }
                }
            }
            MiniExpr::NatLit(_) | MiniExpr::StrLit(_) | MiniExpr::Proj { .. } => {
                return ResolvedHead::Atom;
            }
        }
    }
}

/// Resolve `BVar` through `LetBinding` closures and strip `LetE` wrappers WITHOUT unfolding
/// arbitrary domain `Def`s, for syntactic equality comparison on `Eq α lhs rhs`.
/// Returns `Err(())` on fuel/depth exhaustion or invalid/OOB `expr_idx` / `BVar` (fail-closed).
fn resolve_syntactic_node(
    exprs: &[MiniExpr],
    mut expr_idx: u32,
    mut env: TautEnv,
    fuel: &mut usize,
) -> Result<SyntacticNode, ()> {
    loop {
        if *fuel == 0 {
            return Err(());
        }
        let Some(&node) = exprs.get(expr_idx as usize) else {
            return Err(());
        };
        match node {
            MiniExpr::BVar(k) => {
                let k_usize = usize::try_from(k).map_err(|_| ())?;
                if k_usize >= env.len() {
                    return Err(());
                }
                match &env[env.len() - 1 - k_usize] {
                    TautEnvEntry::ForallVar { binder_id } => {
                        return Ok(SyntacticNode::BoundVar(*binder_id));
                    }
                    TautEnvEntry::LetBinding {
                        expr_idx: bound_expr,
                        env: bound_env,
                    } => {
                        *fuel -= 1;
                        let next_idx = *bound_expr;
                        let next_env = Rc::clone(bound_env);
                        expr_idx = next_idx;
                        env = next_env;
                    }
                }
            }
            MiniExpr::LetE { ty: _, val, body } => {
                if env.len() >= MAX_TAUT_ENV_DEPTH {
                    return Err(());
                }
                *fuel -= 1;
                let val_env = Rc::clone(&env);
                let mut next_env = (*env).clone();
                next_env.push(TautEnvEntry::LetBinding {
                    expr_idx: val,
                    env: val_env,
                });
                env = Rc::new(next_env);
                expr_idx = body;
            }
            other => return Ok(SyntacticNode::Expr(other, env)),
        }
    }
}

/// Tri-state syntactic equality check over two independent closure expressions `(a, b)`,
/// preserving separate environments `a.env` and `b.env` and failing closed (`EqCheck::Exhausted`)
/// on fuel/depth exhaustion or OOB indices.
fn scoped_exprs_syntactically_equal(
    exprs: &[MiniExpr],
    a: &ScopedExpr,
    b: &ScopedExpr,
    next_synth_binder: &mut usize,
    fuel: &mut usize,
) -> EqCheck {
    if *fuel == 0 {
        return EqCheck::Exhausted;
    }
    if (a.expr_idx as usize) >= exprs.len() || (b.expr_idx as usize) >= exprs.len() {
        return EqCheck::Exhausted;
    }
    if a.expr_idx == b.expr_idx && Rc::ptr_eq(&a.env, &b.env) {
        return EqCheck::Equal;
    }
    *fuel -= 1;
    let Ok(na) = resolve_syntactic_node(exprs, a.expr_idx, Rc::clone(&a.env), fuel) else {
        return EqCheck::Exhausted;
    };
    let Ok(nb) = resolve_syntactic_node(exprs, b.expr_idx, Rc::clone(&b.env), fuel) else {
        return EqCheck::Exhausted;
    };
    match (na, nb) {
        (SyntacticNode::BoundVar(x), SyntacticNode::BoundVar(y)) => {
            if x == y {
                EqCheck::Equal
            } else {
                EqCheck::Distinct
            }
        }
        (SyntacticNode::BoundVar(_), _) | (_, SyntacticNode::BoundVar(_)) => EqCheck::Distinct,
        (SyntacticNode::Expr(ea, env_a), SyntacticNode::Expr(eb, env_b)) => match (ea, eb) {
            (MiniExpr::Sort(x), MiniExpr::Sort(y)) => {
                if x == y {
                    EqCheck::Equal
                } else {
                    EqCheck::Distinct
                }
            }
            (MiniExpr::Const(x), MiniExpr::Const(y)) => {
                if x == y {
                    EqCheck::Equal
                } else {
                    EqCheck::Distinct
                }
            }
            (MiniExpr::NatLit(x), MiniExpr::NatLit(y)) => {
                if x == y {
                    EqCheck::Equal
                } else {
                    EqCheck::Distinct
                }
            }
            (MiniExpr::StrLit(x), MiniExpr::StrLit(y)) => {
                if x == y {
                    EqCheck::Equal
                } else {
                    EqCheck::Distinct
                }
            }
            (
                MiniExpr::App {
                    fn_expr: fa,
                    arg_expr: aa,
                },
                MiniExpr::App {
                    fn_expr: fb,
                    arg_expr: ab,
                },
            ) => {
                match scoped_exprs_syntactically_equal(
                    exprs,
                    &ScopedExpr {
                        expr_idx: fa,
                        env: Rc::clone(&env_a),
                    },
                    &ScopedExpr {
                        expr_idx: fb,
                        env: Rc::clone(&env_b),
                    },
                    next_synth_binder,
                    fuel,
                ) {
                    EqCheck::Equal => scoped_exprs_syntactically_equal(
                        exprs,
                        &ScopedExpr {
                            expr_idx: aa,
                            env: env_a,
                        },
                        &ScopedExpr {
                            expr_idx: ab,
                            env: env_b,
                        },
                        next_synth_binder,
                        fuel,
                    ),
                    other => other,
                }
            }
            (
                MiniExpr::Proj {
                    type_name: ta,
                    idx: ia,
                    struct_expr: sa,
                },
                MiniExpr::Proj {
                    type_name: tb,
                    idx: ib,
                    struct_expr: sb,
                },
            ) => {
                if ta != tb || ia != ib {
                    EqCheck::Distinct
                } else {
                    scoped_exprs_syntactically_equal(
                        exprs,
                        &ScopedExpr {
                            expr_idx: sa,
                            env: env_a,
                        },
                        &ScopedExpr {
                            expr_idx: sb,
                            env: env_b,
                        },
                        next_synth_binder,
                        fuel,
                    )
                }
            }
            (MiniExpr::Lam { ty: tya, body: ba }, MiniExpr::Lam { ty: tyb, body: bb })
            | (MiniExpr::Forall { ty: tya, body: ba }, MiniExpr::Forall { ty: tyb, body: bb }) => {
                match scoped_exprs_syntactically_equal(
                    exprs,
                    &ScopedExpr {
                        expr_idx: tya,
                        env: Rc::clone(&env_a),
                    },
                    &ScopedExpr {
                        expr_idx: tyb,
                        env: Rc::clone(&env_b),
                    },
                    next_synth_binder,
                    fuel,
                ) {
                    EqCheck::Equal => {
                        if env_a.len() >= MAX_TAUT_ENV_DEPTH || env_b.len() >= MAX_TAUT_ENV_DEPTH {
                            return EqCheck::Exhausted;
                        }
                        let synth_id = *next_synth_binder;
                        *next_synth_binder = next_synth_binder.saturating_add(1);
                        let mut next_a = (*env_a).clone();
                        next_a.push(TautEnvEntry::ForallVar {
                            binder_id: synth_id,
                        });
                        let mut next_b = (*env_b).clone();
                        next_b.push(TautEnvEntry::ForallVar {
                            binder_id: synth_id,
                        });
                        scoped_exprs_syntactically_equal(
                            exprs,
                            &ScopedExpr {
                                expr_idx: ba,
                                env: Rc::new(next_a),
                            },
                            &ScopedExpr {
                                expr_idx: bb,
                                env: Rc::new(next_b),
                            },
                            next_synth_binder,
                            fuel,
                        )
                    }
                    other => other,
                }
            }
            _ => EqCheck::Distinct,
        },
    }
}

/// Checks whether a theorem's `type_expr` is a trivial tautology, including through arbitrary
/// curried local delta `def` aliases and `let` bindings (strictly fail-closed on fuel/depth
/// exhaustion or OOB indices):
/// 1. `∀ P : Prop, P → P` and general K-combinator / projection tautologies
///    `∀ (P_0 .. P_k : Prop), ... → P_i → ... → P_i`,
/// 2. Bare `True` (and `∀ ..., True`),
/// 3. Reflexive equality `Eq α x x` (and `∀ ..., Eq α x x`, e.g. `0 = 0`, `∀ n : Nat, n = n`)
///    when LHS and RHS are syntactically identical under their closure environments.
fn classify_trivial_tautology_thm(
    names: &[String],
    exprs: &[MiniExpr],
    delta_defs: &BTreeMap<u32, u32>,
    type_expr: u32,
) -> Option<&'static str> {
    let mut env: TautEnv = Rc::new(Vec::new());
    let mut cur = type_expr;
    let mut fuel = MAX_TAUT_UNFOLD_FUEL;
    let mut next_binder_id: usize = 0;
    let mut prop_binders: BTreeSet<usize> = BTreeSet::new();
    let mut prop_hyps: BTreeSet<usize> = BTreeSet::new();

    for _ in 0..MAX_TAUT_ENV_DEPTH {
        let head = resolve_taut_head(exprs, delta_defs, cur, Rc::clone(&env), 0, &mut fuel);
        match head {
            ResolvedHead::Forall {
                ty,
                body,
                env: forall_env,
            } => {
                // Inspect the binder's domain type `ty` in its closure environment `forall_env`.
                let mut ty_fuel = MAX_TAUT_UNFOLD_FUEL;
                let ty_head = resolve_taut_head(
                    exprs,
                    delta_defs,
                    ty,
                    Rc::clone(&forall_env),
                    0,
                    &mut ty_fuel,
                );
                let binder_id = next_binder_id;
                next_binder_id = next_binder_id.saturating_add(1);
                match ty_head {
                    ResolvedHead::Exhausted => return Some(E_TAUT_EXHAUSTED),
                    ResolvedHead::Sort(0) => {
                        prop_binders.insert(binder_id);
                    }
                    ResolvedHead::BoundVar(target_id) => {
                        if prop_binders.contains(&target_id) {
                            prop_hyps.insert(target_id);
                        }
                    }
                    _ => {}
                }
                if forall_env.len() >= MAX_TAUT_ENV_DEPTH {
                    return Some(E_TAUT_EXHAUSTED);
                }
                let mut next_env = (*forall_env).clone();
                next_env.push(TautEnvEntry::ForallVar { binder_id });
                env = Rc::new(next_env);
                cur = body;
            }
            ResolvedHead::Const(name_idx) => {
                if resolve_name_str(names, name_idx) == Some("True") {
                    return Some("vacuous `True` tautology theorem in NLD1 delta");
                }
                return None;
            }
            ResolvedHead::BoundVar(concl_binder_id) => {
                if prop_hyps.contains(&concl_binder_id) {
                    return Some(
                        "vacuous propositional projection tautology (`∀ P .., P → .. → P`) theorem in NLD1 delta",
                    );
                }
                return None;
            }
            ResolvedHead::App { fn_expr, arg_expr } => {
                // Collect the `App` spine `head a0 a1 a2 ...` preserving each operand's own
                // closure environment `ScopedExpr { expr_idx, env }` across local `Def` unfolding!
                let mut args_rev: Vec<ScopedExpr> = vec![arg_expr];
                let mut spine_fn = fn_expr;
                let mut spine_head_const: Option<u32> = None;
                let mut spine_done = false;
                for _ in 0..MAX_TAUT_ENV_DEPTH {
                    let mut fn_fuel = MAX_TAUT_UNFOLD_FUEL;
                    match resolve_taut_head(
                        exprs,
                        delta_defs,
                        spine_fn.expr_idx,
                        Rc::clone(&spine_fn.env),
                        0,
                        &mut fn_fuel,
                    ) {
                        ResolvedHead::App {
                            fn_expr: inner_fn,
                            arg_expr: inner_arg,
                        } => {
                            args_rev.push(inner_arg);
                            spine_fn = inner_fn;
                        }
                        ResolvedHead::Const(name_idx) => {
                            spine_head_const = Some(name_idx);
                            spine_done = true;
                            break;
                        }
                        ResolvedHead::Exhausted => return Some(E_TAUT_EXHAUSTED),
                        _ => {
                            spine_done = true;
                            break;
                        }
                    }
                }
                if !spine_done {
                    return Some(E_TAUT_EXHAUSTED);
                }
                if let Some(head_name_idx) = spine_head_const {
                    if resolve_name_str(names, head_name_idx) == Some("Eq") && args_rev.len() == 3 {
                        // `args_rev` is `[rhs, lhs, alpha]`, each carrying its own closure `env`.
                        let rhs = &args_rev[0];
                        let lhs = &args_rev[1];
                        let mut eq_fuel = MAX_TAUT_UNFOLD_FUEL;
                        match scoped_exprs_syntactically_equal(
                            exprs,
                            lhs,
                            rhs,
                            &mut next_binder_id,
                            &mut eq_fuel,
                        ) {
                            EqCheck::Equal => {
                                return Some(
                                    "vacuous reflexive equality (`Eq α x x`) tautology theorem in NLD1 delta",
                                );
                            }
                            EqCheck::Exhausted => return Some(E_TAUT_EXHAUSTED),
                            EqCheck::Distinct => {}
                        }
                    }
                }
                return None;
            }
            ResolvedHead::Exhausted => return Some(E_TAUT_EXHAUSTED),
            ResolvedHead::Sort(_) | ResolvedHead::Lam { .. } | ResolvedHead::Atom => return None,
        }
    }
    Some(E_TAUT_EXHAUSTED)
}

/// Inspects an `NLD1` binary Merkle-delta blob and returns `Some(reason)` if it:
/// 1. Contains a banned tautology placeholder identifier (`NobleBaseId`,
///    `NobleFleetMantleBase`, `RisingTideGateStructuralBase`, ...), OR
/// 2. Contains ANY theorem declaration (`DECL_TAG_THM == 2`) across all `0..delta_decl_count`
///    entries whose type (directly or through local delta `def` / `let` aliases) is a vacuous
///    tautology (`∀ P : Prop, P → P`, K-combinator / projection `∀ P Q : Prop, P → Q → P`,
///    bare/quantified `True`, or reflexive equality `Eq α x x` with syntactically identical
///    LHS and RHS), OR
/// 3. Has a malformed, truncated, or unparseable NLD1 table (strictly fail-closed!).
pub fn detect_tautology_nld1_reason(nld1_bytes: &[u8]) -> Option<&'static str> {
    const E_MALFORMED: &str = "malformed or truncated NLD1 delta table";
    if nld1_bytes.len() < NLD1_HEADER_BYTES || &nld1_bytes[0..4] != b"NLD1" {
        return Some(E_MALFORMED);
    }
    let Some(delta_decl_count) = read_u32_le(nld1_bytes, 44).map(|v| v as usize) else {
        return Some(E_MALFORMED);
    };
    let Some(string_table_len) = read_u32_le(nld1_bytes, 48).map(|v| v as usize) else {
        return Some(E_MALFORMED);
    };
    let Some(name_table_len) = read_u32_le(nld1_bytes, 52).map(|v| v as usize) else {
        return Some(E_MALFORMED);
    };
    let Some(level_table_len) = read_u32_le(nld1_bytes, 56).map(|v| v as usize) else {
        return Some(E_MALFORMED);
    };
    let Some(expr_table_len) = read_u32_le(nld1_bytes, 60).map(|v| v as usize) else {
        return Some(E_MALFORMED);
    };

    let mut cur = NLD1_HEADER_BYTES;
    // 1. string_table — retain strings and check banned tautology base identifiers directly.
    let mut strings = Vec::with_capacity(string_table_len.min(4096));
    for _ in 0..string_table_len {
        let Some(slen) = read_leb_u32(nld1_bytes, &mut cur).map(|v| v as usize) else {
            return Some(E_MALFORMED);
        };
        let Some(end) = cur.checked_add(slen) else {
            return Some(E_MALFORMED);
        };
        let Some(sbytes) = nld1_bytes.get(cur..end) else {
            return Some(E_MALFORMED);
        };
        cur = end;
        let Ok(s) = core::str::from_utf8(sbytes) else {
            return Some(E_MALFORMED);
        };
        if BANNED_TAUTOLOGY_BASE_NAMES.contains(&s) {
            return Some("banned tautology placeholder base name in NLD1 string_table");
        }
        strings.push(s.to_string());
    }
    // 2. name_table (1-based DAG order: entry i has 1-based index i+1)
    let mut names: Vec<String> = Vec::with_capacity(name_table_len.min(4096));
    for idx_zero in 0..name_table_len {
        let cur_one_based = (idx_zero as u32).saturating_add(1);
        let Some(tag) = read_u8_at(nld1_bytes, &mut cur) else {
            return Some(E_MALFORMED);
        };
        match tag {
            1 => {
                let Some(parent) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(str_idx) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if parent >= cur_one_based {
                    return Some(E_MALFORMED);
                }
                let Some(seg) = strings.get(str_idx as usize) else {
                    return Some(E_MALFORMED);
                };
                let full = if parent == 0 {
                    seg.clone()
                } else {
                    format!("{}.{seg}", names[(parent - 1) as usize])
                };
                names.push(full);
            }
            2 => {
                let Some(parent) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(num) = read_leb_u64(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if parent >= cur_one_based {
                    return Some(E_MALFORMED);
                }
                let full = if parent == 0 {
                    num.to_string()
                } else {
                    format!("{}.{num}", names[(parent - 1) as usize])
                };
                names.push(full);
            }
            _ => return Some(E_MALFORMED),
        }
    }
    // 3. level_table
    for _ in 0..level_table_len {
        let Some(tag) = read_u8_at(nld1_bytes, &mut cur) else {
            return Some(E_MALFORMED);
        };
        match tag {
            1 | 4 => {
                if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                    return Some(E_MALFORMED);
                }
            }
            2 | 3 => {
                if read_leb_u32(nld1_bytes, &mut cur).is_none()
                    || read_leb_u32(nld1_bytes, &mut cur).is_none()
                {
                    return Some(E_MALFORMED);
                }
            }
            _ => return Some(E_MALFORMED),
        }
    }
    // 4. expr_table — retain full CIC AST structure and enforce strict DAG child < cur_idx order.
    let mut exprs = Vec::with_capacity(expr_table_len.min(4096));
    for expr_pos in 0..expr_table_len {
        let cur_expr_idx = expr_pos as u32;
        let Some(tag) = read_u8_at(nld1_bytes, &mut cur) else {
            return Some(E_MALFORMED);
        };
        let me = match tag {
            0 => {
                let Some(idx) = read_leb_u64(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                MiniExpr::BVar(idx)
            }
            1 => {
                let Some(lvl) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                MiniExpr::Sort(lvl)
            }
            2 => {
                let Some(name_idx) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(ucnt) = read_leb_u32(nld1_bytes, &mut cur).map(|v| v as usize) else {
                    return Some(E_MALFORMED);
                };
                for _ in 0..ucnt {
                    if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                        return Some(E_MALFORMED);
                    }
                }
                MiniExpr::Const(name_idx)
            }
            3 => {
                let Some(fn_expr) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(arg_expr) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if fn_expr >= cur_expr_idx || arg_expr >= cur_expr_idx {
                    return Some(E_MALFORMED);
                }
                MiniExpr::App { fn_expr, arg_expr }
            }
            4 => {
                if read_leb_u32(nld1_bytes, &mut cur).is_none()
                    || read_u8_at(nld1_bytes, &mut cur).is_none()
                {
                    return Some(E_MALFORMED);
                }
                let Some(ty) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(body) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if ty >= cur_expr_idx || body >= cur_expr_idx {
                    return Some(E_MALFORMED);
                }
                MiniExpr::Lam { ty, body }
            }
            5 => {
                if read_leb_u32(nld1_bytes, &mut cur).is_none()
                    || read_u8_at(nld1_bytes, &mut cur).is_none()
                {
                    return Some(E_MALFORMED);
                }
                let Some(ty) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(body) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if ty >= cur_expr_idx || body >= cur_expr_idx {
                    return Some(E_MALFORMED);
                }
                MiniExpr::Forall { ty, body }
            }
            6 => {
                if read_leb_u32(nld1_bytes, &mut cur).is_none()
                    || read_u8_at(nld1_bytes, &mut cur).is_none()
                {
                    return Some(E_MALFORMED);
                }
                let Some(ty) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(val) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(body) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if ty >= cur_expr_idx || val >= cur_expr_idx || body >= cur_expr_idx {
                    return Some(E_MALFORMED);
                }
                MiniExpr::LetE { ty, val, body }
            }
            7 => {
                let Some(si) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                MiniExpr::NatLit(si)
            }
            8 => {
                let Some(si) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                MiniExpr::StrLit(si)
            }
            9 => {
                let Some(type_name) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(idx) = read_leb_u64(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(struct_expr) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if struct_expr >= cur_expr_idx {
                    return Some(E_MALFORMED);
                }
                MiniExpr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                }
            }
            _ => return Some(E_MALFORMED),
        };
        exprs.push(me);
    }
    // 5. delta_decls — walk EVERY declaration 0..delta_decl_count across all kinds 0..=7,
    //    recording local `Def` bodies for bounded delta-unfolding and scanning EVERY `Thm`.
    let mut delta_defs: BTreeMap<u32, u32> = BTreeMap::new();
    let mut thm_types: Vec<u32> = Vec::new();
    for _ in 0..delta_decl_count {
        let Some(kind) = read_u8_at(nld1_bytes, &mut cur) else {
            return Some(E_MALFORMED);
        };
        let Some(decl_name) = read_leb_u32(nld1_bytes, &mut cur) else {
            return Some(E_MALFORMED);
        };
        let Some(lp_cnt) = read_leb_u32(nld1_bytes, &mut cur).map(|v| v as usize) else {
            return Some(E_MALFORMED);
        };
        for _ in 0..lp_cnt {
            if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                return Some(E_MALFORMED);
            }
        }
        let Some(type_expr) = read_leb_u32(nld1_bytes, &mut cur) else {
            return Some(E_MALFORMED);
        };
        match kind {
            0 => {
                // DECL_TAG_AXIOM
            }
            1 => {
                // DECL_TAG_DEF: value_expr + hint tag (0=Opaque, 1=Abbrev, 2=Regular(height))
                let Some(val_expr) = read_leb_u32(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                let Some(hint) = read_u8_at(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                match hint {
                    0 | 1 => {}
                    2 => {
                        if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                            return Some(E_MALFORMED);
                        }
                    }
                    _ => return Some(E_MALFORMED),
                }
                delta_defs.insert(decl_name, val_expr);
            }
            2 => {
                // DECL_TAG_THM: value_expr + structural tautology check (deferred after delta_defs collected)
                if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                    return Some(E_MALFORMED);
                }
                thm_types.push(type_expr);
            }
            3 => {
                // DECL_TAG_OPAQUE: value_expr
                if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                    return Some(E_MALFORMED);
                }
            }
            4 => {
                // DECL_TAG_QUOT: quot_kind u8 (0..=3)
                let Some(qk) = read_u8_at(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if qk > 3 {
                    return Some(E_MALFORMED);
                }
            }
            5 => {
                // DECL_TAG_IND
                if read_leb_u64(nld1_bytes, &mut cur).is_none()
                    || read_leb_u64(nld1_bytes, &mut cur).is_none()
                {
                    return Some(E_MALFORMED);
                }
                let Some(all_len) = read_leb_u32(nld1_bytes, &mut cur).map(|v| v as usize) else {
                    return Some(E_MALFORMED);
                };
                for _ in 0..all_len {
                    if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                        return Some(E_MALFORMED);
                    }
                }
                let Some(ctors_len) = read_leb_u32(nld1_bytes, &mut cur).map(|v| v as usize) else {
                    return Some(E_MALFORMED);
                };
                for _ in 0..ctors_len {
                    if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                        return Some(E_MALFORMED);
                    }
                }
                let Some(ind_flags) = read_u8_at(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if (ind_flags & !0x03) != 0 {
                    return Some(E_MALFORMED);
                }
                if read_leb_u64(nld1_bytes, &mut cur).is_none() {
                    return Some(E_MALFORMED);
                }
            }
            6 => {
                // DECL_TAG_CTOR
                if read_leb_u32(nld1_bytes, &mut cur).is_none()
                    || read_leb_u64(nld1_bytes, &mut cur).is_none()
                    || read_leb_u64(nld1_bytes, &mut cur).is_none()
                    || read_leb_u64(nld1_bytes, &mut cur).is_none()
                {
                    return Some(E_MALFORMED);
                }
            }
            7 => {
                // DECL_TAG_REC
                let Some(all_len) = read_leb_u32(nld1_bytes, &mut cur).map(|v| v as usize) else {
                    return Some(E_MALFORMED);
                };
                for _ in 0..all_len {
                    if read_leb_u32(nld1_bytes, &mut cur).is_none() {
                        return Some(E_MALFORMED);
                    }
                }
                if read_leb_u64(nld1_bytes, &mut cur).is_none()
                    || read_leb_u64(nld1_bytes, &mut cur).is_none()
                    || read_leb_u64(nld1_bytes, &mut cur).is_none()
                    || read_leb_u64(nld1_bytes, &mut cur).is_none()
                {
                    return Some(E_MALFORMED);
                }
                let Some(k_byte) = read_u8_at(nld1_bytes, &mut cur) else {
                    return Some(E_MALFORMED);
                };
                if k_byte > 1 {
                    return Some(E_MALFORMED);
                }
                let Some(rules_len) = read_leb_u32(nld1_bytes, &mut cur).map(|v| v as usize) else {
                    return Some(E_MALFORMED);
                };
                for _ in 0..rules_len {
                    if read_leb_u32(nld1_bytes, &mut cur).is_none()
                        || read_leb_u64(nld1_bytes, &mut cur).is_none()
                        || read_leb_u32(nld1_bytes, &mut cur).is_none()
                    {
                        return Some(E_MALFORMED);
                    }
                }
            }
            _ => return Some(E_MALFORMED),
        }
    }
    if cur != nld1_bytes.len() {
        return Some(E_MALFORMED);
    }
    for type_expr in thm_types {
        if let Some(reason) = classify_trivial_tautology_thm(&names, &exprs, &delta_defs, type_expr)
        {
            return Some(reason);
        }
    }
    None
}

/// The provenance tier a package earns for `spec` on the `isa` slice (audit F6).
///
/// `MachineByteCodeBound` needs both: the catalog holds a byte proof for the slice's
/// architecture, AND `code_bound` (minted only by `verify_npkg_v3_and_replay_code_bound`)
/// replayed that exact `(isa, symbol)` under a consumer `DeltaCodeBinding`, so the theorem is
/// about the slice's bytes. Without that evidence the slice gets the catalog's `unbound_tier`.
pub fn derive_provenance_tier(
    spec: &FleetKernelSpec,
    isa: IsaProfile,
    code_bound: Option<&NpkgV3CodeBound<'_>>,
) -> ProofProvenanceTier {
    let byte_bound = code_bound.is_some_and(|cb| {
        cb.view().code_bound()
            && cb.view().replayed_symbols().iter().any(|rec| {
                rec.symbol_name() == spec.symbol
                    && rec.isa_profile().wire_id() == isa.wire_id()
                    && rec.kernel_report().meaning_closure_blake3().is_some()
            })
    });
    if byte_bound && spec.byte_proof_isas.contains(&isa.target_arch()) {
        ProofProvenanceTier::MachineByteCodeBound
    } else {
        spec.unbound_tier
    }
}

/// Shift-left anti-tautology & provenance-tier assertion for packing and verification:
/// - Rejects any `NLD1` proof delta containing `∀ P : Prop, P → P` or banned tautology
///   placeholder names (`NobleBaseId`, `RisingTideGateStructuralBase`) from ever being
///   tagged as [`ProofProvenanceTier::MachineByteCodeBound`] or `verified`.
/// - Rejects claiming [`ProofProvenanceTier::MachineByteCodeBound`] for a catalog kernel's
///   `isa` slice unless [`derive_provenance_tier`] derives it from `code_bound` (audit F6:
///   the catalog alone never makes a slice byte-bound).
pub fn assert_non_tautology_for_tier(
    symbol: &str,
    isa: IsaProfile,
    nld1_bytes: &[u8],
    claimed_tier: ProofProvenanceTier,
    code_bound: Option<&NpkgV3CodeBound<'_>>,
) -> Result<(), FleetAdmissionError> {
    if claimed_tier != ProofProvenanceTier::Unproved {
        if let Some(reason) = detect_tautology_nld1_reason(nld1_bytes) {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::TautologyProofForbidden,
                format!("symbol `{symbol}` cannot be tagged `{claimed_tier:?}`: {reason}"),
            ));
        }
    }
    if claimed_tier == ProofProvenanceTier::MachineByteCodeBound {
        let derived = find_fleet_kernel_by_symbol(symbol)
            .map(|spec| derive_provenance_tier(spec, isa, code_bound));
        if derived != Some(ProofProvenanceTier::MachineByteCodeBound) {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::TautologyProofForbidden,
                format!(
                    "symbol `{symbol}` on `{}` derives `{derived:?}` from the catalog and replay evidence, cannot claim MachineByteCodeBound",
                    isa.as_str()
                ),
            ));
        }
    }
    Ok(())
}

/// Sealed structural & policy admission verdict returned by [`validate_fleet_bundle_admission`].
///
/// Intentionally `Serialize`-only (zero `Deserialize`) and explicitly stamps
/// `live_cic_replay_required = true` so structural policy verification is never confused
/// with `NoStdLeanKernel` CIC proof replay.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FleetBundleAdmissionVerdict {
    bundle: FleetBundleId,
    pins: FleetFourLevelPins,
    npkg_blake3: [u8; 32],
    header_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    present_isas: Vec<IsaProfile>,
    symbol_count: usize,
    unique_symbol_names: Vec<String>,
    nld1_entry_count: usize,
    structural_policy_passed: bool,
    live_cic_replay_required: bool,
}

impl FleetBundleAdmissionVerdict {
    pub const fn bundle(&self) -> FleetBundleId {
        self.bundle
    }
    pub const fn pins(&self) -> &FleetFourLevelPins {
        &self.pins
    }
    pub const fn npkg_blake3(&self) -> &[u8; 32] {
        &self.npkg_blake3
    }
    pub const fn header_blake3(&self) -> &[u8; 32] {
        &self.header_blake3
    }
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }
    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }
    pub const fn proof_table_blake3(&self) -> &[u8; 32] {
        &self.proof_table_blake3
    }
    pub fn present_isas(&self) -> &[IsaProfile] {
        &self.present_isas
    }
    pub const fn symbol_count(&self) -> usize {
        self.symbol_count
    }
    pub fn unique_symbol_names(&self) -> &[String] {
        &self.unique_symbol_names
    }
    pub const fn nld1_entry_count(&self) -> usize {
        self.nld1_entry_count
    }
    pub const fn structural_policy_passed(&self) -> bool {
        self.structural_policy_passed
    }
    pub const fn live_cic_replay_required(&self) -> bool {
        self.live_cic_replay_required
    }
}

fn read_arr_32(bytes: &[u8], off: usize) -> Result<[u8; 32], FleetAdmissionError> {
    let end = off.checked_add(32).ok_or_else(|| {
        FleetAdmissionError::new(FleetAdmissionErrorKind::InvalidContainer, "offset overflow")
    })?;
    let s = bytes.get(off..end).ok_or_else(|| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "truncated 32-byte digest",
        )
    })?;
    let mut out = [0u8; 32];
    out.copy_from_slice(s);
    Ok(out)
}

fn read_arr_64(bytes: &[u8], off: usize) -> Result<[u8; 64], FleetAdmissionError> {
    let end = off.checked_add(64).ok_or_else(|| {
        FleetAdmissionError::new(FleetAdmissionErrorKind::InvalidContainer, "offset overflow")
    })?;
    let s = bytes.get(off..end).ok_or_else(|| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "truncated 64-byte extension header",
        )
    })?;
    let mut out = [0u8; 64];
    out.copy_from_slice(s);
    Ok(out)
}

fn hdr_u32(bytes: &[u8], off: usize) -> Result<u32, FleetAdmissionError> {
    read_u32_le(bytes, off).ok_or_else(|| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "truncated header u32",
        )
    })
}

fn hdr_u64(bytes: &[u8], off: usize) -> Result<u64, FleetAdmissionError> {
    read_u64_le(bytes, off).ok_or_else(|| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "truncated header u64",
        )
    })
}

fn decode_nul_padded(slice: &[u8], field: &'static str) -> Result<String, FleetAdmissionError> {
    let first_nul = slice.iter().position(|&b| b == 0).ok_or_else(|| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("{field} missing NUL terminator"),
        )
    })?;
    if first_nul == 0 {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("{field} is empty"),
        ));
    }
    if slice[first_nul..].iter().any(|&b| b != 0) {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("{field} has non-zero trailing bytes after NUL"),
        ));
    }
    core::str::from_utf8(&slice[..first_nul])
        .map(ToString::to_string)
        .map_err(|_| {
            FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("{field} invalid UTF-8"),
            )
        })
}

fn checked_slice<'a>(
    bytes: &'a [u8],
    off: u64,
    len: u64,
    name: &'static str,
) -> Result<&'a [u8], FleetAdmissionError> {
    if len == 0 {
        if off != 0 {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("empty section `{name}` has non-zero offset {off}"),
            ));
        }
        return Ok(&[]);
    }
    let start = usize::try_from(off).map_err(|_| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("{name} offset overflow"),
        )
    })?;
    let sz = usize::try_from(len).map_err(|_| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("{name} len overflow"),
        )
    })?;
    let end = start.checked_add(sz).ok_or_else(|| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("{name} span overflow"),
        )
    })?;
    bytes.get(start..end).ok_or_else(|| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("{name} out of bounds"),
        )
    })
}

fn verify_zero_gaps(
    buf: &[u8],
    regions: &mut [(usize, usize, &'static str)],
) -> Result<(), FleetAdmissionError> {
    regions.sort_by_key(|&(start, end, _)| (start, end));
    let mut cursor = 0usize;
    for &(start, end, name) in regions.iter() {
        if start < cursor {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("overlapping container section `{name}`"),
            ));
        }
        if buf[cursor..start].iter().any(|&b| b != 0) {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::ProofTampered,
                format!("non-zero padding byte before `{name}`"),
            ));
        }
        cursor = end;
    }
    if buf[cursor..].iter().any(|&b| b != 0) {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::ProofTampered,
            "non-zero trailing padding byte at end of container",
        ));
    }
    Ok(())
}

fn validate_embedded_nld1(sym_name: &str, nld1_bytes: &[u8]) -> Result<(), FleetAdmissionError> {
    let hdr = parse_nld1_header_envelope(nld1_bytes, MAX_NLD1_WIRE_BYTES).map_err(|e| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::ProofTampered,
            format!("symbol `{sym_name}` embedded NLD1 header invalid: {e:?}"),
        )
    })?;
    if hdr.delta_decl_count == 0 {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::MissingEmbeddedNld1,
            format!("symbol `{sym_name}` embedded NLD1 declares zero delta declarations"),
        ));
    }
    let mut h = blake3::Hasher::new();
    h.update(b"noble-lean-delta-export/v1\0");
    h.update(&nld1_bytes[0..NLD1_HEADER_PREFIX_BYTES]);
    h.update(&nld1_bytes[NLD1_HEADER_BYTES..]);
    let computed = *h.finalize().as_bytes();
    let mut claimed = [0u8; 32];
    claimed.copy_from_slice(&nld1_bytes[NLD1_HEADER_PREFIX_BYTES..NLD1_HEADER_BYTES]);
    if !ct_eq_32(&computed, &claimed) {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::ProofTampered,
            format!("symbol `{sym_name}` embedded NLD1 payload BLAKE3 mismatch"),
        ));
    }
    Ok(())
}

/// Validates a Fleet Security TCB `.npkg` v3 container against [`FleetAdmissionPolicy`]
/// (`r[FLTTCB-WIRE-01]`) and returns deterministic 4-level BLAKE3 pins.
///
/// Enforces fail-closed:
/// 1. Rejects `.unpkg` (`UNPK\x01\x00\x00\x00`) with [`E_FLEET_UNPKG_REJECTED`].
/// 2. Rejects legacy `.npkg` v1/v2 with [`E_FLEET_LEGACY_VERSION_REJECTED`].
/// 3. Rejects [`DEV_CI_LMS_PUBKEY_BLAKE3`] with [`E_FLEET_DEV_KEY_FORBIDDEN`].
/// 4. Enforces `.npkg` v3 (`NPKG\x03\x00\x00\x00`), Verus-verified header/section/proof-table
///    geometry, zero-padding gaps, `FLAG_FAT_MULTI_ISA` (`x86_64` + `aarch64`), ELF64 `e_machine`
///    parity per fat slice, and 1-to-1 non-empty embedded `NLD1` proof deltas per `(isa, symbol)`.
/// 5. Computes deterministic 4-level BLAKE3 pins (`spec_id`, `contract_id`, `abi_id`, `impl_cert`).
pub fn validate_fleet_bundle_admission(
    npkg_bytes: &[u8],
    lms_pubkey_bytes: Option<&[u8]>,
    policy: &FleetAdmissionPolicy,
) -> Result<FleetBundleAdmissionVerdict, FleetAdmissionError> {
    // 1. Reject `.unpkg` fail-closed.
    if is_unpkg_magic(npkg_bytes) {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::UnpkgRejected,
            "unverified .unpkg container (UNPK\\x01\\x00\\x00\\x00) is forbidden in Fleet Security TCB admission",
        ));
    }

    // 2. Reject legacy `.npkg` v1 / v2 containers fail-closed.
    if npkg_bytes.len() >= 12 {
        let magic = &npkg_bytes[0..8];
        let version = hdr_u32(npkg_bytes, 8)?;
        if (magic == NPKG_MAGIC && version == NPKG_VERSION)
            || (magic == NPKG_MAGIC_V2 && version == NPKG_VERSION_V2)
        {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::LegacyVersionRejected,
                format!(
                    "legacy .npkg v{version} container is retired for Fleet Security TCB; fat .npkg v3 with embedded NLD1 is required"
                ),
            ));
        }
    }

    // 3. Enforce production SP 800-208 LMS/HSS key custody firewall.
    match lms_pubkey_bytes {
        Some(pk_bytes) => {
            if pk_bytes.len() != 56 && pk_bytes.len() != 60 {
                return Err(FleetAdmissionError::new(
                    FleetAdmissionErrorKind::LmsPubkeyRequired,
                    format!(
                        "expected 56-byte LMS or 60-byte HSS root public key, got {} bytes",
                        pk_bytes.len()
                    ),
                ));
            }
            if is_all_zero_lms_pubkey(pk_bytes) {
                return Err(FleetAdmissionError::new(
                    FleetAdmissionErrorKind::InvalidLmsPubkey,
                    "all-zero 56/60-byte LMS/HSS public key is forbidden for Fleet Security TCB admission",
                ));
            }
            if policy.reject_dev_ci_lms_key && is_dev_ci_lms_pubkey(pk_bytes) {
                return Err(FleetAdmissionError::new(
                    FleetAdmissionErrorKind::DevKeyForbidden,
                    "CI dev LMS public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden for Fleet Security TCB admission",
                ));
            }
        }
        None if policy.require_production_lms_pubkey => {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::LmsPubkeyRequired,
                "production SP 800-208 LMS/HSS public key is required by FleetAdmissionPolicy",
            ));
        }
        None => {}
    }

    // 4. Parse & authenticate `.npkg` v3 576-byte header + extension digest.
    let v3_hdr_usize = NPKG_V3_HEADER_SIZE as usize;
    if npkg_bytes.len() < v3_hdr_usize {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!(
                "container length {} B < {v3_hdr_usize} B .npkg v3 header",
                npkg_bytes.len()
            ),
        ));
    }
    let version = hdr_u32(npkg_bytes, 8)?;
    if npkg_bytes[0..8] != NPKG_MAGIC_V3 || version != NPKG_VERSION_V3 {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("expected .npkg v3 magic/version, got version={version}"),
        ));
    }

    let flags = hdr_u32(npkg_bytes, 12)?;
    if (flags & !KNOWN_V3_FLAGS_MASK) != 0 {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::UnknownFlags,
            format!(
                "unknown .npkg v3 header flags bits set: flags=0x{flags:08x} (allowed mask=0x{KNOWN_V3_FLAGS_MASK:08x})"
            ),
        ));
    }
    let has_elf_exec = (flags & FLAG_ELF_EXEC) != 0;
    let has_elf_dyn = (flags & FLAG_ELF_DYN) != 0;
    if has_elf_exec == has_elf_dyn {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "exactly one of FLAG_ELF_EXEC or FLAG_ELF_DYN must be set",
        ));
    }
    let is_fat = (flags & FLAG_FAT_MULTI_ISA) != 0;
    if policy.require_fat_x86_64_and_aarch64 && !is_fat {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::NotFatMultiIsa,
            format!(
                "bundle `{}` must be a fat multi-ISA (x86_64 + aarch64) .npkg v3 container (FLAG_FAT_MULTI_ISA unset)",
                policy.bundle
            ),
        ));
    }
    if (flags & NPKG_FLAG_HAS_PROOF_TABLE) == 0 {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::MissingEmbeddedNld1,
            "missing NPKG_FLAG_HAS_PROOF_TABLE on .npkg v3 container",
        ));
    }

    let spec_id = read_arr_32(npkg_bytes, 16)?;
    let contract_id = read_arr_32(npkg_bytes, 48)?;
    let abi_id = read_arr_32(npkg_bytes, 80)?;
    let artifact_blake3 = read_arr_32(npkg_bytes, 112)?;
    let symtab_off = hdr_u64(npkg_bytes, 144)?;
    let symtab_count = hdr_u32(npkg_bytes, 152)?;
    let symtab_entry_size = hdr_u32(npkg_bytes, 156)?;
    let metadata_off = hdr_u64(npkg_bytes, 160)?;
    let metadata_len = hdr_u64(npkg_bytes, 168)?;
    let payload_off = hdr_u64(npkg_bytes, 176)?;
    let payload_len = hdr_u64(npkg_bytes, 184)?;
    let exec_text_off = hdr_u64(npkg_bytes, 192)?;
    let exec_text_len = hdr_u64(npkg_bytes, 200)?;
    let witness_off = hdr_u64(npkg_bytes, 208)?;
    let witness_len = hdr_u64(npkg_bytes, 216)?;
    let approval_off = hdr_u64(npkg_bytes, 224)?;
    let approval_len = hdr_u64(npkg_bytes, 232)?;
    let total_file_len = hdr_u64(npkg_bytes, 240)?;
    let reserved_zero = hdr_u64(npkg_bytes, 248)?;
    let symtab_blake3 = read_arr_32(npkg_bytes, 256)?;
    let metadata_blake3 = read_arr_32(npkg_bytes, 288)?;
    let payload_blake3 = read_arr_32(npkg_bytes, 320)?;
    let exec_text_blake3 = read_arr_32(npkg_bytes, 352)?;
    let witness_blake3 = read_arr_32(npkg_bytes, 384)?;
    let approval_blake3 = read_arr_32(npkg_bytes, 416)?;
    let ext_hdr_blake3 = read_arr_32(npkg_bytes, 448)?;
    let header_blake3 = read_arr_32(npkg_bytes, 480)?;

    let ext_hdr = read_arr_64(npkg_bytes, NPKG_HEADER_SIZE)?;
    let proof_table_off = hdr_u64(npkg_bytes, 512)?;
    let proof_table_len = hdr_u64(npkg_bytes, 520)?;
    let proof_table_count = hdr_u32(npkg_bytes, 528)?;
    let proof_table_entry_size = hdr_u32(npkg_bytes, 532)?;
    let verification_depth = hdr_u32(npkg_bytes, 536)?;
    let v3_reserved_zero = hdr_u32(npkg_bytes, 540)?;
    let proof_table_blake3 = read_arr_32(npkg_bytes, 544)?;

    if verification_depth != NPKG_V3_DEPTH_SPEC_VERIFIED {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!(
                "expected SPEC_VERIFIED depth ({NPKG_V3_DEPTH_SPEC_VERIFIED}), got {verification_depth}"
            ),
        ));
    }

    let file_len_u64 = u64::try_from(npkg_bytes.len()).map_err(|_| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "file len overflow",
        )
    })?;
    if reserved_zero != 0 || v3_reserved_zero != 0 || total_file_len != file_len_u64 {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "invalid reserved fields or total_file_len mismatch",
        ));
    }
    if ((flags & FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0)
        || ((flags & FLAG_HAS_WITNESS) != 0) != (witness_len > 0)
        || ((flags & FLAG_HAS_APPROVAL) != 0) != (approval_len > 0)
    {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "section flags disagree with section lengths",
        ));
    }

    let mut ext_h = blake3::Hasher::new();
    ext_h.update(NPKG_V3_EXT_HEADER_DIGEST_DOMAIN.as_bytes());
    ext_h.update(&[0u8]);
    ext_h.update(&ext_hdr);
    if !ct_eq_32(ext_h.finalize().as_bytes(), &ext_hdr_blake3) {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::ProofTampered,
            ".npkg v3 extension header BLAKE3 mismatch",
        ));
    }
    if !ct_eq_32(
        blake3::hash(&npkg_bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes(),
        &header_blake3,
    ) {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::ProofTampered,
            ".npkg v3 header BLAKE3 mismatch",
        ));
    }

    if symtab_entry_size as usize != NPKG_SYMTAB_ENTRY_SIZE
        || symtab_count == 0
        || symtab_count > NPKG_MAX_V3_PROOF_ENTRIES
        || payload_off % NPKG_PAGE_SIZE != 0
        || exec_text_off % NPKG_PAGE_SIZE != 0
    {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "invalid symtab geometry or unaligned payload/exec_text section",
        ));
    }

    // 5. Verus-verified `.npkg` v3 outer section layout.
    validate_npkg_v3_section_layout(
        version,
        flags,
        verification_depth,
        file_len_u64,
        symtab_count,
        payload_off,
        payload_len,
        exec_text_off,
        exec_text_len,
        proof_table_off,
        proof_table_len,
        proof_table_count,
        proof_table_entry_size,
    )
    .map_err(|e| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            format!("verus validate_npkg_v3_section_layout failed: {e:?}"),
        )
    })?;

    let symtab_len = u64::from(symtab_count).saturating_mul(u64::from(symtab_entry_size));
    let symtab_slice = checked_slice(npkg_bytes, symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_slice(npkg_bytes, metadata_off, metadata_len, "metadata")?;
    let exec_text_slice = checked_slice(npkg_bytes, exec_text_off, exec_text_len, "exec_text")?;
    let payload_slice = checked_slice(npkg_bytes, payload_off, payload_len, "payload")?;
    let witness_slice = checked_slice(npkg_bytes, witness_off, witness_len, "witness")?;
    let approval_slice = checked_slice(npkg_bytes, approval_off, approval_len, "approval")?;
    let proof_table_slice =
        checked_slice(npkg_bytes, proof_table_off, proof_table_len, "proof_table")?;

    let mut regions = vec![(0usize, v3_hdr_usize, "header_v3")];
    for (off, len, name) in [
        (symtab_off, symtab_len, "symtab"),
        (metadata_off, metadata_len, "metadata"),
        (exec_text_off, exec_text_len, "exec_text"),
        (payload_off, payload_len, "payload"),
        (witness_off, witness_len, "witness"),
        (approval_off, approval_len, "approval"),
        (proof_table_off, proof_table_len, "proof_table"),
    ] {
        if len > 0 {
            let s = usize::try_from(off).map_err(|_| {
                FleetAdmissionError::new(
                    FleetAdmissionErrorKind::InvalidContainer,
                    format!("{name} offset overflow"),
                )
            })?;
            let e = s
                .checked_add(usize::try_from(len).map_err(|_| {
                    FleetAdmissionError::new(
                        FleetAdmissionErrorKind::InvalidContainer,
                        format!("{name} len overflow"),
                    )
                })?)
                .ok_or_else(|| {
                    FleetAdmissionError::new(
                        FleetAdmissionErrorKind::InvalidContainer,
                        format!("{name} end overflow"),
                    )
                })?;
            regions.push((s, e, name));
        }
    }
    verify_zero_gaps(npkg_bytes, &mut regions)?;

    if !ct_eq_32(blake3::hash(symtab_slice).as_bytes(), &symtab_blake3)
        || !ct_eq_32(blake3::hash(metadata_slice).as_bytes(), &metadata_blake3)
        || !ct_eq_32(blake3::hash(exec_text_slice).as_bytes(), &exec_text_blake3)
        || !ct_eq_32(blake3::hash(payload_slice).as_bytes(), &payload_blake3)
        || !ct_eq_32(&artifact_blake3, &payload_blake3)
        || !ct_eq_32(blake3::hash(witness_slice).as_bytes(), &witness_blake3)
        || !ct_eq_32(blake3::hash(approval_slice).as_bytes(), &approval_blake3)
        || !ct_eq_32(
            blake3::hash(proof_table_slice).as_bytes(),
            &proof_table_blake3,
        )
    {
        return Err(FleetAdmissionError::new(
            FleetAdmissionErrorKind::ProofTampered,
            ".npkg v3 section BLAKE3 integrity mismatch",
        ));
    }

    // 6. Verify NFAT directory & ELF64 headers when fat multi-ISA.
    let mut nfat_arches: BTreeSet<TargetArch> = BTreeSet::new();
    let mut present_isas: BTreeSet<IsaProfile> = BTreeSet::new();
    if is_fat {
        let nfat_hdr = parse_nfat_header(payload_slice).map_err(|e| {
            FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("NFAT header invalid: {e:?}"),
            )
        })?;
        let slice_cnt = usize::try_from(nfat_hdr.slice_count).map_err(|_| {
            FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                "NFAT slice_count overflow",
            )
        })?;
        let mut nfat_entries = Vec::with_capacity(slice_cnt);
        let mut nfat_digests = Vec::with_capacity(slice_cnt);
        for idx in 0..slice_cnt {
            let rec =
                parse_nfat_slice_record(payload_slice, idx, nfat_hdr.slice_count).map_err(|e| {
                    FleetAdmissionError::new(
                        FleetAdmissionErrorKind::InvalidContainer,
                        format!("NFAT record[{idx}] invalid: {e:?}"),
                    )
                })?;
            let isa = IsaProfile::from_wire_id(rec.isa_wire_id).ok_or_else(|| {
                FleetAdmissionError::new(
                    FleetAdmissionErrorKind::InvalidContainer,
                    format!("unknown NFAT ISA wire_id {}", rec.isa_wire_id),
                )
            })?;
            let rec_off = NFAT_HEADER_BYTES.saturating_add(idx.saturating_mul(NFAT_RECORD_BYTES));
            let rec_b3 = read_arr_32(payload_slice, rec_off.saturating_add(32))?;
            nfat_entries.push(rec);
            nfat_digests.push((isa, rec_b3));
        }
        verify_nfat_slice_table_and_zero_gaps(
            payload_slice,
            nfat_hdr.dir_end,
            &nfat_entries,
            NFAT_SLICE_ALIGN_8,
            payload_len,
        )
        .map_err(|e| {
            FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("verus NFAT slice table check failed: {e:?}"),
            )
        })?;
        for (rec, (isa, rec_b3)) in nfat_entries.iter().zip(nfat_digests.iter()) {
            let blob = checked_slice(payload_slice, rec.offset, rec.len, "nfat_slice")?;
            if !ct_eq_32(blake3::hash(blob).as_bytes(), rec_b3) {
                return Err(FleetAdmissionError::new(
                    FleetAdmissionErrorKind::ProofTampered,
                    format!("NFAT slice `{}` BLAKE3 mismatch", isa.as_str()),
                ));
            }
            match isa.target_arch() {
                TargetArch::X86_64 => {
                    if !blob.starts_with(&ELF_MAGIC) {
                        return Err(FleetAdmissionError::new(
                            FleetAdmissionErrorKind::InvalidContainer,
                            format!(
                                "NFAT x86_64 slice `{}` missing mandatory ELF64 magic",
                                isa.as_str()
                            ),
                        ));
                    }
                    parse_elf64_header_for_isa(blob, TargetIsa::X86_64).map_err(|e| {
                        FleetAdmissionError::new(
                            FleetAdmissionErrorKind::InvalidContainer,
                            format!("NFAT ELF64 slice `{}` invalid: {e:?}", isa.as_str()),
                        )
                    })?;
                }
                TargetArch::Aarch64 => {
                    if !blob.starts_with(&ELF_MAGIC) {
                        return Err(FleetAdmissionError::new(
                            FleetAdmissionErrorKind::InvalidContainer,
                            format!(
                                "NFAT aarch64 slice `{}` missing mandatory ELF64 magic",
                                isa.as_str()
                            ),
                        ));
                    }
                    parse_elf64_header_for_isa(blob, TargetIsa::Aarch64).map_err(|e| {
                        FleetAdmissionError::new(
                            FleetAdmissionErrorKind::InvalidContainer,
                            format!("NFAT ELF64 slice `{}` invalid: {e:?}", isa.as_str()),
                        )
                    })?;
                }
                TargetArch::Riscv64 => {
                    if !blob.starts_with(&ELF_MAGIC) {
                        return Err(FleetAdmissionError::new(
                            FleetAdmissionErrorKind::InvalidContainer,
                            format!(
                                "NFAT riscv64 slice `{}` missing mandatory ELF64 magic",
                                isa.as_str()
                            ),
                        ));
                    }
                    parse_elf64_header_for_isa(blob, TargetIsa::Riscv64).map_err(|e| {
                        FleetAdmissionError::new(
                            FleetAdmissionErrorKind::InvalidContainer,
                            format!("NFAT ELF64 slice `{}` invalid: {e:?}", isa.as_str()),
                        )
                    })?;
                }
                TargetArch::Wasm32 => {
                    if blob.starts_with(&ELF_MAGIC) {
                        return Err(FleetAdmissionError::new(
                            FleetAdmissionErrorKind::InvalidContainer,
                            "wasm32 NFAT slice must not carry an ELF64 payload",
                        ));
                    }
                }
            }
            nfat_arches.insert(isa.target_arch());
            present_isas.insert(*isa);
        }
    }

    // 7. Parse symtab and verify Verus-checked 1-to-1 `(isa, symbol) -> NLD1` bijection.
    let sym_cnt = usize::try_from(symtab_count).map_err(|_| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::InvalidContainer,
            "symtab_count overflow",
        )
    })?;
    let mut sym_names: Vec<String> = Vec::with_capacity(sym_cnt);
    let mut sym_offsets: Vec<u32> = Vec::with_capacity(sym_cnt);
    let mut sym_sizes: Vec<u32> = Vec::with_capacity(sym_cnt);
    let mut sym_stacks: Vec<u32> = Vec::with_capacity(sym_cnt);
    let mut sym_isa_ids: Vec<u32> = Vec::with_capacity(sym_cnt);
    let mut sym_profiles: Vec<IsaProfile> = Vec::with_capacity(sym_cnt);
    let mut seen_pairs: BTreeSet<(String, IsaProfile)> = BTreeSet::new();
    let mut arches_per_symbol: BTreeMap<String, BTreeSet<TargetArch>> = BTreeMap::new();

    for idx in 0..sym_cnt {
        let base = idx.saturating_mul(NPKG_SYMTAB_ENTRY_SIZE);
        let entry = &symtab_slice[base..base.saturating_add(NPKG_SYMTAB_ENTRY_SIZE)];
        let name = decode_nul_padded(&entry[0..NPKG_SYM_NAME_MAX], "sym.name")?;
        let offset = u32::from_le_bytes([entry[64], entry[65], entry[66], entry[67]]);
        let size = u32::from_le_bytes([entry[68], entry[69], entry[70], entry[71]]);
        let stack_bound = u32::from_le_bytes([entry[72], entry[73], entry[74], entry[75]]);
        let reserved = u32::from_le_bytes([entry[76], entry[77], entry[78], entry[79]]);
        if reserved != 0 || size == 0 {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("symtab[{idx}] `{name}` invalid reserved/size"),
            ));
        }
        validate_npkg_header_geometry(
            file_len_u64,
            NPKG_V3_HEADER_SIZE,
            exec_text_off,
            exec_text_len,
            u64::from(offset),
            u64::from(size),
        )
        .map_err(|_| {
            FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("symtab[{idx}] `{name}` exceeds exec_text"),
            )
        })?;
        let isa_raw = decode_nul_padded(&entry[80..80 + NPKG_SYM_ISA_MAX], "sym.isa")?;
        let profile = IsaProfile::parse_strict(&isa_raw).ok_or_else(|| {
            FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("symtab[{idx}] `{name}` non-canonical ISA `{isa_raw}`"),
            )
        })?;
        match profile {
            IsaProfile::Aarch64Neon => {
                validate_isa_code_slice(
                    TargetIsa::Aarch64,
                    u64::from(offset),
                    u64::from(size),
                    exec_text_len,
                )
                .map_err(|e| {
                    FleetAdmissionError::new(
                        FleetAdmissionErrorKind::InvalidContainer,
                        format!("aarch64 symbol `{name}` misaligned: {e:?}"),
                    )
                })?;
            }
            IsaProfile::Riscv64 => {
                validate_isa_code_slice(
                    TargetIsa::Riscv64,
                    u64::from(offset),
                    u64::from(size),
                    exec_text_len,
                )
                .map_err(|e| {
                    FleetAdmissionError::new(
                        FleetAdmissionErrorKind::InvalidContainer,
                        format!("riscv64 symbol `{name}` misaligned: {e:?}"),
                    )
                })?;
            }
            IsaProfile::X86_64Avx512Vl
            | IsaProfile::X86_64Avx2
            | IsaProfile::X86_64Baseline
            | IsaProfile::Wasm32 => {}
        }
        if !seen_pairs.insert((name.clone(), profile)) {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("duplicate (symbol, isa) pair `{}@{}`", name, profile),
            ));
        }
        present_isas.insert(profile);
        arches_per_symbol
            .entry(name.clone())
            .or_default()
            .insert(profile.target_arch());

        sym_names.push(name);
        sym_offsets.push(offset);
        sym_sizes.push(size);
        sym_stacks.push(stack_bound);
        sym_isa_ids.push(profile.wire_id());
        sym_profiles.push(profile);
    }

    let pt_hdr =
        parse_npkg_v3_proof_table_header(proof_table_slice, symtab_count).map_err(|e| {
            FleetAdmissionError::new(
                FleetAdmissionErrorKind::MissingEmbeddedNld1,
                format!("verus parse_npkg_v3_proof_table_header failed: {e:?}"),
            )
        })?;
    let mut geoms = Vec::with_capacity(sym_cnt);
    let mut raw_proofs = Vec::with_capacity(sym_cnt);
    let hdr_bytes = NPKG_PROOF_TABLE_HEADER_BYTES as usize;
    let ent_bytes = NPKG_PROOF_ENTRY_BYTES as usize;
    for idx in 0..sym_cnt {
        let off = hdr_bytes.saturating_add(idx.saturating_mul(ent_bytes));
        let rec = &proof_table_slice[off..off.saturating_add(ent_bytes)];
        let entry_contract_id = read_arr_32(rec, 32)?;
        let entry_abi_id = read_arr_32(rec, 64)?;
        let entry_artifact_b3 = read_arr_32(rec, 96)?;
        let entry_nld1_b3 = read_arr_32(rec, 128)?;
        let nld1_off = hdr_u64(rec, 160)?;
        let nld1_len = hdr_u64(rec, 168)?;
        let stack_bound_bytes = hdr_u32(rec, 176)?;
        let isa_wire_id = hdr_u32(rec, 180)?;
        let entry_depth = hdr_u32(rec, 184)?;
        let entry_reserved = hdr_u32(rec, 188)?;
        if entry_reserved != 0 {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::InvalidContainer,
                format!("proof_table[{idx}] non-zero reserved field"),
            ));
        }
        let target_root = decode_nul_padded(&rec[192..256], "proof_entry.target_root")?;
        if target_root.trim().is_empty() {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::MissingEmbeddedNld1,
                format!("proof_table[{idx}] empty target_root"),
            ));
        }
        geoms.push(NpkgV3ProofEntryGeom {
            nld1_off,
            nld1_len,
            stack_bound_bytes,
            isa_wire_id,
            verification_depth: entry_depth,
        });
        raw_proofs.push((
            entry_contract_id,
            entry_abi_id,
            entry_artifact_b3,
            entry_nld1_b3,
        ));
    }

    validate_npkg_v3_proof_bijection(
        proof_table_len,
        pt_hdr.dir_end,
        &geoms,
        &sym_stacks,
        &sym_isa_ids,
    )
    .map_err(|e| {
        FleetAdmissionError::new(
            FleetAdmissionErrorKind::MissingEmbeddedNld1,
            format!("verus validate_npkg_v3_proof_bijection failed: {e:?}"),
        )
    })?;
    validate_npkg_v3_proof_table_zero_gaps(proof_table_slice, pt_hdr.dir_end, &geoms).map_err(
        |e| {
            FleetAdmissionError::new(
                FleetAdmissionErrorKind::ProofTampered,
                format!("verus validate_npkg_v3_proof_table_zero_gaps failed: {e:?}"),
            )
        },
    )?;

    for idx in 0..sym_cnt {
        let (entry_contract_id, entry_abi_id, entry_artifact_b3, entry_nld1_b3) = raw_proofs[idx];
        if !ct_eq_32(&entry_contract_id, &contract_id) || !ct_eq_32(&entry_abi_id, &abi_id) {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::ProofTampered,
                format!("proof_table[{idx}] contract_id/abi_id disagrees with container header"),
            ));
        }
        let s_start = sym_offsets[idx] as usize;
        let s_end = s_start.saturating_add(sym_sizes[idx] as usize);
        let sym_rx = &exec_text_slice[s_start..s_end];
        if !ct_eq_32(blake3::hash(sym_rx).as_bytes(), &entry_artifact_b3) {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::ProofTampered,
                format!(
                    "proof_table[{idx}] `{}@{}` artifact_blake3 disagrees with RX bytes",
                    sym_names[idx], sym_profiles[idx]
                ),
            ));
        }
        let nld1_slice = checked_slice(
            proof_table_slice,
            geoms[idx].nld1_off,
            geoms[idx].nld1_len,
            "nld1_blob",
        )?;
        if !ct_eq_32(blake3::hash(nld1_slice).as_bytes(), &entry_nld1_b3) {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::ProofTampered,
                format!(
                    "proof_table[{idx}] `{}@{}` nld1_blake3 mismatch",
                    sym_names[idx], sym_profiles[idx]
                ),
            ));
        }
        validate_embedded_nld1(&sym_names[idx], nld1_slice)?;
        if policy.forbid_tautology_proofs {
            if let Some(reason) = detect_tautology_nld1_reason(nld1_slice) {
                return Err(FleetAdmissionError::new(
                    FleetAdmissionErrorKind::TautologyProofForbidden,
                    format!(
                        "proof_table[{idx}] `{}@{}` rejected by anti-tautology guard: {reason}",
                        sym_names[idx], sym_profiles[idx]
                    ),
                ));
            }
        }
    }

    // 8. Enforce fat `x86_64` + `aarch64` arch symmetry & required symbol coverage.
    if policy.require_fat_x86_64_and_aarch64 {
        for req_arch in FLEET_REQUIRED_ISAS {
            if !nfat_arches.contains(&req_arch) {
                return Err(FleetAdmissionError::new(
                    FleetAdmissionErrorKind::MissingRequiredIsa,
                    format!(
                        "bundle `{}` missing required NFAT slice for `{req_arch}`",
                        policy.bundle
                    ),
                ));
            }
        }
        for (sym_name, arches) in &arches_per_symbol {
            for req_arch in FLEET_REQUIRED_ISAS {
                if !arches.contains(&req_arch) {
                    return Err(FleetAdmissionError::new(
                        FleetAdmissionErrorKind::MissingRequiredIsa,
                        format!(
                            "symbol `{sym_name}` missing required `{req_arch}` slice/proof (zero cross-ISA credit transfer)"
                        ),
                    ));
                }
            }
        }
    }

    for req_sym in &policy.required_symbols {
        let Some(arches) = arches_per_symbol.get(req_sym) else {
            return Err(FleetAdmissionError::new(
                FleetAdmissionErrorKind::SymbolCoverageIncomplete,
                format!(
                    "required symbol `{req_sym}` absent from bundle `{}`",
                    policy.bundle
                ),
            ));
        };
        if policy.require_fat_x86_64_and_aarch64 {
            for req_arch in FLEET_REQUIRED_ISAS {
                if !arches.contains(&req_arch) {
                    return Err(FleetAdmissionError::new(
                        FleetAdmissionErrorKind::MissingRequiredIsa,
                        format!(
                            "required symbol `{req_sym}` missing `{req_arch}` slice in bundle `{}`",
                            policy.bundle
                        ),
                    ));
                }
            }
        }
    }

    // 9. Compute deterministic 4-level BLAKE3 pins (`spec_id`, `contract_id`, `abi_id`, `impl_cert`).
    let impl_cert = compute_fleet_impl_cert(
        &spec_id,
        &contract_id,
        &abi_id,
        &artifact_blake3,
        &exec_text_blake3,
        &proof_table_blake3,
    );
    let pins = FleetFourLevelPins {
        spec_id,
        contract_id,
        abi_id,
        impl_cert,
    };

    Ok(FleetBundleAdmissionVerdict {
        bundle: policy.bundle,
        pins,
        npkg_blake3: *blake3::hash(npkg_bytes).as_bytes(),
        header_blake3,
        artifact_blake3,
        exec_text_blake3,
        proof_table_blake3,
        present_isas: present_isas.into_iter().collect(),
        symbol_count: sym_cnt,
        unique_symbol_names: arches_per_symbol.into_keys().collect(),
        nld1_entry_count: sym_cnt,
        structural_policy_passed: true,
        live_cic_replay_required: true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf::ElfKind;
    use crate::format::{pack_npkg, NpkgMetadata, NpkgMetadataSymbol, PackInputs};
    use crate::isa::{ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64};
    use crate::unpkg::pack_unpkg;
    use crate::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};

    fn minimal_elf64(e_machine: u16, code: &[u8]) -> Vec<u8> {
        let text_off = 4096usize;
        let mut elf = vec![0u8; text_off + code.len()];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = 2;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[24..32].copy_from_slice(&4096u64.to_le_bytes()); // e_entry
        elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        elf[52..54].copy_from_slice(&64u16.to_le_bytes());
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf[56..58].copy_from_slice(&2u16.to_le_bytes());

        let p0 = 64usize;
        elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
        elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
        elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
        elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
        elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

        let p1 = 120usize;
        let clen = code.len() as u64;
        elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
        elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
        elf[p1 + 8..p1 + 16].copy_from_slice(&4096u64.to_le_bytes());
        elf[p1 + 16..p1 + 24].copy_from_slice(&4096u64.to_le_bytes());
        elf[p1 + 24..p1 + 32].copy_from_slice(&4096u64.to_le_bytes());
        elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
        elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
        elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

        elf[text_off..text_off + code.len()].copy_from_slice(code);
        elf
    }

    fn minimal_valid_nld1(seed: u8) -> Vec<u8> {
        // Structurally valid 1-decl non-tautology NLD1 delta (`theorem SampleThm : SampleProp := SampleProof`).
        let mut payload = Vec::new();
        for s in ["SampleThm", "SampleProp", "SampleProof"] {
            payload.push(s.len() as u8);
            payload.extend_from_slice(s.as_bytes());
        }
        // 3 names (1-based): 1=SampleThm, 2=SampleProp, 3=SampleProof
        for str_idx in 0u8..3u8 {
            payload.push(1); // NAME_TAG_STR
            payload.push(0); // parent=0
            payload.push(str_idx);
        }
        // 0 levels
        // 2 exprs: 0=Const(2, []), 1=Const(3, [])
        payload.extend_from_slice(&[2, 2, 0]);
        payload.extend_from_slice(&[2, 3, 0]);
        // 1 decl: Thm(name=1, lps=[], type_expr=0, value_expr=1)
        payload.extend_from_slice(&[2, 1, 0, 0, 1]);

        let mut wire = vec![0u8; NLD1_HEADER_BYTES];
        wire[0..4].copy_from_slice(b"NLD1");
        wire[4..6].copy_from_slice(&1u16.to_le_bytes());
        wire[8..40].copy_from_slice(&[seed; 32]);
        wire[40..44].copy_from_slice(&1u32.to_le_bytes()); // base_decl_count
        wire[44..48].copy_from_slice(&1u32.to_le_bytes()); // delta_decl_count
        wire[48..52].copy_from_slice(&3u32.to_le_bytes()); // string_table_len
        wire[52..56].copy_from_slice(&3u32.to_le_bytes()); // name_table_len
        wire[56..60].copy_from_slice(&0u32.to_le_bytes()); // level_table_len
        wire[60..64].copy_from_slice(&2u32.to_le_bytes()); // expr_table_len
        wire.extend_from_slice(&payload);

        let mut h = blake3::Hasher::new();
        h.update(b"noble-lean-delta-export/v1\0");
        h.update(&wire[0..NLD1_HEADER_PREFIX_BYTES]);
        h.update(&wire[NLD1_HEADER_BYTES..]);
        wire[NLD1_HEADER_PREFIX_BYTES..NLD1_HEADER_BYTES].copy_from_slice(h.finalize().as_bytes());
        wire
    }

    fn build_sample_fat_v3() -> Vec<u8> {
        let x86_code = [0x90u8, 0x90, 0x90, 0xC3];
        let a64_code = [0xC0u8, 0x03, 0x5F, 0xD6]; // ret
        let x86_elf = minimal_elf64(ELF_MACHINE_X86_64, &x86_code);
        let a64_elf = minimal_elf64(ELF_MACHINE_AARCH64, &a64_code);
        let nfat = build_fat_nfat_payload(&[
            (IsaProfile::X86_64Avx2, &x86_elf),
            (IsaProfile::Aarch64Neon, &a64_elf),
        ])
        .expect("build nfat");

        let mut exec_text = Vec::new();
        exec_text.extend_from_slice(&x86_code);
        exec_text.extend_from_slice(&a64_code);
        let nld1_x = minimal_valid_nld1(0x11);
        let nld1_a = minimal_valid_nld1(0x22);
        let spec_id = compute_fleet_bundle_spec_id(
            FleetBundleId::StorageCafsTcb,
            &[("os_bao_stream_exec", [0xAA; 32])],
        );
        let contract_id = compute_fleet_bundle_contract_id(FleetBundleId::StorageCafsTcb);
        let abi_id = compute_fleet_bundle_abi_id(FleetBundleId::StorageCafsTcb);
        let syms = [
            PackV3SymbolInput {
                name: "os_bao_stream_exec",
                exec_offset: 0,
                size_bytes: 4,
                stack_bound_bytes: 64,
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: [0xAA; 32],
                target_root: "FleetTcb.x64.os_bao_stream_exec",
                nld1_bytes: &nld1_x,
            },
            PackV3SymbolInput {
                name: "os_bao_stream_exec",
                exec_offset: 4,
                size_bytes: 4,
                stack_bound_bytes: 64,
                isa_profile: IsaProfile::Aarch64Neon,
                spec_id: [0xAA; 32],
                target_root: "FleetTcb.a64.os_bao_stream_exec",
                nld1_bytes: &nld1_a,
            },
        ];
        let (bytes, _) = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: true,
            elf_kind: ElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: b"{\"bundle\":\"fleet-storage-sqlite-tcb\"}",
            exec_text_bytes: &exec_text,
            payload_bytes: &nfat,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("pack fat v3");
        bytes
    }

    #[test]
    fn fleet_catalog_covers_all_four_bundles_and_fits_nptb_target_roots() {
        assert_eq!(FleetBundleId::ALL.len(), 4);
        assert_eq!(FLEET_TCB_KERNELS.len(), 33);
        let mut seen_syms = BTreeSet::new();
        let mut seen_paths = BTreeSet::new();
        for k in FLEET_TCB_KERNELS {
            assert!(seen_syms.insert(k.symbol), "duplicate symbol {}", k.symbol);
            assert!(
                seen_paths.insert(k.nssa_rel_path),
                "duplicate path {}",
                k.nssa_rel_path
            );
            assert_eq!(k.required_isas, [TargetArch::X86_64, TargetArch::Aarch64]);
            assert!(!k.consumer_repos.is_empty());
            for isa in [IsaProfile::X86_64Avx2, IsaProfile::Aarch64Neon] {
                let root = k.lean_target_root(isa);
                assert!(
                    root.len() < 64,
                    "target_root `{root}` exceeds 63-byte NPTB limit"
                );
            }
        }
        assert_eq!(
            fleet_kernels_for_bundle(FleetBundleId::CryptoPqcTcb).len(),
            20
        );
        assert_eq!(
            fleet_kernels_for_bundle(FleetBundleId::GatekeeperCompositorTcb).len(),
            5
        );
        assert_eq!(
            fleet_kernels_for_bundle(FleetBundleId::StorageCafsTcb).len(),
            3
        );
        assert_eq!(
            fleet_kernels_for_bundle(FleetBundleId::DecisionAntiLockoutTcb).len(),
            5
        );
    }

    #[test]
    fn fleet_admission_policy_accepts_fat_v3_and_rejects_all_negative_controls() {
        let prod_pk = [0x42u8; 56];
        let fat_v3 = build_sample_fat_v3();
        let policy = FleetAdmissionPolicy::production(FleetBundleId::StorageCafsTcb)
            .with_required_symbols(["os_bao_stream_exec"]);

        // 1. Valid fat x86_64 + aarch64 v3 passes & computes deterministic 4-level pins.
        let v1 = validate_fleet_bundle_admission(&fat_v3, Some(&prod_pk), &policy)
            .expect("valid fat v3 must pass fleet policy");
        let v2 = validate_fleet_bundle_admission(&fat_v3, Some(&prod_pk), &policy)
            .expect("deterministic replay");
        assert_eq!(v1, v2);
        assert!(v1.structural_policy_passed());
        assert!(v1.live_cic_replay_required());
        assert_eq!(v1.symbol_count(), 2);
        assert_eq!(v1.nld1_entry_count(), 2);
        assert_eq!(
            v1.unique_symbol_names(),
            &["os_bao_stream_exec".to_string()]
        );

        // 2. `.unpkg` rejected fail-closed.
        let x86_elf = minimal_elf64(ELF_MACHINE_X86_64, &[0xC3; 16]);
        let meta = NpkgMetadata {
            schema: "npkg-metadata/v1".to_string(),
            package_name: "demo.so".to_string(),
            git_commit: None,
            verification_tier: "AUTHENTICATED_BYTES".to_string(),
            evidence_scope: None,
            semantic_admission: Some(false),
            isa_required: "x86_64-baseline".to_string(),
            spec_id: "aa".repeat(32),
            contract_id: "bb".repeat(32),
            abi_id: "cc".repeat(32),
            text_vaddr: Some(4096),
            max_stack_bound_bytes: Some(32),
            symbols: vec![NpkgMetadataSymbol {
                name: "os_bao_stream_exec".to_string(),
                vaddr: Some(4096),
                exec_offset: None,
                size_bytes: 16,
                stack_bound_bytes: 32,
                isa_required: "x86_64-baseline".to_string(),
                artifact_blake3: None,
                nssa_source: None,
                lean_proof: None,
                lean_def: None,
                verification_tier: None,
                evidence_scope: None,
                semantic_admission: Some(false),
            }],
            isa_slices: Vec::new(),
            recipe_provenance: None,
        };
        let unpkg = pack_unpkg(PackInputs {
            elf_bytes: &x86_elf,
            metadata: meta.clone(),
            witness_bytes: None,
            approval_bytes: None,
        })
        .expect("pack unpkg");
        let unpkg_err = validate_fleet_bundle_admission(unpkg.as_bytes(), Some(&prod_pk), &policy)
            .expect_err(".unpkg must be rejected");
        assert_eq!(unpkg_err.code, E_FLEET_UNPKG_REJECTED);

        // 3. Legacy v1 rejected fail-closed.
        let (v1_pkg, _) = pack_npkg(PackInputs {
            elf_bytes: &x86_elf,
            metadata: meta,
            witness_bytes: None,
            approval_bytes: None,
        })
        .expect("pack v1");
        let v1_err = validate_fleet_bundle_admission(&v1_pkg, Some(&prod_pk), &policy)
            .expect_err("legacy v1 must be rejected");
        assert_eq!(v1_err.code, E_FLEET_LEGACY_VERSION_REJECTED);

        // 4. Single-ISA (non-fat) `.npkg` v3 rejected fail-closed.
        let nld1 = minimal_valid_nld1(0x33);
        let single_syms = [PackV3SymbolInput {
            name: "os_bao_stream_exec",
            exec_offset: 0,
            size_bytes: 16,
            stack_bound_bytes: 32,
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id: [0xAA; 32],
            target_root: "FleetTcb.x64.os_bao_stream_exec",
            nld1_bytes: &nld1,
        }];
        let (single_v3, _) = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: false,
            elf_kind: ElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &[0xC3; 16],
            payload_bytes: &x86_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &single_syms,
        })
        .expect("pack single v3");
        let single_err = validate_fleet_bundle_admission(&single_v3, Some(&prod_pk), &policy)
            .expect_err("single-ISA bundle must be rejected by FleetAdmissionPolicy");
        assert_eq!(single_err.code, E_FLEET_NOT_FAT_MULTI_ISA);

        // 5. Missing production LMS pubkey rejected fail-closed.
        let nokey_err = validate_fleet_bundle_admission(&fat_v3, None, &policy)
            .expect_err("missing LMS pubkey must be rejected");
        assert_eq!(nokey_err.code, E_FLEET_LMS_PUBKEY_REQUIRED);

        // 6. 1-byte code tamper rejected fail-closed.
        let exec_off = hdr_u64(&fat_v3, 192).expect("exec_off") as usize;
        let mut tampered_code = fat_v3.clone();
        tampered_code[exec_off] ^= 0x01;
        let code_err = validate_fleet_bundle_admission(&tampered_code, Some(&prod_pk), &policy)
            .expect_err("1-byte code tamper must be rejected");
        assert_eq!(code_err.code, E_FLEET_PROOF_TAMPERED);

        // 7. 1-byte NLD1 proof tamper rejected fail-closed.
        let mut tampered_nld1 = fat_v3.clone();
        let last = tampered_nld1.len() - 1;
        tampered_nld1[last] ^= 0x01;
        let nld1_err = validate_fleet_bundle_admission(&tampered_nld1, Some(&prod_pk), &policy)
            .expect_err("1-byte NLD1 tamper must be rejected");
        assert_eq!(nld1_err.code, E_FLEET_PROOF_TAMPERED);
    }

    #[test]
    fn fleet_admission_rejects_all_zero_56_and_60_byte_lms_pubkeys() {
        let fat_v3 = build_sample_fat_v3();
        let policy = FleetAdmissionPolicy::production(FleetBundleId::StorageCafsTcb)
            .with_required_symbols(["os_bao_stream_exec"]);

        // 56-byte all-zero LMS public key -> E_FLEET_INVALID_LMS_PUBKEY
        let zero_lms = [0u8; 56];
        let err56 = validate_fleet_bundle_admission(&fat_v3, Some(&zero_lms), &policy)
            .expect_err("all-zero 56-byte LMS pubkey must fail closed");
        assert_eq!(err56.kind, FleetAdmissionErrorKind::InvalidLmsPubkey);
        assert_eq!(err56.code, E_FLEET_INVALID_LMS_PUBKEY);

        // 60-byte all-zero HSS root public key -> E_FLEET_INVALID_LMS_PUBKEY
        let zero_hss = [0u8; 60];
        let err60 = validate_fleet_bundle_admission(&fat_v3, Some(&zero_hss), &policy)
            .expect_err("all-zero 60-byte HSS pubkey must fail closed");
        assert_eq!(err60.kind, FleetAdmissionErrorKind::InvalidLmsPubkey);
        assert_eq!(err60.code, E_FLEET_INVALID_LMS_PUBKEY);

        // 60-byte HSS root with non-zero level count L=2 but all-zero top LMS pubkey -> E_FLEET_INVALID_LMS_PUBKEY
        let mut zero_top_hss = [0u8; 60];
        zero_top_hss[0..4].copy_from_slice(&2u32.to_be_bytes());
        let err60_top = validate_fleet_bundle_admission(&fat_v3, Some(&zero_top_hss), &policy)
            .expect_err("60-byte HSS with all-zero top LMS pubkey must fail closed");
        assert_eq!(err60_top.kind, FleetAdmissionErrorKind::InvalidLmsPubkey);
        assert_eq!(err60_top.code, E_FLEET_INVALID_LMS_PUBKEY);
    }

    #[test]
    fn fleet_admission_rejects_unknown_high_flags_bit_31() {
        let prod_pk = [0x42u8; 56];
        let mut fat_v3 = build_sample_fat_v3();
        let policy = FleetAdmissionPolicy::production(FleetBundleId::StorageCafsTcb)
            .with_required_symbols(["os_bao_stream_exec"]);

        let old_flags = hdr_u32(&fat_v3, 12).expect("flags");
        let bad_flags = old_flags | (1u32 << 31);
        fat_v3[12..16].copy_from_slice(&bad_flags.to_le_bytes());
        // Recompute header_blake3 so the failure is specifically E_FLEET_UNKNOWN_FLAGS.
        let hdr_b3 = *blake3::hash(&fat_v3[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        fat_v3[480..512].copy_from_slice(&hdr_b3);

        let err = validate_fleet_bundle_admission(&fat_v3, Some(&prod_pk), &policy)
            .expect_err("unknown flag bit 31 must fail closed");
        assert_eq!(err.kind, FleetAdmissionErrorKind::UnknownFlags);
        assert_eq!(err.code, E_FLEET_UNKNOWN_FLAGS);
    }

    #[test]
    fn fleet_admission_unconditionally_rejects_non_elf_nfat_slice() {
        let prod_pk = [0x42u8; 56];
        let x86_code = [0x90u8, 0x90, 0x90, 0xC3];
        let a64_code = [0xC0u8, 0x03, 0x5F, 0xD6];
        let x86_elf = minimal_elf64(ELF_MACHINE_X86_64, &x86_code);
        let non_elf_arm_slice = b"NOT_AN_ELF64_PAYLOAD_AT_ALL_0123456789ABCDEF";
        let nfat = build_fat_nfat_payload(&[
            (IsaProfile::X86_64Avx2, &x86_elf),
            (IsaProfile::Aarch64Neon, non_elf_arm_slice),
        ])
        .expect("build nfat with non-ELF aarch64 slice");

        let mut exec_text = Vec::new();
        exec_text.extend_from_slice(&x86_code);
        exec_text.extend_from_slice(&a64_code);
        let nld1_x = minimal_valid_nld1(0x41);
        let nld1_a = minimal_valid_nld1(0x42);
        let syms = [
            PackV3SymbolInput {
                name: "os_bao_stream_exec",
                exec_offset: 0,
                size_bytes: 4,
                stack_bound_bytes: 64,
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: [0xAA; 32],
                target_root: "FleetTcb.x64.os_bao_stream_exec",
                nld1_bytes: &nld1_x,
            },
            PackV3SymbolInput {
                name: "os_bao_stream_exec",
                exec_offset: 4,
                size_bytes: 4,
                stack_bound_bytes: 64,
                isa_profile: IsaProfile::Aarch64Neon,
                spec_id: [0xAA; 32],
                target_root: "FleetTcb.a64.os_bao_stream_exec",
                nld1_bytes: &nld1_a,
            },
        ];
        let (bad_v3, _) = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: true,
            elf_kind: ElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: compute_fleet_bundle_contract_id(FleetBundleId::StorageCafsTcb),
            abi_id: compute_fleet_bundle_abi_id(FleetBundleId::StorageCafsTcb),
            metadata_bytes: b"{\"bundle\":\"fleet-storage-sqlite-tcb\"}",
            exec_text_bytes: &exec_text,
            payload_bytes: &nfat,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("pack fat v3 with non-ELF NFAT slice");

        let policy = FleetAdmissionPolicy::production(FleetBundleId::StorageCafsTcb)
            .with_required_symbols(["os_bao_stream_exec"]);
        let err = validate_fleet_bundle_admission(&bad_v3, Some(&prod_pk), &policy)
            .expect_err("non-ELF aarch64 NFAT slice must fail closed unconditionally");
        assert_eq!(err.kind, FleetAdmissionErrorKind::InvalidContainer);
        assert_eq!(err.code, E_FLEET_INVALID_CONTAINER);
        assert!(
            err.message.contains("missing mandatory ELF64 magic"),
            "unexpected error message: {}",
            err.message
        );
    }

    #[test]
    fn decision_antilockout_abi_id_binds_store_world_4arg_scalar_2arg_and_scalar_6arg_abis() {
        let got = compute_fleet_bundle_abi_id(FleetBundleId::DecisionAntiLockoutTcb);
        let mut expected_h = blake3::Hasher::new();
        expected_h.update(FLEET_ABI_ID_DOMAIN.as_bytes());
        expected_h.update(&[0u8]);
        expected_h.update(FleetBundleId::DecisionAntiLockoutTcb.as_str().as_bytes());
        expected_h.update(&[0u8]);
        expected_h.update(b"store_world_4arg_buf_buf_i64_i64_to_i64:");
        expected_h.update(b"onixos_rescue_guard,aspen_quorum_auth,mantle_seal_verify");
        expected_h.update(&[0u8]);
        expected_h.update(b"scalar_2arg_i64_i64_to_i64:");
        expected_h.update(b"onix_mesh_drop_transition");
        expected_h.update(&[0u8]);
        expected_h.update(b"scalar_6arg_u64x6_to_i64:");
        expected_h.update(b"rising_tide_promotion_gate");
        expected_h.update(&[0u8]);
        for arch in FLEET_REQUIRED_ISAS {
            expected_h.update(arch.as_str().as_bytes());
            expected_h.update(&[0u8]);
        }
        assert_eq!(got, *expected_h.finalize().as_bytes());

        // Must differ from a stale 4-arg-only ABI binding for DecisionAntiLockoutTcb.
        let mut stale_h = blake3::Hasher::new();
        stale_h.update(FLEET_ABI_ID_DOMAIN.as_bytes());
        stale_h.update(&[0u8]);
        stale_h.update(FleetBundleId::DecisionAntiLockoutTcb.as_str().as_bytes());
        stale_h.update(&[0u8]);
        stale_h.update(b"store_world_4arg_buf_buf_i64_i64_to_i64");
        stale_h.update(&[0u8]);
        for arch in FLEET_REQUIRED_ISAS {
            stale_h.update(arch.as_str().as_bytes());
            stale_h.update(&[0u8]);
        }
        assert_ne!(got, *stale_h.finalize().as_bytes());

        // Must also differ from a stale pre-rising-tide (4-arg + 2-arg only) ABI binding.
        let mut pre_rt_h = blake3::Hasher::new();
        pre_rt_h.update(FLEET_ABI_ID_DOMAIN.as_bytes());
        pre_rt_h.update(&[0u8]);
        pre_rt_h.update(FleetBundleId::DecisionAntiLockoutTcb.as_str().as_bytes());
        pre_rt_h.update(&[0u8]);
        pre_rt_h.update(b"store_world_4arg_buf_buf_i64_i64_to_i64:");
        pre_rt_h.update(b"onixos_rescue_guard,aspen_quorum_auth,mantle_seal_verify");
        pre_rt_h.update(&[0u8]);
        pre_rt_h.update(b"scalar_2arg_i64_i64_to_i64:");
        pre_rt_h.update(b"onix_mesh_drop_transition");
        pre_rt_h.update(&[0u8]);
        for arch in FLEET_REQUIRED_ISAS {
            pre_rt_h.update(arch.as_str().as_bytes());
            pre_rt_h.update(&[0u8]);
        }
        assert_ne!(got, *pre_rt_h.finalize().as_bytes());

        // All 4 fleet bundles must have pairwise distinct abi_ids.
        let all_ids: BTreeSet<[u8; 32]> = FleetBundleId::ALL
            .iter()
            .map(|&b| compute_fleet_bundle_abi_id(b))
            .collect();
        assert_eq!(all_ids.len(), FleetBundleId::ALL.len());
    }

    fn build_tautology_nld1_wire(base_name: &str, thm_name: &str) -> Vec<u8> {
        let mut payload = Vec::new();
        // 4 strings: base_name, "P", "h", thm_name
        for s in [base_name, "P", "h", thm_name] {
            payload.push(s.len() as u8);
            payload.extend_from_slice(s.as_bytes());
        }
        // 4 names (1-based): 1=base_name, 2="P", 3="h", 4=thm_name
        for str_idx in 0u8..4u8 {
            payload.push(1); // NAME_TAG_STR
            payload.push(0); // parent=0
            payload.push(str_idx);
        }
        // 0 levels
        // 6 exprs:
        //   0: Sort(0)
        //   1: BVar(0)
        //   2: BVar(1)
        //   3: ForallE(name=3, bi=0, ty=1, body=2)
        //   4: ForallE(name=2, bi=0, ty=0, body=3)   <-- ∀ P : Prop, P → P
        //   5: Const(name=1, us=[])
        payload.extend_from_slice(&[1, 0]); // Sort(0)
        payload.extend_from_slice(&[0, 0]); // BVar(0)
        payload.extend_from_slice(&[0, 1]); // BVar(1)
        payload.extend_from_slice(&[5, 3, 0, 1, 2]); // ForallE(h : P -> P)
        payload.extend_from_slice(&[5, 2, 0, 0, 3]); // ForallE(P : Prop, P -> P)
        payload.extend_from_slice(&[2, 1, 0]); // Const(base_name, [])
                                               // 1 decl: Thm(name=4, lps=[], type_expr=4, value_expr=5)
        payload.extend_from_slice(&[2, 4, 0, 4, 5]);

        let mut wire = vec![0u8; NLD1_HEADER_BYTES];
        wire[0..4].copy_from_slice(b"NLD1");
        wire[4..6].copy_from_slice(&1u16.to_le_bytes());
        wire[8..40].copy_from_slice(&[0x55; 32]);
        wire[40..44].copy_from_slice(&1u32.to_le_bytes()); // base_decl_count
        wire[44..48].copy_from_slice(&1u32.to_le_bytes()); // delta_decl_count
        wire[48..52].copy_from_slice(&4u32.to_le_bytes()); // string_table_len
        wire[52..56].copy_from_slice(&4u32.to_le_bytes()); // name_table_len
        wire[56..60].copy_from_slice(&0u32.to_le_bytes()); // level_table_len
        wire[60..64].copy_from_slice(&6u32.to_le_bytes()); // expr_table_len
        wire.extend_from_slice(&payload);

        let mut h = blake3::Hasher::new();
        h.update(b"noble-lean-delta-export/v1\0");
        h.update(&wire[0..NLD1_HEADER_PREFIX_BYTES]);
        h.update(&wire[NLD1_HEADER_BYTES..]);
        wire[NLD1_HEADER_PREFIX_BYTES..NLD1_HEADER_BYTES].copy_from_slice(h.finalize().as_bytes());
        wire
    }

    /// Builds a valid 2-decl NLD1 delta (`def HelperBase : ∀ P : Prop, P → P := λ P h => h`
    /// followed by `theorem RenamedFake : ∀ P : Prop, P → P := HelperBase`) using fresh names
    /// outside `BANNED_TAUTOLOGY_BASE_NAMES` to verify multi-decl tautology scanning!
    fn build_two_decl_tautology_nld1_wire(helper_name: &str, thm_name: &str) -> Vec<u8> {
        let mut payload = Vec::new();
        // 4 strings: helper_name, "P", "h", thm_name
        for s in [helper_name, "P", "h", thm_name] {
            payload.push(s.len() as u8);
            payload.extend_from_slice(s.as_bytes());
        }
        // 4 names (1-based): 1=helper_name, 2="P", 3="h", 4=thm_name
        for str_idx in 0u8..4u8 {
            payload.push(1); // NAME_TAG_STR
            payload.push(0); // parent=0
            payload.push(str_idx);
        }
        // 0 levels
        // 8 exprs:
        //   0: Sort(0)
        //   1: BVar(0)
        //   2: BVar(1)
        //   3: ForallE(name=3, bi=0, ty=1, body=2)
        //   4: ForallE(name=2, bi=0, ty=0, body=3)   <-- ∀ P : Prop, P → P
        //   5: Lam(name=3, bi=0, ty=1, body=1)       <-- λ h : P => h
        //   6: Lam(name=2, bi=0, ty=0, body=5)       <-- λ P : Prop, λ h : P => h
        //   7: Const(name=1, us=[])                  <-- HelperBase
        payload.extend_from_slice(&[1, 0]); // Sort(0)
        payload.extend_from_slice(&[0, 0]); // BVar(0)
        payload.extend_from_slice(&[0, 1]); // BVar(1)
        payload.extend_from_slice(&[5, 3, 0, 1, 2]); // ForallE(h : P -> P)
        payload.extend_from_slice(&[5, 2, 0, 0, 3]); // ForallE(P : Prop, P -> P)
        payload.extend_from_slice(&[4, 3, 0, 1, 1]); // Lam(h : P => h)
        payload.extend_from_slice(&[4, 2, 0, 0, 5]); // Lam(P : Prop, h => h)
        payload.extend_from_slice(&[2, 1, 0]); // Const(helper_name, [])
                                               // Decl 0: Def(name=1, lps=[], type_expr=4, value_expr=6, hint=Regular(1))
        payload.extend_from_slice(&[1, 1, 0, 4, 6, 2, 1]);
        // Decl 1: Thm(name=4, lps=[], type_expr=4, value_expr=7)
        payload.extend_from_slice(&[2, 4, 0, 4, 7]);

        let mut wire = vec![0u8; NLD1_HEADER_BYTES];
        wire[0..4].copy_from_slice(b"NLD1");
        wire[4..6].copy_from_slice(&1u16.to_le_bytes());
        wire[8..40].copy_from_slice(&[0x66; 32]);
        wire[40..44].copy_from_slice(&1u32.to_le_bytes()); // base_decl_count
        wire[44..48].copy_from_slice(&2u32.to_le_bytes()); // delta_decl_count = 2
        wire[48..52].copy_from_slice(&4u32.to_le_bytes()); // string_table_len
        wire[52..56].copy_from_slice(&4u32.to_le_bytes()); // name_table_len
        wire[56..60].copy_from_slice(&0u32.to_le_bytes()); // level_table_len
        wire[60..64].copy_from_slice(&8u32.to_le_bytes()); // expr_table_len
        wire.extend_from_slice(&payload);

        let mut h = blake3::Hasher::new();
        h.update(b"noble-lean-delta-export/v1\0");
        h.update(&wire[0..NLD1_HEADER_PREFIX_BYTES]);
        h.update(&wire[NLD1_HEADER_BYTES..]);
        wire[NLD1_HEADER_PREFIX_BYTES..NLD1_HEADER_BYTES].copy_from_slice(h.finalize().as_bytes());
        wire
    }

    #[test]
    fn honest_provenance_tiers_and_anti_tautology_guard() {
        for sym in [
            "noble_adler32",
            "os_bao_stream_exec",
            "os_merkle_cafs_exec",
            "os_blake3_auth_exec",
            "agent_eval_admit",
            "mcp_egress_filter",
        ] {
            let spec = find_fleet_kernel_by_symbol(sym).expect("catalog entry");
            assert_eq!(
                spec.unbound_tier,
                ProofProvenanceTier::Unproved,
                "unproved kernel `{sym}` must be tagged ProofProvenanceTier::Unproved"
            );
        }
        for sym in [
            "onixos_rescue_guard",
            "aspen_quorum_auth",
            "mantle_seal_verify",
            "onix_mesh_drop_transition",
            "rising_tide_promotion_gate",
            "rfc8439_aead_exec",
            "blake3_streaming_tree_exec",
            "mldsa87_acvp_codec_exec",
            "mlkem1024_acvp_codec_exec",
        ] {
            let spec = find_fleet_kernel_by_symbol(sym).expect("catalog entry");
            assert_eq!(
                spec.unbound_tier,
                ProofProvenanceTier::ModelOnlyUnlinked,
                "model-only kernel `{sym}` must be tagged ProofProvenanceTier::ModelOnlyUnlinked"
            );
        }

        // Banned placeholder names (including NobleFleetMantleBase) AND renamed structural
        // `∀ P : Prop, P → P` tautologies rejected!
        for (base_name, thm_name) in [
            ("NobleBaseId", "FakeVerified"),
            ("NobleFleetMantleBase", "FakeMantle"),
            (
                "RisingTideGateStructuralBase",
                "promotion_gate_admitted_sound",
            ),
            ("RenamedSneakyBase", "SomeDisguisedTheorem"),
        ] {
            let nld1 = build_tautology_nld1_wire(base_name, thm_name);
            assert!(
                detect_tautology_nld1_reason(&nld1).is_some(),
                "tautology with base `{base_name}` must be detected"
            );
            let err = assert_non_tautology_for_tier(
                "rfc8439_ct_verify_exec",
                IsaProfile::X86_64Avx2,
                &nld1,
                ProofProvenanceTier::MachineByteCodeBound,
                None,
            )
            .expect_err("tautology cannot be tagged MachineByteCodeBound");
            assert_eq!(err.kind, FleetAdmissionErrorKind::TautologyProofForbidden);
            assert_eq!(err.code, E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN);
        }

        // Multi-decl bypass regression (`delta_decl_count == 2`: `def HelperBase` + `theorem RenamedFake`):
        // MUST be rejected by BOTH `detect_tautology_nld1_reason` AND `FleetAdmissionPolicy::production`!
        let two_decl_taut = build_two_decl_tautology_nld1_wire("MyFreshHelper", "RenamedFake");
        assert!(
            detect_tautology_nld1_reason(&two_decl_taut).is_some(),
            "2-decl NLD1 delta with renamed ∀ P : Prop, P → P theorem MUST be detected"
        );
        let x86_code = [0x90u8, 0x90, 0x90, 0xC3];
        let a64_code = [0xC0u8, 0x03, 0x5F, 0xD6];
        let x86_elf = minimal_elf64(ELF_MACHINE_X86_64, &x86_code);
        let a64_elf = minimal_elf64(ELF_MACHINE_AARCH64, &a64_code);
        let nfat = build_fat_nfat_payload(&[
            (IsaProfile::X86_64Avx2, &x86_elf),
            (IsaProfile::Aarch64Neon, &a64_elf),
        ])
        .expect("build nfat");
        let mut exec_text = Vec::new();
        exec_text.extend_from_slice(&x86_code);
        exec_text.extend_from_slice(&a64_code);
        let syms = [
            PackV3SymbolInput {
                name: "rfc8439_ct_verify_exec",
                exec_offset: 0,
                size_bytes: 4,
                stack_bound_bytes: 64,
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: [0xBB; 32],
                target_root: "RenamedFake",
                nld1_bytes: &two_decl_taut,
            },
            PackV3SymbolInput {
                name: "rfc8439_ct_verify_exec",
                exec_offset: 4,
                size_bytes: 4,
                stack_bound_bytes: 64,
                isa_profile: IsaProfile::Aarch64Neon,
                spec_id: [0xBB; 32],
                target_root: "RenamedFake",
                nld1_bytes: &two_decl_taut,
            },
        ];
        let (two_decl_npkg, _) = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: true,
            elf_kind: ElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: compute_fleet_bundle_contract_id(FleetBundleId::CryptoPqcTcb),
            abi_id: compute_fleet_bundle_abi_id(FleetBundleId::CryptoPqcTcb),
            metadata_bytes: b"{\"bundle\":\"fleet-crypto-tcb\"}",
            exec_text_bytes: &exec_text,
            payload_bytes: &nfat,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("pack 2-decl tautology negative control container");
        let prod_pk = [0x42u8; 56];
        let prod_policy = FleetAdmissionPolicy::production(FleetBundleId::CryptoPqcTcb);
        let two_decl_err =
            validate_fleet_bundle_admission(&two_decl_npkg, Some(&prod_pk), &prod_policy)
                .expect_err("FleetAdmissionPolicy::production MUST reject 2-decl tautology NLD1");
        assert_eq!(
            two_decl_err.kind,
            FleetAdmissionErrorKind::TautologyProofForbidden
        );
        assert_eq!(two_decl_err.code, E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN);

        // Fail-closed malformed/truncated NLD1 regression: truncated delta MUST NOT pass as None!
        let truncated = &two_decl_taut[..two_decl_taut.len() - 3];
        assert!(
            detect_tautology_nld1_reason(truncated).is_some(),
            "truncated/malformed NLD1 delta MUST fail closed"
        );

        // Unproved & ModelOnlyUnlinked catalog kernels cannot be promoted to MachineByteCodeBound.
        let non_taut = minimal_valid_nld1(0x77);
        assert!(
            detect_tautology_nld1_reason(&non_taut).is_none(),
            "well-formed non-tautology NLD1 must pass detect_tautology_nld1_reason"
        );
        for sym in [
            "os_bao_stream_exec",
            "rfc8439_aead_exec",
            "mlkem1024_acvp_codec_exec",
        ] {
            let promote_err = assert_non_tautology_for_tier(
                sym,
                IsaProfile::X86_64Avx2,
                &non_taut,
                ProofProvenanceTier::MachineByteCodeBound,
                None,
            )
            .expect_err("non-byte-bound kernel cannot be tagged MachineByteCodeBound");
            assert_eq!(
                promote_err.kind,
                FleetAdmissionErrorKind::TautologyProofForbidden
            );
        }

        // Audit F6: the catalog alone never makes a slice byte-bound. Even a kernel with an
        // x86-64 or AArch64 byte proof in the repo derives only its unbound tier without a
        // code-bound replay, and ONLY the 4 Fleet kernels proved in
        // `verification/gpu-lower/proofs/NobleAarch64FleetByteProof.lean` hold an AArch64 ceiling.
        const AARCH64_PROVED_FLEET_SYMS: &[&str] = &[
            "mlkem1024_ct_select_exec",
            "lms_ct_root_eq_exec",
            "rfc8439_ct_verify_exec",
            "rising_tide_promotion_gate",
        ];
        let byte_proved: Vec<&FleetKernelSpec> = FLEET_TCB_KERNELS
            .iter()
            .filter(|k| k.catalog_tier_ceiling(TargetArch::X86_64) == ProofProvenanceTier::MachineByteCodeBound)
            .collect();
        assert_eq!(byte_proved.len(), 13, "13 kernels have x86-64 machine-byte proofs");
        let aarch64_proved: Vec<&FleetKernelSpec> = FLEET_TCB_KERNELS
            .iter()
            .filter(|k| k.catalog_tier_ceiling(TargetArch::Aarch64) == ProofProvenanceTier::MachineByteCodeBound)
            .collect();
        assert_eq!(
            aarch64_proved.len(),
            AARCH64_PROVED_FLEET_SYMS.len(),
            "exactly the 4 kernels proved in NobleAarch64FleetByteProof.lean carry AArch64 byte proofs"
        );
        for spec in FLEET_TCB_KERNELS {
            if AARCH64_PROVED_FLEET_SYMS.contains(&spec.symbol) {
                assert_eq!(
                    spec.catalog_tier_ceiling(TargetArch::Aarch64),
                    ProofProvenanceTier::MachineByteCodeBound,
                    "`{}`: proved in NobleAarch64FleetByteProof.lean",
                    spec.symbol
                );
            } else {
                assert_ne!(
                    spec.catalog_tier_ceiling(TargetArch::Aarch64),
                    ProofProvenanceTier::MachineByteCodeBound,
                    "`{}`: no AArch64 byte proof is claimed",
                    spec.symbol
                );
            }
            for isa in [IsaProfile::X86_64Avx2, IsaProfile::Aarch64Neon] {
                assert_eq!(derive_provenance_tier(spec, isa, None), spec.unbound_tier);
            }
        }
        for spec in aarch64_proved {
            assert_eq!(spec.unbound_tier, ProofProvenanceTier::ModelOnlyUnlinked);
            let err = assert_non_tautology_for_tier(
                spec.symbol,
                IsaProfile::Aarch64Neon,
                &non_taut,
                ProofProvenanceTier::MachineByteCodeBound,
                None,
            )
            .expect_err("no AArch64 code-bound replay: the catalog cannot certify MachineByteCodeBound");
            assert_eq!(err.kind, FleetAdmissionErrorKind::TautologyProofForbidden);
        }
        for spec in byte_proved {
            assert_eq!(spec.unbound_tier, ProofProvenanceTier::ModelOnlyUnlinked);
            let err = assert_non_tautology_for_tier(
                spec.symbol,
                IsaProfile::X86_64Avx2,
                &non_taut,
                ProofProvenanceTier::MachineByteCodeBound,
                None,
            )
            .expect_err("no code-bound replay: the catalog cannot certify MachineByteCodeBound");
            assert_eq!(err.kind, FleetAdmissionErrorKind::TautologyProofForbidden);
            assert_non_tautology_for_tier(
                spec.symbol,
                IsaProfile::X86_64Avx2,
                &non_taut,
                ProofProvenanceTier::ModelOnlyUnlinked,
                None,
            )
            .expect("the unbound tier needs no byte binding");
        }
    }

    fn finalize_test_nld1_wire(
        salt: u8,
        delta_decl_count: u32,
        strings: &[&str],
        name_count: u32,
        expr_count: u32,
        payload: Vec<u8>,
    ) -> Vec<u8> {
        let mut wire = vec![0u8; NLD1_HEADER_BYTES];
        wire[0..4].copy_from_slice(b"NLD1");
        wire[4..6].copy_from_slice(&1u16.to_le_bytes());
        wire[8..40].copy_from_slice(&[salt; 32]);
        wire[40..44].copy_from_slice(&1u32.to_le_bytes()); // base_decl_count
        wire[44..48].copy_from_slice(&delta_decl_count.to_le_bytes());
        wire[48..52].copy_from_slice(&(strings.len() as u32).to_le_bytes());
        wire[52..56].copy_from_slice(&name_count.to_le_bytes());
        wire[56..60].copy_from_slice(&0u32.to_le_bytes()); // level_table_len
        wire[60..64].copy_from_slice(&expr_count.to_le_bytes());
        wire.extend_from_slice(&payload);

        let mut h = blake3::Hasher::new();
        h.update(b"noble-lean-delta-export/v1\0");
        h.update(&wire[0..NLD1_HEADER_PREFIX_BYTES]);
        h.update(&wire[NLD1_HEADER_BYTES..]);
        wire[NLD1_HEADER_PREFIX_BYTES..NLD1_HEADER_BYTES].copy_from_slice(h.finalize().as_bytes());
        wire
    }

    #[test]
    fn l1_h3_anti_tautology_rejects_true_refl_eq_k_comb_and_aliased_defs() {
        let assert_rejected = |label: &str, wire: &[u8]| {
            let reason = detect_tautology_nld1_reason(wire);
            assert!(
                reason.is_some(),
                "tautology case `{label}` MUST be detected by detect_tautology_nld1_reason"
            );
            let err = assert_non_tautology_for_tier(
                "rfc8439_ct_verify_exec",
                IsaProfile::X86_64Avx2,
                wire,
                ProofProvenanceTier::MachineByteCodeBound,
                None,
            )
            .expect_err("tautology cannot be tagged MachineByteCodeBound");
            assert_eq!(
                err.kind,
                FleetAdmissionErrorKind::TautologyProofForbidden,
                "case `{label}` must map to TautologyProofForbidden"
            );
            assert_eq!(
                err.code, E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN,
                "case `{label}` must emit E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN"
            );
        };

        // 1. Bare `True`: `theorem fake : True := True.intro`
        {
            let strings = ["True", "TrueIntro", "FakeTrueThm"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..3u8 {
                p.extend_from_slice(&[1, 0, i]); // NAME_TAG_STR, parent=0
            }
            // expr 0: Const(1="True", []), expr 1: Const(2="TrueIntro", [])
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            // decl 0: Thm(name=3, lps=[], type=0, val=1)
            p.extend_from_slice(&[2, 3, 0, 0, 1]);
            let wire = finalize_test_nld1_wire(0xA1, 1, &strings, 3, 2, p);
            assert_rejected("bare True", &wire);
        }

        // 2. Quantified `∀ n : Nat, True`
        {
            let strings = ["Nat", "True", "n", "TrueIntro", "FakeForallTrue"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..5u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Const(1="Nat"), 1: Const(2="True"), 2: Forall(n : Nat, True), 3: Const(4="TrueIntro")
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[5, 3, 0, 0, 1]);
            p.extend_from_slice(&[2, 4, 0]);
            p.extend_from_slice(&[2, 5, 0, 2, 3]);
            let wire = finalize_test_nld1_wire(0xA2, 1, &strings, 5, 4, p);
            assert_rejected("∀ n : Nat, True", &wire);
        }

        // 3. Reflexive literal equality: `0 = 0` (`Eq Nat 0 0`)
        {
            let strings = ["Eq", "Nat", "0", "EqRefl", "FakeZeroEqZero"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..5u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Const(1="Eq"), 1: Const(2="Nat"), 2: NatLit(str=2="0")
            // 3: App(0, 1), 4: App(3, 2), 5: App(4, 2)  <-- Eq Nat 0 0
            // 6: Const(4="EqRefl")
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[7, 2]);
            p.extend_from_slice(&[3, 0, 1]);
            p.extend_from_slice(&[3, 3, 2]);
            p.extend_from_slice(&[3, 4, 2]);
            p.extend_from_slice(&[2, 4, 0]);
            p.extend_from_slice(&[2, 5, 0, 5, 6]);
            let wire = finalize_test_nld1_wire(0xA3, 1, &strings, 5, 7, p);
            assert_rejected("0 = 0", &wire);
        }

        // 4. Quantified reflexive equality: `∀ n : Nat, n = n`
        {
            let strings = ["Eq", "Nat", "n", "EqRefl", "FakeForallEqRefl"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..5u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Const(1="Eq"), 1: Const(2="Nat"), 2: BVar(0)
            // 3: App(0, 1), 4: App(3, 2), 5: App(4, 2)  <-- Eq Nat (BVar 0) (BVar 0)
            // 6: Forall(n : Nat, Eq Nat n n)
            // 7: Const(4="EqRefl")
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[3, 0, 1]);
            p.extend_from_slice(&[3, 3, 2]);
            p.extend_from_slice(&[3, 4, 2]);
            p.extend_from_slice(&[5, 3, 0, 1, 5]);
            p.extend_from_slice(&[2, 4, 0]);
            p.extend_from_slice(&[2, 5, 0, 6, 7]);
            let wire = finalize_test_nld1_wire(0xA4, 1, &strings, 5, 8, p);
            assert_rejected("∀ n : Nat, n = n", &wire);
        }

        // 5. K-combinator projection tautology: `∀ (P Q : Prop), P → Q → P`
        {
            let strings = ["P", "Q", "hp", "hq", "FakeKProof", "FakeKThm"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..6u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Sort(0) = Prop
            // 1: BVar(1) (P under P, Q)
            // 2: BVar(1) (Q under P, Q, hp)
            // 3: BVar(3) (P under P, Q, hp, hq)
            // 4: Forall(hq : Q, P)          = Forall(ty=2, body=3)
            // 5: Forall(hp : P, Q -> P)     = Forall(ty=1, body=4)
            // 6: Forall(Q : Prop, P->Q->P)  = Forall(ty=0, body=5)
            // 7: Forall(P : Prop, ...)      = Forall(ty=0, body=6)
            // 8: Const(5="FakeKProof")
            p.extend_from_slice(&[1, 0]);
            p.extend_from_slice(&[0, 1]);
            p.extend_from_slice(&[0, 1]);
            p.extend_from_slice(&[0, 3]);
            p.extend_from_slice(&[5, 4, 0, 2, 3]);
            p.extend_from_slice(&[5, 3, 0, 1, 4]);
            p.extend_from_slice(&[5, 2, 0, 0, 5]);
            p.extend_from_slice(&[5, 1, 0, 0, 6]);
            p.extend_from_slice(&[2, 5, 0]);
            p.extend_from_slice(&[2, 6, 0, 7, 8]);
            let wire = finalize_test_nld1_wire(0xA5, 1, &strings, 6, 9, p);
            assert_rejected("∀ P Q : Prop, P → Q → P", &wire);
        }

        // 6. Local delta `def` alias: `def AliasT : Prop := ∀ P : Prop, P → P; theorem fake : AliasT := ...`
        {
            let strings = ["AliasT", "P", "h", "FakeProof", "FakeAliasedThm"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..5u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Sort(0)
            // 1: BVar(0)
            // 2: BVar(1)
            // 3: Forall(h : P, P)
            // 4: Forall(P : Prop, P -> P)
            // 5: Const(1="AliasT")
            // 6: Const(4="FakeProof")
            p.extend_from_slice(&[1, 0]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[0, 1]);
            p.extend_from_slice(&[5, 3, 0, 1, 2]);
            p.extend_from_slice(&[5, 2, 0, 0, 3]);
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 4, 0]);
            // Decl 0: Def(name=1="AliasT", lps=[], type=0(Prop), val=4(∀ P, P→P), hint=Abbrev(1))
            p.extend_from_slice(&[1, 1, 0, 0, 4, 1]);
            // Decl 1: Thm(name=5="FakeAliasedThm", lps=[], type=5(AliasT), val=6)
            p.extend_from_slice(&[2, 5, 0, 5, 6]);
            let wire = finalize_test_nld1_wire(0xA6, 2, &strings, 5, 7, p);
            assert_rejected("def AliasT := ∀ P, P → P; theorem fake : AliasT", &wire);
        }

        // 7. `let`-bound tautology: `theorem fake : let T : Prop := (∀ P : Prop, P → P); T := ...`
        {
            let strings = ["T", "P", "h", "FakeProof", "FakeLetThm"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..5u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Sort(0), 1: BVar(0), 2: BVar(1)
            // 3: Forall(h : P, P), 4: Forall(P : Prop, P -> P)
            // 5: LetE(name=1="T", nondep=0, ty=0, val=4, body=1(BVar 0))
            // 6: Const(4="FakeProof")
            p.extend_from_slice(&[1, 0]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[0, 1]);
            p.extend_from_slice(&[5, 3, 0, 1, 2]);
            p.extend_from_slice(&[5, 2, 0, 0, 3]);
            p.extend_from_slice(&[6, 1, 0, 0, 4, 1]);
            p.extend_from_slice(&[2, 4, 0]);
            p.extend_from_slice(&[2, 5, 0, 5, 6]);
            let wire = finalize_test_nld1_wire(0xA7, 1, &strings, 5, 7, p);
            assert_rejected("let T := (∀ P, P → P) in T", &wire);
        }

        // 8. Non-tautology positive control: `∀ n : Nat, gate_fn n = 0` MUST PASS!
        {
            let strings = ["Eq", "Nat", "gate_fn", "0", "n", "RealProof", "RealGateThm"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..7u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Const(1="Eq"), 1: Const(2="Nat"), 2: Const(3="gate_fn")
            // 3: NatLit(str=3="0"), 4: BVar(0), 5: App(2, 4) = gate_fn n
            // 6: App(0, 1), 7: App(6, 5), 8: App(7, 3) = Eq Nat (gate_fn n) 0
            // 9: Forall(n : Nat, gate_fn n = 0), 10: Const(6="RealProof")
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[2, 3, 0]);
            p.extend_from_slice(&[7, 3]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[3, 2, 4]);
            p.extend_from_slice(&[3, 0, 1]);
            p.extend_from_slice(&[3, 6, 5]);
            p.extend_from_slice(&[3, 7, 3]);
            p.extend_from_slice(&[5, 5, 0, 1, 8]);
            p.extend_from_slice(&[2, 6, 0]);
            p.extend_from_slice(&[2, 7, 0, 9, 10]);
            let wire = finalize_test_nld1_wire(0xA8, 1, &strings, 7, 11, p);
            assert!(
                detect_tautology_nld1_reason(&wire).is_none(),
                "non-trivial domain theorem `∀ n, gate_fn n = 0` must NOT be flagged"
            );
        }
    }

    fn push_leb_u32(out: &mut Vec<u8>, mut v: u32) {
        loop {
            let mut b = (v & 0x7F) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            out.push(b);
            if v == 0 {
                break;
            }
        }
    }

    #[test]
    fn l1_h3_closure_env_curried_defs_eq_let_and_exhaustion_fail_closed() {
        let assert_rejected = |label: &str, wire: &[u8]| {
            let reason = detect_tautology_nld1_reason(wire);
            assert!(
                reason.is_some(),
                "tautology/exhaustion case `{label}` MUST be rejected fail-closed"
            );
            let err = assert_non_tautology_for_tier(
                "rfc8439_ct_verify_exec",
                IsaProfile::X86_64Avx2,
                wire,
                ProofProvenanceTier::MachineByteCodeBound,
                None,
            )
            .expect_err("case must be rejected for MachineByteCodeBound");
            assert_eq!(err.kind, FleetAdmissionErrorKind::TautologyProofForbidden);
            assert_eq!(err.code, E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN);
        };

        // (a1) Curried 2-arg `def MyK (P Q : Prop) := P → Q → P; theorem fake : ∀ P Q : Prop, MyK P Q`
        {
            let strings = ["MyK", "P", "Q", "hp", "hq", "Proof", "FakeMyK"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..7u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Sort(0) = Prop
            // 1: BVar(1)
            // 2: BVar(3)
            // 3: Forall(hq : BVar(1), BVar(3))         -- Q -> P under [P, Q, hp]
            // 4: Forall(hp : BVar(1), expr 3)          -- P -> Q -> P under [P, Q]
            // 5: Lam(Q : Prop, expr 4)
            // 6: Lam(P : Prop, expr 5)                 -- MyK body
            // 7: Const(1="MyK")
            // 8: BVar(0)
            // 9: App(7, 1)                             -- MyK P under [P, Q]
            // 10: App(9, 8)                            -- MyK P Q under [P, Q]
            // 11: Forall(Q : Prop, expr 10)
            // 12: Forall(P : Prop, expr 11)            -- ∀ P Q : Prop, MyK P Q
            // 13: Const(6="Proof")
            p.extend_from_slice(&[1, 0]);
            p.extend_from_slice(&[0, 1]);
            p.extend_from_slice(&[0, 3]);
            p.extend_from_slice(&[5, 5, 0, 1, 2]);
            p.extend_from_slice(&[5, 4, 0, 1, 3]);
            p.extend_from_slice(&[4, 3, 0, 0, 4]);
            p.extend_from_slice(&[4, 2, 0, 0, 5]);
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[3, 7, 1]);
            p.extend_from_slice(&[3, 9, 8]);
            p.extend_from_slice(&[5, 3, 0, 0, 10]);
            p.extend_from_slice(&[5, 2, 0, 0, 11]);
            p.extend_from_slice(&[2, 6, 0]);
            // Decl 0: Def(MyK, type=0, val=6, Abbrev)
            p.extend_from_slice(&[1, 1, 0, 0, 6, 1]);
            // Decl 1: Thm(FakeMyK, type=12, val=13)
            p.extend_from_slice(&[2, 7, 0, 12, 13]);
            let wire = finalize_test_nld1_wire(0xB1, 2, &strings, 7, 14, p);
            assert_rejected("curried 2-arg def MyK", &wire);
        }

        // (a2) Curried 2-arg `def MyRefl (α : Type) (x : α) := @Eq α x x; theorem fake : ∀ n : Nat, MyRefl Nat n`
        {
            let strings = ["MyRefl", "Eq", "Nat", "a", "x", "n", "Proof", "FakeMyRefl"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..8u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Sort(0)
            // 1: Const(2="Eq")
            // 2: Const(3="Nat")
            // 3: BVar(0)
            // 4: BVar(1)
            // 5: App(1, 4)        -- Eq α (under [α, x])
            // 6: App(5, 3)        -- Eq α x
            // 7: App(6, 3)        -- Eq α x x
            // 8: Lam(x : BVar(0), expr 7)
            // 9: Lam(a : Sort(0), expr 8)
            // 10: Const(1="MyRefl")
            // 11: App(10, 2)      -- MyRefl Nat
            // 12: App(11, 3)      -- MyRefl Nat n (under [n])
            // 13: Forall(n : Nat, expr 12)
            // 14: Const(7="Proof")
            p.extend_from_slice(&[1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[2, 3, 0]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[0, 1]);
            p.extend_from_slice(&[3, 1, 4]);
            p.extend_from_slice(&[3, 5, 3]);
            p.extend_from_slice(&[3, 6, 3]);
            p.extend_from_slice(&[4, 5, 0, 3, 7]);
            p.extend_from_slice(&[4, 4, 0, 0, 8]);
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[3, 10, 2]);
            p.extend_from_slice(&[3, 11, 3]);
            p.extend_from_slice(&[5, 6, 0, 2, 12]);
            p.extend_from_slice(&[2, 7, 0]);
            p.extend_from_slice(&[1, 1, 0, 0, 9, 1]);
            p.extend_from_slice(&[2, 8, 0, 13, 14]);
            let wire = finalize_test_nld1_wire(0xB2, 2, &strings, 8, 15, p);
            assert_rejected("curried 2-arg def MyRefl", &wire);
        }

        // (b) Closure capture guard: `def F := let alias := True in fun _ : Nat => alias; theorem fake : ∀ n : Nat, F n`
        {
            let strings = [
                "F",
                "True",
                "Nat",
                "alias",
                "u",
                "n",
                "Proof",
                "FakeCapture",
            ];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..8u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Sort(0), 1: Const(2="True"), 2: Const(3="Nat"), 3: BVar(0), 4: BVar(1)
            // 5: Lam(u : Nat, BVar(1))            -- returns `alias` (outer let)
            // 6: LetE(alias : Prop := True, expr 5)
            // 7: Const(1="F")
            // 8: App(7, 3)                        -- F n under [n]
            // 9: Forall(n : Nat, expr 8)
            // 10: Const(7="Proof")
            p.extend_from_slice(&[1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[2, 3, 0]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[0, 1]);
            p.extend_from_slice(&[4, 5, 0, 2, 4]);
            p.extend_from_slice(&[6, 4, 0, 0, 1, 5]);
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[3, 7, 3]);
            p.extend_from_slice(&[5, 6, 0, 2, 8]);
            p.extend_from_slice(&[2, 7, 0]);
            p.extend_from_slice(&[1, 1, 0, 0, 6, 1]);
            p.extend_from_slice(&[2, 8, 0, 9, 10]);
            let wire = finalize_test_nld1_wire(0xB3, 2, &strings, 8, 11, p);
            assert_rejected("def F := let a := True in fun _ => a; ∀ n, F n", &wire);
        }

        // (c1) Asymmetric let in Eq: `Eq Nat (f 0) (let y := 0 in f y)` MUST be rejected!
        {
            let strings = ["Eq", "Nat", "f", "0", "y", "Proof", "FakeAsymLetEq"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..7u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Const(1="Eq"), 1: Const(2="Nat"), 2: Const(3="f"), 3: NatLit(3="0"), 4: BVar(0)
            // 5: App(2, 3)                    -- f 0
            // 6: App(2, 4)                    -- f y (under [y := 0])
            // 7: LetE(y : Nat := 0, expr 6)   -- let y := 0 in f y
            // 8: App(0, 1), 9: App(8, 5), 10: App(9, 7) -- Eq Nat (f 0) (let y := 0 in f y)
            // 11: Const(6="Proof")
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[2, 3, 0]);
            p.extend_from_slice(&[7, 3]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[3, 2, 3]);
            p.extend_from_slice(&[3, 2, 4]);
            p.extend_from_slice(&[6, 5, 0, 1, 3, 6]);
            p.extend_from_slice(&[3, 0, 1]);
            p.extend_from_slice(&[3, 8, 5]);
            p.extend_from_slice(&[3, 9, 7]);
            p.extend_from_slice(&[2, 6, 0]);
            p.extend_from_slice(&[2, 7, 0, 10, 11]);
            let wire = finalize_test_nld1_wire(0xB4, 1, &strings, 7, 12, p);
            assert_rejected("Eq Nat (f 0) (let y := 0 in f y)", &wire);
        }

        // (c2) Partially-applied Eq def with local let:
        //      `def EqZero := let z := 0 in @Eq Nat z; theorem fake : EqZero 0`
        {
            let strings = ["EqZero", "Eq", "Nat", "0", "z", "Proof", "FakeEqZero"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..7u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Sort(0), 1: Const(2="Eq"), 2: Const(3="Nat"), 3: NatLit(3="0"), 4: BVar(0)
            // 5: App(1, 2), 6: App(5, 4)      -- @Eq Nat z
            // 7: LetE(z : Nat := 0, expr 6)   -- EqZero body
            // 8: Const(1="EqZero")
            // 9: App(8, 3)                    -- EqZero 0
            // 10: Const(6="Proof")
            p.extend_from_slice(&[1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[2, 3, 0]);
            p.extend_from_slice(&[7, 3]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[3, 1, 2]);
            p.extend_from_slice(&[3, 5, 4]);
            p.extend_from_slice(&[6, 5, 0, 2, 3, 6]);
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[3, 8, 3]);
            p.extend_from_slice(&[2, 6, 0]);
            p.extend_from_slice(&[1, 1, 0, 0, 7, 1]);
            p.extend_from_slice(&[2, 7, 0, 9, 10]);
            let wire = finalize_test_nld1_wire(0xB5, 2, &strings, 7, 11, p);
            assert_rejected("def EqZero := let z := 0 in @Eq Nat z; EqZero 0", &wire);
        }

        // (d1) 65-binder `∀ (_ : Nat) ... (_ : Nat), True` MUST fail closed on depth exhaustion!
        {
            let strings = ["Nat", "True", "n", "Proof", "DeepForall65"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..5u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Const(1="Nat"), 1: Const(2="True"), 2..=66: 65 nested Foralls, 67: Const(4="Proof")
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            let mut prev: u32 = 1;
            for _ in 0..65u32 {
                p.push(5); // ForallE
                push_leb_u32(&mut p, 3); // name "n"
                p.push(0); // binder_info
                push_leb_u32(&mut p, 0); // ty = Nat
                push_leb_u32(&mut p, prev);
                prev += 1;
            }
            let proof_idx = prev + 1;
            p.extend_from_slice(&[2, 4, 0]);
            // Thm(name=5, lps=[], type=prev, val=proof_idx)
            p.push(2);
            push_leb_u32(&mut p, 5);
            push_leb_u32(&mut p, 0);
            push_leb_u32(&mut p, prev);
            push_leb_u32(&mut p, proof_idx);
            let wire = finalize_test_nld1_wire(0xB6, 1, &strings, 5, proof_idx + 1, p);
            assert_rejected("65-binder ∀ ..., True depth exhaustion", &wire);
        }

        // (d2) 130-step `def` chain MUST fail closed on fuel exhaustion!
        {
            let chain_len: u32 = 130;
            let mut str_owned: Vec<String> = Vec::new();
            str_owned.push("True".to_string());
            str_owned.push("Proof".to_string());
            str_owned.push("DeepDefThm".to_string());
            for i in 0..chain_len {
                str_owned.push(format!("D{i}"));
            }
            let str_refs: Vec<&str> = str_owned.iter().map(String::as_str).collect();
            let mut p = Vec::new();
            for s in &str_refs {
                push_leb_u32(&mut p, s.len() as u32);
                p.extend_from_slice(s.as_bytes());
            }
            let name_count = str_refs.len() as u32;
            // 1-based names: 1="True", 2="Proof", 3="DeepDefThm", 4..=4+chain_len-1 = D0..D129
            for i in 0..name_count {
                p.push(1);
                push_leb_u32(&mut p, 0);
                push_leb_u32(&mut p, i);
            }
            // exprs:
            //   0: Sort(0)
            //   1: Const(1="True")
            //   2: Const(2="Proof")
            //   3 + i: Const(4 + i = "D{i}") for i in 0..chain_len
            p.extend_from_slice(&[1, 0]);
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            for i in 0..chain_len {
                p.push(2);
                push_leb_u32(&mut p, 4 + i);
                push_leb_u32(&mut p, 0);
            }
            let expr_count = 3 + chain_len;
            // Def D0 := True (expr 1); Def D{i} := D{i-1} (expr 3 + i - 1)
            for i in 0..chain_len {
                let val_expr = if i == 0 { 1 } else { 3 + i - 1 };
                p.push(1); // DECL_TAG_DEF
                push_leb_u32(&mut p, 4 + i);
                push_leb_u32(&mut p, 0); // lps
                push_leb_u32(&mut p, 0); // ty = Prop
                push_leb_u32(&mut p, val_expr);
                p.push(1); // Abbrev
            }
            // Thm DeepDefThm : D129 := Proof
            p.push(2);
            push_leb_u32(&mut p, 3);
            push_leb_u32(&mut p, 0);
            push_leb_u32(&mut p, 3 + chain_len - 1);
            push_leb_u32(&mut p, 2);
            let wire =
                finalize_test_nld1_wire(0xB7, chain_len + 1, &str_refs, name_count, expr_count, p);
            assert_rejected("130-step def chain fuel exhaustion", &wire);
        }

        // (e) Positive non-rejection: `Eq Nat (let x := 0 in f x) (let y := 1 in f y)`
        //     with `f (BVar 0)` hash-consed to the SAME expr index under BOTH `let`s MUST NOT be rejected!
        {
            let strings = [
                "Eq",
                "Nat",
                "f",
                "0",
                "1",
                "x",
                "y",
                "Proof",
                "DistinctLetEq",
            ];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..9u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Const(1="Eq"), 1: Const(2="Nat"), 2: Const(3="f")
            // 3: NatLit(3="0"), 4: NatLit(4="1"), 5: BVar(0)
            // 6: App(2, 5)                         -- SHARED hash-consed `f (BVar 0)`!
            // 7: LetE(x : Nat := 0, expr 6)        -- let x := 0 in f x
            // 8: LetE(y : Nat := 1, expr 6)        -- let y := 1 in f y
            // 9: App(0, 1), 10: App(9, 7), 11: App(10, 8) -- Eq Nat (let x := 0 in f x) (let y := 1 in f y)
            // 12: Const(8="Proof")
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[2, 3, 0]);
            p.extend_from_slice(&[7, 3]);
            p.extend_from_slice(&[7, 4]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[3, 2, 5]);
            p.extend_from_slice(&[6, 6, 0, 1, 3, 6]);
            p.extend_from_slice(&[6, 7, 0, 1, 4, 6]);
            p.extend_from_slice(&[3, 0, 1]);
            p.extend_from_slice(&[3, 9, 7]);
            p.extend_from_slice(&[3, 10, 8]);
            p.extend_from_slice(&[2, 8, 0]);
            p.extend_from_slice(&[2, 9, 0, 11, 12]);
            let wire = finalize_test_nld1_wire(0xB8, 1, &strings, 9, 13, p);
            assert!(
                detect_tautology_nld1_reason(&wire).is_none(),
                "distinct `Eq Nat (let x := 0 in f x) (let y := 1 in f y)` MUST NOT be falsely rejected"
            );
        }

        // (f) Cyclic `App { fn_expr: 0, arg_expr: 0 }` MUST fail closed with ZERO stack overflow
        //     at BOTH the `classify_trivial_tautology_thm` layer (depth+fuel bound) AND the
        //     `detect_tautology_nld1_reason` wire layer (strict DAG child < cur_idx)!
        {
            let cyclic_exprs = [MiniExpr::App {
                fn_expr: 0,
                arg_expr: 0,
            }];
            let empty_defs = BTreeMap::new();
            let reason = classify_trivial_tautology_thm(&[], &cyclic_exprs, &empty_defs, 0);
            assert_eq!(
                reason,
                Some(E_TAUT_EXHAUSTED),
                "cyclic App must fail closed via depth+fuel without stack overflow"
            );

            let strings = ["Proof", "CyclicAppThm"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..2u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // expr 0: cyclic App(0, 0); expr 1: Const(1="Proof")
            p.extend_from_slice(&[3, 0, 0]);
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0, 0, 1]);
            let wire = finalize_test_nld1_wire(0xB9, 1, &strings, 2, 2, p);
            assert_rejected("cyclic App(0, 0) NLD1 wire", &wire);
        }

        // (g) Nested `LetE` chain (k = 45) on BOTH sides of `Eq Nat lhs rhs` sharing the same
        //     inner hash-consed `App(f, BVar(0))` MUST terminate instantaneously (O(fuel), NEVER
        //     2^45 structural env equality!) and reject as reflexive equality!
        {
            let k: u32 = 45;
            let strings = ["Eq", "Nat", "f", "0", "x", "y", "Proof", "NestedLet45Eq"];
            let mut p = Vec::new();
            for s in strings {
                p.push(s.len() as u8);
                p.extend_from_slice(s.as_bytes());
            }
            for i in 0u8..8u8 {
                p.extend_from_slice(&[1, 0, i]);
            }
            // 0: Const(1="Eq"), 1: Const(2="Nat"), 2: Const(3="f")
            // 3: NatLit(3="0"), 4: BVar(0), 5: App(2, 4) -- shared `f (BVar 0)`
            p.extend_from_slice(&[2, 1, 0]);
            p.extend_from_slice(&[2, 2, 0]);
            p.extend_from_slice(&[2, 3, 0]);
            p.extend_from_slice(&[7, 3]);
            p.extend_from_slice(&[0, 0]);
            p.extend_from_slice(&[3, 2, 4]);
            let mut next_idx: u32 = 6;
            // Left chain: 45 nested `let x := 0 in ...` wrapping expr 5 (`f (BVar 0)`)
            let mut lhs_cur: u32 = 5;
            for _ in 0..k {
                p.push(6); // LetE
                push_leb_u32(&mut p, 5); // name "x"
                p.push(0); // nondep
                push_leb_u32(&mut p, 1); // ty = Nat
                push_leb_u32(&mut p, 3); // val = 0
                push_leb_u32(&mut p, lhs_cur);
                lhs_cur = next_idx;
                next_idx += 1;
            }
            // Right chain: 45 nested `let y := 0 in ...` wrapping the SAME expr 5 (`f (BVar 0)`)
            let mut rhs_cur: u32 = 5;
            for _ in 0..k {
                p.push(6); // LetE
                push_leb_u32(&mut p, 6); // name "y"
                p.push(0); // nondep
                push_leb_u32(&mut p, 1); // ty = Nat
                push_leb_u32(&mut p, 3); // val = 0
                push_leb_u32(&mut p, rhs_cur);
                rhs_cur = next_idx;
                next_idx += 1;
            }
            // Eq Nat lhs_cur rhs_cur
            let eq_nat = next_idx;
            p.push(3);
            push_leb_u32(&mut p, 0);
            push_leb_u32(&mut p, 1);
            next_idx += 1;
            let eq_lhs = next_idx;
            p.push(3);
            push_leb_u32(&mut p, eq_nat);
            push_leb_u32(&mut p, lhs_cur);
            next_idx += 1;
            let eq_full = next_idx;
            p.push(3);
            push_leb_u32(&mut p, eq_lhs);
            push_leb_u32(&mut p, rhs_cur);
            next_idx += 1;
            let proof_idx = next_idx;
            p.extend_from_slice(&[2, 7, 0]);
            next_idx += 1;
            // Thm(name=8, lps=[], type=eq_full, val=proof_idx)
            p.push(2);
            push_leb_u32(&mut p, 8);
            push_leb_u32(&mut p, 0);
            push_leb_u32(&mut p, eq_full);
            push_leb_u32(&mut p, proof_idx);
            let wire = finalize_test_nld1_wire(0xBA, 1, &strings, 8, next_idx, p);
            assert_rejected("nested k=45 LetE reflexive equality (no 2^k hang)", &wire);
        }
    }
}
