//! GPU-HW-47B: Tier-A Memory+Loop Proof-Carrying ELF + Zero-Trust Loader-View BTV Consumer.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`) extending `GPU-HW-45D` (`pcc_elf.rs`) to
//! byte-addressed memory and bounded-loop `noble-ssa` kernels (`buf.u8`, `buf`,
//! `buf.load.u8`, `buf.store.u8`, `buf.load`, `buf.store`, `slice.*`, `iterate`/`for`)
//! verified against `NobleMemSem.lean` and `X86_64MemSem.lean`:
//! - **100% GPU-HW-45D loader-view ELF64 hardening**: delegates raw `.text` extraction to
//!   `noble_pcc::pcc_elf::extract_elf_symbol_text`, enforcing `PT_LOAD` + `PT_DYNAMIC` +
//!   `DT_SYMTAB == SHT_DYNSYM`, rejecting `W+X`, overlapping `PT_LOAD`, multiple exec segments,
//!   `DT_NEEDED`, `DT_INIT`, `DT_FINI*`, `DT_RELR`, `PT_TLS`, executable `PT_GNU_STACK`,
//!   `DT_TEXTREL`, IFUNC, weak/duplicate symbols, and relocations overlapping function code.
//! - **Strictly data-only `.note.noble.proof` (`noble-pcc-mem-btv/v2`)**: ZERO producer tactic
//!   text; any legacy schema, `lean_proof_tactic`, or unknown key fails closed with
//!   `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`.
//! - **Consumer-owned Lean 4.35 theorem + programmatic audit**: interpolates ONLY typed raw
//!   `.text` bytes, parsed `NobleMemSem.MemProgram` constructors, and consumer-derived frame
//!   ranges into `X86_64MemSem.memAbiRefines`, executes Lean in an isolated read-only sandbox
//!   with hard timeout (`E_PCC_LEAN_TIMEOUT`), audits `ConstantInfo.type` + `Lean.collectAxioms`,
//!   and requires exit code 0 plus `NOBLE_PCC_AUDIT_OK:[...]` (`E_PCC_MISSING_AUDIT_SENTINEL`).
//! - **Direct W^X execution handoff**: returns `verified_text_bytes_hex` in `verify-mem-pcc`
//!   JSON output for zero-`dlopen` `mmap(RW) -> memcpy -> mprotect(RX)` execution!

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use serde::{Deserialize, Serialize};

use noble_pcc_core::extent_math::{
    checked_const_access_end_bytes as core_checked_const_access_end_bytes,
    checked_loop_iter_extent_bytes as core_checked_loop_iter_extent_bytes,
    checked_monotone_loop_acc_extent_bytes as core_checked_monotone_loop_acc_extent_bytes,
    checked_stack_arena_range as core_checked_stack_arena_range,
};
use noble_ssa::ir::blake3_domain;
use noble_pcc::pcc_elf::{emit_lean_byte_list, hash_pcc_ssa_source, PccElfError};
use crate::pcc_elf_btv::{
    TcbDisclosure, PCC_AUDIT_NONCE_PREFIX,
};
use noble_pcc::refinement_store::ProofScope;
use crate::refinement_store::DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN;

/// Compiled-in BLAKE3 anchor for the bounded memory semantics source closure
/// (`NobleMemSem.lean`, `X86_64MemSem.lean` under `PCC_MEM_SEMANTICS_DOMAIN`).
/// Enforced fail-closed pre-elaboration (`E_PCC_SEMANTICS_PIN_MISMATCH`) in `ProofMode::Bounded`
/// unless overridden via `--expected-source-closure <hex>` or explicitly opted out via
/// `--allow-unpinned-semantics` / `--allow-unpinned-lean`.
pub const PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3: &str =
    "7e1566d7b6680b883998dc2f722064588c4f114df57daea3d254ef77536b406e";

/// Maximum number of distinct bounded length cases permitted in `ProofMode::Bounded` (`R33 P2-3`).
/// Enforced BEFORE Lean statement rendering in both `pcc_mem` and `pcc_report` fail-closed with
/// `E_PCC_MEM_BOUNDED_LENGTHS_INVALID`.
pub const MAX_MEM_BOUNDED_LENGTH_CASES: usize = 16;

/// Default bounded length suite applied to looping functions when `bounded_lengths` is omitted
/// (empty) in `ProofMode::Bounded`.
pub const DEFAULT_MEM_BOUNDED_LENGTHS: [u64; 4] = [0, 1, 2, 4];

/// Compiled-in BLAKE3 anchor for the frozen zero-library-axiom unbounded memory semantics source closure
/// (`NobleMemSem.lean`, `X86_64MemSem.lean`, `X86_64LoopInv.lean`).
/// Enforced fail-closed (`E_PCC_SOURCE_CLOSURE_MISMATCH`) in `ProofMode::Unbounded` unless overridden
/// via `--expected-source-closure <hex>` or explicitly opted out via `--allow-unpinned-lean`.
pub const ANCHORED_SOURCE_CLOSURE: Option<&str> =
    Some("fa40bcdf9e8852f8ec75d1177be708d4f59206cddd1274d5dac2ef716170b4af");

/// Compiled-in deterministic, path-independent BLAKE3 `.olean` anchors for `ANCHORED_SOURCE_CLOSURE`
/// compiled by `PINNED_LEAN_435_BINARY_SHA256`. Automatically enforced in `ProofMode::Unbounded`
/// when `--expected-olean-blake3` is not overridden, defeating same-UID co-editing of BOTH `.olean`
/// AND `manifest.json` fail-closed (`E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED`) by default!
pub const ANCHORED_UNBOUNDED_OLEAN_BLAKE3: &[(&str, &str)] = &[
    (
        "NobleMemSem",
        "6e09f9c8c39ad907f1a072eee527434177f49fbab8461c084321face56f000c7",
    ),
    (
        "X86_64MemSem",
        "16da8b1e515a9f21303a9eaeb72c7d44f9f76cd1e6d15e202b2f355319c4dfb8",
    ),
    (
        "X86_64LoopInv",
        "c91b4d8e95adb7980787bed9c4eb0ddcb94873f66e22316dea31a513c4a08e91",
    ),
];

/// Compiled-in BLAKE3 anchor for the 4-module AVX2 pure-kernel unbounded source closure
/// (`NobleMemSem.lean`, `X86_64MemSem.lean`, `X86_64LoopInv.lean`, `X86_64Avx2Sem.lean`).
pub const ANCHORED_AVX2_SOURCE_CLOSURE: Option<&str> =
    Some("571fbaad0d9603357261f960d6b800a8ce10d18b53d458a6cac7e96287cf74c3");

/// Compiled-in deterministic BLAKE3 `.olean` anchors for `ProofMode::Avx2Unbounded`.
pub const ANCHORED_AVX2_OLEAN_BLAKE3: &[(&str, &str)] = &[
    (
        "NobleMemSem",
        "6e09f9c8c39ad907f1a072eee527434177f49fbab8461c084321face56f000c7",
    ),
    (
        "X86_64MemSem",
        "16da8b1e515a9f21303a9eaeb72c7d44f9f76cd1e6d15e202b2f355319c4dfb8",
    ),
    (
        "X86_64LoopInv",
        "c91b4d8e95adb7980787bed9c4eb0ddcb94873f66e22316dea31a513c4a08e91",
    ),
    (
        "X86_64Avx2Sem",
        "aefd9741535c2a39b982790833fd33e32fc4063be82c9ef3cd5bf9e0cf2e0224",
    ),
];

/// Compiled-in BLAKE3 anchor for the 4-module AVX-512BW full-u8 pure-kernel unbounded source closure
/// (`NobleMemSem.lean`, `X86_64MemSem.lean`, `X86_64LoopInv.lean`, `X86_64Avx2Sem.lean`).
pub const ANCHORED_AVX512_SOURCE_CLOSURE: Option<&str> =
    Some("1780c9b92c2efa1b4aa8f28f9b6e6ec12fdfc98ddbd1b7ec6f20fb74fa334964");

/// Compiled-in deterministic BLAKE3 `.olean` anchors for `ProofMode::Avx512Unbounded`.
pub const ANCHORED_AVX512_OLEAN_BLAKE3: &[(&str, &str)] = &[
    (
        "NobleMemSem",
        "6e09f9c8c39ad907f1a072eee527434177f49fbab8461c084321face56f000c7",
    ),
    (
        "X86_64MemSem",
        "16da8b1e515a9f21303a9eaeb72c7d44f9f76cd1e6d15e202b2f355319c4dfb8",
    ),
    (
        "X86_64LoopInv",
        "c91b4d8e95adb7980787bed9c4eb0ddcb94873f66e22316dea31a513c4a08e91",
    ),
    (
        "X86_64Avx2Sem",
        "aefd9741535c2a39b982790833fd33e32fc4063be82c9ef3cd5bf9e0cf2e0224",
    ),
];

/// Strict 8 MiB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const MEM_NANODA_STRICT_STACK_BYTES: u64 = 8_388_608;

pub const PCC_MEM_PROOF_SCHEMA: &str = "noble-pcc-mem-btv/v2";
pub const PCC_MEM_PROOF_SCHEMA_V3: &str = "noble-pcc-mem-btv/v3";
pub const PCC_MEM_SEMANTICS_DOMAIN: &str = "noble-pcc-mem-semantics/v2";
pub const PCC_MEM_SEMANTICS_DOMAIN_UNBOUNDED: &str = "noble-pcc-mem-semantics/v3-unbounded";
pub const PCC_MEM_SEMANTICS_DOMAIN_AVX2_UNBOUNDED: &str =
    "noble-pcc-mem-semantics/v4-avx2-unbounded";
pub const PCC_MEM_SEMANTICS_DOMAIN_AVX512_UNBOUNDED: &str =
    "noble-pcc-mem-semantics/v5-avx512-unbounded";
pub const PCC_MEM_SEMANTICS_DOMAIN_RESP_INDEX_AVX512: &str =
    "noble-pcc-mem-semantics/v6-resp-index-avx512";
pub const PCC_MEM_THEOREM_NAME: &str = "noble_mem_btv_sound";
pub const PCC_MEM_ASSURANCE_TIER: &str = "Tier A (memory+bounded-loop, System V ABI + poison flags + caller-memory frame condition, translation revalidation via Lean 4.35 ofReduceBool)";
pub const PCC_MEM_ASSURANCE_TIER_UNBOUNDED: &str = "Tier A (memory+unbounded-loop ∀n, System V ABI + poison flags + caller-memory frame condition, inductive loop-invariant BTV via Lean 4.35 ofReduceBool)";
pub const PCC_MEM_ASSURANCE_TIER_AVX2_UNBOUNDED: &str = "Tier A (AVX2 256-bit SIMD + POPCNT unbounded ∀n, System V ABI + poison flags + caller-memory frame condition, 100% pure Lean 4.35 kernel proofs ONLY — 0 native axioms)";
pub const PCC_MEM_ASSURANCE_TIER_AVX512_UNBOUNDED: &str = "Tier A (AVX-512BW 512-bit ZMM + k-mask + POPCNT full-u8 0..255 unbounded ∀n, System V ABI + poison flags + caller-memory frame condition, 100% pure Lean 4.35 kernel proofs ONLY — 0 native axioms)";
pub const PCC_MEM_ASSURANCE_TIER_RESP_INDEX_AVX512: &str = "Tier A (AVX-512BW 512-bit ZMM + BMI1/BMI2 RESP delimiter/offset indexer unbounded ∀n<2^62 ∀max_offsets<2^59, System V ABI + caller-memory frame condition, 100% pure Lean 4.35 kernel proofs ONLY — 0 native axioms)";
pub const PCC_UNBOUNDED_INVARIANT_KIND: &str = "x86_64_loop_inv_inductive_v1";
pub const PCC_AVX2_UNBOUNDED_INVARIANT_KIND: &str = "x86_64_avx2_nibble_lut_pure_kernel_v1";
pub const PCC_AVX512_UNBOUNDED_INVARIANT_KIND: &str = "x86_64_avx512_nibble_lut_full_u8_pure_kernel_v1";
pub const PCC_RESP_INDEX_AVX512_INVARIANT_KIND: &str = "x86_64_avx512_bmi_resp_index_pure_kernel_v1";

pub const DEFAULT_MEM_LEAN_TIMEOUT_MS: u64 = 60_000;
pub const DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 300_000;
pub const MAX_MEM_UNROLL: usize = 32;
pub const DEFAULT_MEM_UNROLL: usize = 8;
pub const MAX_MEM_FUEL: usize = 4_096;
pub const DEFAULT_MEM_FUEL: usize = 512;

// ============================================================================
// Data-Only v2/v3 Proof Note, ProofMode & CLI Receipts (`GPU-HW-48B`..`GPU-HW-51B`)
// ============================================================================

/// Canonical ISA and OS XCR0 capability requirements for a [`ProofMode`] (`R43-P2-5`, `R44-P2-4`).
///
/// Single source of truth for both receipt disclosure (`requires_avx2_popcnt`,
/// `requires_avx512bw`, `requires_bmi1_bmi2`) and runtime/call-admission ISA enforcement:
/// - `Avx2Unbounded` requires AVX2, POPCNT, and XCR0 YMM state.
/// - `Avx512Unbounded` requires AVX2, POPCNT, AVX-512BW, and XCR0 YMM/ZMM/opmask state.
/// - `RespIndexAvx512` additionally decodes and executes BMI1 (`blsr`) and BMI2 (`shrx`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofModeIsaRequirements {
    pub requires_avx2: bool,
    pub requires_popcnt: bool,
    pub requires_avx512bw: bool,
    pub requires_bmi1: bool,
    pub requires_bmi2: bool,
    pub requires_xcr0_ymm: bool,
    pub requires_xcr0_zmm: bool,
    pub requires_xcr0_opmask: bool,
}

/// Proof verification regime for memory+loop PCC certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProofMode {
    Bounded,
    Unbounded,
    Avx2Unbounded,
    Avx512Unbounded,
    RespIndexAvx512,
}

impl ProofMode {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "bounded" => Ok(Self::Bounded),
            "unbounded" => Ok(Self::Unbounded),
            "avx2-unbounded" => Ok(Self::Avx2Unbounded),
            "avx512-unbounded" => Ok(Self::Avx512Unbounded),
            "resp-index-avx512" => Ok(Self::RespIndexAvx512),
            other => Err(PccElfError::new(
                "E_USAGE",
                format!(
                    "invalid --proof-mode `{other}` (expected `unbounded`, `avx2-unbounded`, `avx512-unbounded`, `resp-index-avx512`, or `bounded`)"
                ),
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Bounded => "bounded",
            Self::Unbounded => "unbounded",
            Self::Avx2Unbounded => "avx2-unbounded",
            Self::Avx512Unbounded => "avx512-unbounded",
            Self::RespIndexAvx512 => "resp-index-avx512",
        }
    }

    pub fn is_unbounded(self) -> bool {
        matches!(
            self,
            Self::Unbounded | Self::Avx2Unbounded | Self::Avx512Unbounded | Self::RespIndexAvx512
        )
    }

    /// Canonical ISA and OS XCR0 capability requirement set for this [`ProofMode`] (`R43-P2-5`, `R44-P2-4`).
    pub const fn required_isa(self) -> ProofModeIsaRequirements {
        match self {
            Self::Bounded | Self::Unbounded => ProofModeIsaRequirements {
                requires_avx2: false,
                requires_popcnt: false,
                requires_avx512bw: false,
                requires_bmi1: false,
                requires_bmi2: false,
                requires_xcr0_ymm: false,
                requires_xcr0_zmm: false,
                requires_xcr0_opmask: false,
            },
            Self::Avx2Unbounded => ProofModeIsaRequirements {
                requires_avx2: true,
                requires_popcnt: true,
                requires_avx512bw: false,
                requires_bmi1: false,
                requires_bmi2: false,
                requires_xcr0_ymm: true,
                requires_xcr0_zmm: false,
                requires_xcr0_opmask: false,
            },
            Self::Avx512Unbounded => ProofModeIsaRequirements {
                requires_avx2: true,
                requires_popcnt: true,
                requires_avx512bw: true,
                requires_bmi1: false,
                requires_bmi2: false,
                requires_xcr0_ymm: true,
                requires_xcr0_zmm: true,
                requires_xcr0_opmask: true,
            },
            Self::RespIndexAvx512 => ProofModeIsaRequirements {
                requires_avx2: true,
                requires_popcnt: true,
                requires_avx512bw: true,
                requires_bmi1: true,
                requires_bmi2: true,
                requires_xcr0_ymm: true,
                requires_xcr0_zmm: true,
                requires_xcr0_opmask: true,
            },
        }
    }

    pub const fn requires_avx2_popcnt(self) -> bool {
        let req = self.required_isa();
        req.requires_avx2 && req.requires_popcnt
    }

    pub const fn requires_avx512bw(self) -> bool {
        self.required_isa().requires_avx512bw
    }

    /// Returns `true` iff this proof mode decodes and executes BMI1 (`blsr`) and BMI2 (`shrx`)
    /// instructions (`ProofMode::RespIndexAvx512`, `R44-P2-4`).
    pub const fn requires_bmi1_bmi2(self) -> bool {
        let req = self.required_isa();
        req.requires_bmi1 && req.requires_bmi2
    }

    pub fn is_pure_kernel_simd(self) -> bool {
        matches!(
            self,
            Self::Avx2Unbounded | Self::Avx512Unbounded | Self::RespIndexAvx512
        )
    }

    /// Returns the exact symbolic step-fuel formula proved in the consumer-owned Lean theorem
    /// for unbounded memory proof modes (`None` for `ProofMode::Bounded`, which proves a
    /// concrete constant `fuel` bound in `X86_64MemSem.memAbiRefines`).
    pub fn proved_symbolic_step_bound(self) -> Option<&'static str> {
        match self {
            Self::Bounded => None,
            Self::Unbounded => Some("32 + 64*n"),
            Self::Avx2Unbounded => Some("64 + 24*n"),
            Self::Avx512Unbounded => Some("96 + 32*n"),
            Self::RespIndexAvx512 => Some("600 + 10*n"),
        }
    }
}

/// Independent third-party Rust Lean 4 kernel (`nanoda_bin`) + `leanchecker-paranoid --fresh`
/// replay evidence (`GPU-HW-51B`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct IndependentKernelRecheckReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub leanchecker_paranoid_sha256: String,
}

/// Strictly data-only metadata for arbitrary-`n` inductive loop-invariant proofs (`v3`).
/// Carries ZERO tactics or Lean source strings.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct UnboundedLoopSpec {
    pub loop_bound_param: String,
    pub max_admissible_len: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_admissible_len_str: Option<String>,
    pub writable_words: usize,
    pub invariant_kind: String,
}

/// Receipt returned by `verify-mem-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct VerifyMemPccReceipt {
    pub status: String,
    pub verified: bool,
    pub schema: String,
    pub proof_mode: ProofMode,
    pub proof_scope: ProofScope,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_admissible_len_str: Option<String>,
    pub error_code: Option<String>,
    pub error: Option<String>,
    pub fn_name: String,
    pub elf_path: String,
    pub text_section: String,
    pub text_file_offset: u64,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub verified_text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_blake3: String,
    pub semantics_blake3: String,
    pub proof_cache_key: String,
    pub assurance_tier: String,
    pub bounded_lengths: Vec<u64>,
    pub max_unroll: usize,
    pub fuel: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub symbolic_step_bound: Option<String>,
    pub writable_buf_params: Vec<String>,
    pub frame_condition_proved: bool,
    pub requires_avx2_popcnt: bool,
    pub requires_avx512bw: bool,
    pub lean_version: String,
    pub lean_binary_sha256: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub libleanshared_sha256: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub libinit_shared_sha256: String,
    pub nix_store_anchored: bool,
    pub source_closure_anchored: bool,
    pub olean_manifest_pinned: bool,
    pub olean_module_blake3: BTreeMap<String, String>,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub standard_axioms_count: usize,
    pub consumer_native_axioms_count: usize,
    pub library_native_axioms_count: usize,
    pub total_axioms_count: usize,
    pub audit_nonce: String,
    pub stmt_blake3: String,
    pub olean_cache_mode: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<IndependentKernelRecheckReport>,
    pub tcb_disclosure: TcbDisclosure,
    pub trust_model: String,
}

pub use noble_ssa::pcc_ssa::{
    parse_pcc_mem_ssa_function, PccMemAccessOrigin, PccMemAccessSummary, PccMemBinOp,
    PccMemFunction, PccMemLoopBound, PccMemOperand, PccMemParam, PccMemParamKind, PccMemStmt,
};

// ============================================================================
// Pure Safe Rust ELF64 Data-Only `noble-pcc-mem-btv/{v2,v3}` Note I/O
// ============================================================================


// ============================================================================
// Lean 4.35 `NobleMemSem.MemProgram` & Frame Spec Code Generation
// ============================================================================

pub fn emit_lean_mem_operand(op: &PccMemOperand) -> String {
    match op {
        PccMemOperand::Var(id) => format!("(.var {id})"),
        PccMemOperand::Imm(v) => {
            let bits = *v as u64;
            format!("(.imm {bits}#64)")
        }
    }
}

pub fn emit_lean_mem_stmt(stmt: &PccMemStmt, max_unroll: usize) -> String {
    match stmt {
        PccMemStmt::Bin { dst, op, lhs, rhs } => format!(
            "(.bin {dst} {} {} {})",
            op.lean_ctor(),
            emit_lean_mem_operand(lhs),
            emit_lean_mem_operand(rhs)
        ),
        PccMemStmt::Neg { dst, arg } => {
            format!("(.un {dst} .neg {})", emit_lean_mem_operand(arg))
        }
        PccMemStmt::BufLoadU8 { dst, base, idx } => format!(
            "(.bufLoadU8 {dst} {} {})",
            emit_lean_mem_operand(base),
            emit_lean_mem_operand(idx)
        ),
        PccMemStmt::BufStoreU8 { base, idx, val } => format!(
            "(.bufStoreU8 {} {} {})",
            emit_lean_mem_operand(base),
            emit_lean_mem_operand(idx),
            emit_lean_mem_operand(val)
        ),
        PccMemStmt::BufLoad { dst, base, idx } => format!(
            "(.bufLoad {dst} {} {})",
            emit_lean_mem_operand(base),
            emit_lean_mem_operand(idx)
        ),
        PccMemStmt::BufStore { base, idx, val } => format!(
            "(.bufStore {} {} {})",
            emit_lean_mem_operand(base),
            emit_lean_mem_operand(idx),
            emit_lean_mem_operand(val)
        ),
        PccMemStmt::SliceLoadU8 {
            dst,
            base,
            len,
            idx,
        } => format!(
            "(.sliceLoadU8 {dst} {} {} {})",
            emit_lean_mem_operand(base),
            emit_lean_mem_operand(len),
            emit_lean_mem_operand(idx)
        ),
        PccMemStmt::SliceStoreU8 {
            base,
            len,
            idx,
            val,
        } => format!(
            "(.sliceStoreU8 {} {} {} {})",
            emit_lean_mem_operand(base),
            emit_lean_mem_operand(len),
            emit_lean_mem_operand(idx),
            emit_lean_mem_operand(val)
        ),
        PccMemStmt::SliceLoad {
            dst,
            base,
            len,
            idx,
        } => format!(
            "(.sliceLoad {dst} {} {} {})",
            emit_lean_mem_operand(base),
            emit_lean_mem_operand(len),
            emit_lean_mem_operand(idx)
        ),
        PccMemStmt::SliceStore {
            base,
            len,
            idx,
            val,
        } => format!(
            "(.sliceStore {} {} {} {})",
            emit_lean_mem_operand(base),
            emit_lean_mem_operand(len),
            emit_lean_mem_operand(idx),
            emit_lean_mem_operand(val)
        ),
        PccMemStmt::Ite {
            dst,
            cond,
            then_stmts,
            then_yield,
            else_stmts,
            else_yield,
        } => {
            let ts: Vec<String> = then_stmts
                .iter()
                .map(|s| emit_lean_mem_stmt(s, max_unroll))
                .collect();
            let es: Vec<String> = else_stmts
                .iter()
                .map(|s| emit_lean_mem_stmt(s, max_unroll))
                .collect();
            format!(
                "(.ite {dst} {} [{}] {} [{}] {})",
                emit_lean_mem_operand(cond),
                ts.join(", "),
                emit_lean_mem_operand(then_yield),
                es.join(", "),
                emit_lean_mem_operand(else_yield)
            )
        }
        PccMemStmt::ForLoop {
            iter_var,
            bound,
            acc_inits,
            body,
            acc_yields,
            final_dsts,
        } => {
            let inits: Vec<String> = acc_inits
                .iter()
                .map(|(id, op)| format!("({id}, {})", emit_lean_mem_operand(op)))
                .collect();
            let bstmts: Vec<String> = body
                .iter()
                .map(|s| emit_lean_mem_stmt(s, max_unroll))
                .collect();
            let yields: Vec<String> = acc_yields.iter().map(emit_lean_mem_operand).collect();
            let dsts: Vec<String> = final_dsts.iter().map(ToString::to_string).collect();
            format!(
                "(.forLoop {iter_var} {} [{}] [{}] [{}] [{}] {max_unroll})",
                emit_lean_mem_operand(bound),
                inits.join(", "),
                bstmts.join(", "),
                yields.join(", "),
                dsts.join(", ")
            )
        }
    }
}

/// Renders a `PccMemFunction` into a Lean 4.35 `NobleMemSem.MemProgram` literal.
pub fn emit_lean_mem_program(ssa_fn: &PccMemFunction, max_unroll: usize) -> String {
    let stmts: Vec<String> = ssa_fn
        .stmts
        .iter()
        .map(|s| emit_lean_mem_stmt(s, max_unroll))
        .collect();
    format!(
        "({{ stmts := [{}], ret := {} }} : NobleMemSem.MemProgram)",
        stmts.join(", "),
        emit_lean_mem_operand(&ssa_fn.ret)
    )
}

/// Maps System V AMD64 positional parameter index `0..4` to the `init` field name.
fn abi_arg_expr(param_id: usize) -> &'static str {
    match param_id {
        0 => "init.rdi",
        1 => "init.rsi",
        2 => "init.rdx",
        3 => "init.rcx",
        _ => "0#64",
    }
}

/// Exact `noWrapB` predicate matching `NobleMemSem.noWrapB` bit-for-bit.
fn mem_range_no_wrap_u64(base: u64, byte_len: u64) -> bool {
    byte_len == 0 || base <= base.wrapping_add(byte_len.wrapping_sub(1))
}

/// Exact `rangesDisjointB` predicate matching `NobleMemSem.rangesDisjointB` bit-for-bit.
fn mem_ranges_disjoint_u64(b1: u64, l1: u64, b2: u64, l2: u64) -> bool {
    l1 == 0
        || l2 == 0
        || b1.wrapping_add(l1.wrapping_sub(1)) < b2
        || b2.wrapping_add(l2.wrapping_sub(1)) < b1
}

/// Exact checked `u128` byte-length derivation for a buffer parameter (`R35-P1-1`, `R36-P1-1`, `R38-P1-3`).
///
/// Consumes exact per-access provenance summaries from `ssa_fn.accesses` (while also enforcing
/// `param.const_idx_overflow` and `param.max_const_elem_idx` as defense-in-depth):
/// - `Const { elem_idx }`: `(elem_idx + 1) * stride` (checked `u128`),
/// - `ScalarParam { offset_elems, .. }`: `(16 + offset_elems) * stride` (checked `u128`),
/// - `LoopIv { offset_elems }`: when `concrete_bound == Some(n)` -> `0` if `n == 0` else
///   `(n + offset_elems) * stride` (checked `u128`),
/// - `LoopBoundParam { offset_elems, .. }`: when `concrete_bound == Some(n)` ->
///   `(n + 1 + offset_elems) * stride` (checked `u128`; indexing directly by `%n` accesses index `n`),
/// - `MonotoneLoopAcc { bound, offset_elems }`: in-body pre-yield invariant `0 <= acc <= iv < bound`
///   means `0` bytes when bound is `0`, and `(bound + offset_elems) * stride` (checked `u128`) when bound > 0 (`R40-P1-4`).
///
/// Takes the exact `max` across all accesses targeting `param.id` and fails closed with
/// `E_PCC_MEM_VACUOUS_ENTRY_FRAME` on any `u128` > `u64::MAX` overflow or incompatible symbolic extent.
pub fn derive_checked_param_byte_len_u64(
    param: &PccMemParam,
    ssa_fn: &PccMemFunction,
    concrete_bound: Option<u64>,
) -> Result<Option<u64>, PccElfError> {
    let PccMemParam {
        id,
        name,
        kind,
        read: _,
        written: _,
        max_const_elem_idx,
        has_dynamic_idx,
        max_const_slice_base_elems,
        const_idx_overflow,
    } = param;
    let stride: u64 = match kind {
        PccMemParamKind::BufU8 => 1,
        PccMemParamKind::BufWord64 => 8,
        PccMemParamKind::I64 => return Ok(Some(0)),
    };
    if *const_idx_overflow {
        return Err(PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` buffer param `{name}` constant slice base + index overflows u64",
                ssa_fn.name
            ),
        ));
    }

    let map_extent_err = |desc: &str| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` buffer param `{name}` {desc} (stride {stride}) overflows u64",
                ssa_fn.name
            ),
        )
    };

    // Defense-in-depth check on `param.max_const_elem_idx` via Verus-verified `extent_math`.
    let mut max_concrete_bytes: Option<u64> = match *max_const_elem_idx {
        Some(m) => Some(
            core_checked_const_access_end_bytes(m, 0, stride, u64::MAX)
                .map_err(|_| map_extent_err("static extent"))?,
        ),
        None => None,
    };

    let mut saw_param_access = false;
    let mut needs_symbolic_loop_extent = false;
    for access in &ssa_fn.accesses {
        let PccMemAccessSummary {
            buf_param_id,
            is_write: _,
            elem_stride: _,
            origin,
        } = access;
        if *buf_param_id != *id {
            continue;
        }
        saw_param_access = true;
        match origin {
            PccMemAccessOrigin::Const { elem_idx } => {
                let bytes = core_checked_const_access_end_bytes(*elem_idx, 0, stride, u64::MAX)
                    .map_err(|_| map_extent_err("constant access extent"))?;
                max_concrete_bytes = Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
            }
            PccMemAccessOrigin::ScalarParam {
                param_id: _,
                offset_elems,
            } => {
                let bytes =
                    core_checked_loop_iter_extent_bytes(16, *offset_elems, stride, u64::MAX)
                        .map_err(|_| map_extent_err("scalar-param dynamic extent"))?;
                max_concrete_bytes = Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
            }
            PccMemAccessOrigin::LoopIv {
                bound,
                offset_elems,
            } => match bound {
                PccMemLoopBound::Literal(k) => {
                    // R39-P1-3: Literal-bound loops ALWAYS derive their frame extent from `k`,
                    // completely independent of any clause's `concrete_bound`.
                    let bytes =
                        core_checked_loop_iter_extent_bytes(*k, *offset_elems, stride, u64::MAX)
                            .map_err(|_| map_extent_err("literal loop-iv extent"))?;
                    max_concrete_bytes =
                        Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
                }
                PccMemLoopBound::Param(pid) => {
                    if ssa_fn.loop_bound_param != Some(*pid) {
                        return Err(PccElfError::new(
                            "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                            format!(
                                "function `{}` loop-iv buffer param `{name}` references loop bound param id {pid} != quantified loop_bound_param {:?}",
                                ssa_fn.name, ssa_fn.loop_bound_param
                            ),
                        ));
                    }
                    if let Some(n) = concrete_bound {
                        let bytes =
                            core_checked_loop_iter_extent_bytes(n, *offset_elems, stride, u64::MAX)
                                .map_err(|_| map_extent_err("loop-iv dynamic extent"))?;
                        max_concrete_bytes =
                            Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
                    } else {
                        if *offset_elems > 0 {
                            return Err(PccElfError::new(
                                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                                format!(
                                    "function `{}` symbolic loop buffer param `{name}` has non-zero loop-iv offset ({offset_elems})",
                                    ssa_fn.name
                                ),
                            ));
                        }
                        needs_symbolic_loop_extent = true;
                    }
                }
            },
            PccMemAccessOrigin::LoopBoundParam {
                param_id,
                offset_elems,
            } => {
                if ssa_fn.loop_bound_param != Some(*param_id) {
                    return Err(PccElfError::new(
                        "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                        format!(
                            "function `{}` buffer param `{name}` indexed by loop-bound param id {param_id} != quantified loop_bound_param {:?}",
                            ssa_fn.name, ssa_fn.loop_bound_param
                        ),
                    ));
                }
                if let Some(n) = concrete_bound {
                    let bytes =
                        core_checked_const_access_end_bytes(n, *offset_elems, stride, u64::MAX)
                            .map_err(|_| map_extent_err("loop-bound-param extent"))?;
                    max_concrete_bytes =
                        Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
                } else {
                    return Err(PccElfError::new(
                        "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                        format!(
                            "function `{}` buffer param `{name}` indexed directly by loop_bound_param (offset {offset_elems}) requires n + 1 + offset elements and cannot use pure symbolic extent `n`",
                            ssa_fn.name
                        ),
                    ));
                }
            }
            PccMemAccessOrigin::MonotoneLoopAcc {
                bound,
                offset_elems,
            } => match bound {
                PccMemLoopBound::Literal(k) => {
                    // R40-P1-4: Delegated directly to Verus-verified `checked_monotone_loop_acc_extent_bytes`:
                    // `0` bytes when `k == 0`, and exact `(k + offset_elems) * stride` bytes when `k > 0`.
                    let bytes = core_checked_monotone_loop_acc_extent_bytes(
                        *k,
                        *offset_elems,
                        stride,
                        u64::MAX,
                    )
                    .map_err(|_| map_extent_err("literal monotone-loop-acc extent"))?;
                    max_concrete_bytes =
                        Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
                }
                PccMemLoopBound::Param(pid) => {
                    if ssa_fn.loop_bound_param != Some(*pid) {
                        return Err(PccElfError::new(
                            "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                            format!(
                                "function `{}` monotone-acc buffer param `{name}` references loop bound param id {pid} != quantified loop_bound_param {:?}",
                                ssa_fn.name, ssa_fn.loop_bound_param
                            ),
                        ));
                    }
                    if let Some(n) = concrete_bound {
                        let bytes = core_checked_monotone_loop_acc_extent_bytes(
                            n,
                            *offset_elems,
                            stride,
                            u64::MAX,
                        )
                        .map_err(|_| map_extent_err("monotone-loop-acc extent"))?;
                        max_concrete_bytes =
                            Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
                    } else {
                        if *offset_elems > 0 {
                            return Err(PccElfError::new(
                                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                                format!(
                                    "function `{}` symbolic loop buffer param `{name}` has non-zero monotone-acc offset ({offset_elems})",
                                    ssa_fn.name
                                ),
                            ));
                        }
                        needs_symbolic_loop_extent = true;
                    }
                }
            },
        }
    }

    if needs_symbolic_loop_extent {
        if *max_const_slice_base_elems > 0 || max_concrete_bytes.is_some() {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` symbolic loop buffer param `{name}` combines dynamic loop access with non-zero static/scalar extent (slice_base={max_const_slice_base_elems}, static_bytes={max_concrete_bytes:?})",
                    ssa_fn.name
                ),
            ));
        }
        return Ok(None);
    }

    // Defense-in-depth fallback if a synthetic `PccMemFunction` set `has_dynamic_idx` without
    // populating `ssa_fn.accesses`.
    if !saw_param_access && *has_dynamic_idx {
        if let Some(n) = concrete_bound {
            let bytes = if n == 0 {
                core_checked_loop_iter_extent_bytes(*max_const_slice_base_elems, 0, stride, u64::MAX)
            } else {
                core_checked_loop_iter_extent_bytes(n, *max_const_slice_base_elems, stride, u64::MAX)
            }
            .map_err(|_| map_extent_err("dynamic extent"))?;
            max_concrete_bytes = Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
        } else if ssa_fn.loop_bound_param.is_some() {
            if *max_const_slice_base_elems > 0 || max_concrete_bytes.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` symbolic loop buffer param `{name}` combines dynamic loop access with non-zero static index/slice base (slice_base={max_const_slice_base_elems}, static_bytes={max_concrete_bytes:?})",
                        ssa_fn.name
                    ),
                ));
            }
            return Ok(None);
        } else {
            let bytes = core_checked_loop_iter_extent_bytes(
                16,
                *max_const_slice_base_elems,
                stride,
                u64::MAX,
            )
            .map_err(|_| map_extent_err("non-loop dynamic extent"))?;
            max_concrete_bytes = Some(max_concrete_bytes.map_or(bytes, |cur| cur.max(bytes)));
        }
    }

    Ok(Some(max_concrete_bytes.unwrap_or(stride)))
}

/// Computes the byte-length Lean expression for a buffer parameter given an optional
/// concrete bounded iteration length `bound_n` (when `ssa_fn.has_loop`) or static access size,
/// using exact checked `u128` arithmetic (`R35-P1-1`).
pub fn derive_param_byte_len_lean(
    param: &PccMemParam,
    ssa_fn: &PccMemFunction,
    concrete_bound: Option<u64>,
) -> Result<String, PccElfError> {
    if let Some(byte_len) = derive_checked_param_byte_len_u64(param, ssa_fn, concrete_bound)? {
        return Ok(format!("{byte_len}#64"));
    }
    let bp = ssa_fn.loop_bound_param.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` buffer param `{}` has symbolic extent without loop_bound_param",
                ssa_fn.name, param.name
            ),
        )
    })?;
    let b_expr = abi_arg_expr(bp);
    match param.kind {
        PccMemParamKind::BufU8 => Ok(b_expr.to_string()),
        PccMemParamKind::BufWord64 => Ok(format!("({b_expr} <<< 3#64)")),
        PccMemParamKind::I64 => Ok("0#64".to_string()),
    }
}

/// Renders the explicit read-only (`init.readable`) and writable (`writable`) `(base, byteLen)`
/// frame range lists from ONLY the consumer-parsed `PccMemFunction` using checked `u128` extents.
///
/// In `X86_64MemSem`, `canReadCaller` automatically permits reading from `writable` ranges,
/// so `init.readable` holds strictly the read-only buffer ranges while `writable` holds all
/// written buffer ranges.
pub fn derive_frame_ranges_lean(
    ssa_fn: &PccMemFunction,
    concrete_bound: Option<u64>,
) -> Result<(Vec<String>, Vec<String>), PccElfError> {
    let mut read_only = Vec::new();
    let mut writable = Vec::new();
    for p in &ssa_fn.params {
        if p.kind == PccMemParamKind::I64 || (!p.written && !p.read) {
            continue;
        }
        let base = abi_arg_expr(p.id);
        let len = derive_param_byte_len_lean(p, ssa_fn, concrete_bound)?;
        let range = format!("({base}, {len})");
        if p.written {
            writable.push(range);
        } else if p.read {
            read_only.push(range);
        }
    }
    Ok((read_only, writable))
}

/// Skip ModRM (+ optional SIB + disp8/disp32) starting at `pos` for multi-byte `0F 1F /0` NOPs,
/// returning byte length consumed. Mirrors `X86_64MemSem.skipModRM` (`X86_64MemSem.lean:1303-1329`).
fn skip_x86_nop_modrm_bytes(bs: &[u8], pos: usize) -> Option<usize> {
    let m = *bs.get(pos)?;
    let mod_bits = m >> 6;
    let rm3 = m & 7;
    if mod_bits == 3 {
        return Some(1);
    }
    if rm3 == 4 {
        let sib = *bs.get(pos + 1)?;
        let base3 = sib & 7;
        let len = if mod_bits == 0 && base3 == 5 {
            6
        } else {
            match mod_bits {
                0 => 2,
                1 => 3,
                _ => 6,
            }
        };
        if pos.checked_add(len)? <= bs.len() {
            Some(len)
        } else {
            None
        }
    } else if mod_bits == 0 && rm3 == 5 {
        if pos.checked_add(5)? <= bs.len() {
            Some(5)
        } else {
            None
        }
    } else {
        let len = match mod_bits {
            0 => 1,
            1 => 2,
            _ => 5,
        };
        if pos.checked_add(len)? <= bs.len() {
            Some(len)
        } else {
            None
        }
    }
}

/// Strict ModRM (+ optional SIB + disp8/disp32) decoder for non-NOP instructions (`R40-P2`).
/// Mirrors `X86_64MemSem.decodeModRM` (`X86_64MemSem.lean:1280-1283`), `X86_64Avx2Sem.decodeModRM`
/// (`X86_64Avx2Sem.lean:1072`), and `X86_64RespIndexSem.decodeMemOperandWith`:
/// rejects RIP-relative addressing (`mod == 0 && rm == 5`) fail-closed (`None`).
fn skip_modrm_strict(bs: &[u8], pos: usize) -> Option<usize> {
    let m = *bs.get(pos)?;
    let mod_bits = m >> 6;
    let rm3 = m & 7;
    if mod_bits == 3 {
        return Some(1);
    }
    if rm3 == 4 {
        let sib = *bs.get(pos + 1)?;
        let base3 = sib & 7;
        let len = if mod_bits == 0 && base3 == 5 {
            6
        } else {
            match mod_bits {
                0 => 2,
                1 => 3,
                _ => 6,
            }
        };
        if pos.checked_add(len)? <= bs.len() {
            Some(len)
        } else {
            None
        }
    } else if mod_bits == 0 && rm3 == 5 {
        None
    } else {
        let len = match mod_bits {
            0 => 1,
            1 => 2,
            _ => 5,
        };
        if pos.checked_add(len)? <= bs.len() {
            Some(len)
        } else {
            None
        }
    }
}

/// Closed ISA mode for strict full-stream stack-bound scanning (`R40-P2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StackScanIsa {
    /// Strict scalar x86_64 subset matching `X86_64MemSem.lean::decodeOne`.
    ScalarOnly,
    /// Strict scalar + VEX (`0xC5`/`0xC4`) + EVEX (`0x62`) + `0xF3` POPCNT/TZCNT subset matching
    /// `X86_64Avx2Sem.lean` and `X86_64RespIndexSem.lean`.
    VectorSimd,
}

/// Decoded fields from a 2-byte (`0xC5`) or 3-byte (`0xC4`) VEX prefix.
#[derive(Clone, Copy, Debug)]
struct VexPrefixFields {
    ext_r: u8,
    ext_x: u8,
    ext_b: u8,
    vex_w: bool,
    vvvv: u8,
    is256: bool,
    pp: u8,
    mm: u8,
}

/// Strict VEX (`0xC5`/`0xC4`) body decoder matching `X86_64Avx2Sem.lean::decodeVexBody` and
/// `X86_64RespIndexSem.lean::decodeVex3With`. Returns `next_pos` in `bs` or a failure reason.
fn skip_vex_body_strict(bs: &[u8], op_pos: usize, vex: VexPrefixFields) -> Result<usize, String> {
    let VexPrefixFields {
        ext_r,
        ext_x,
        ext_b,
        vex_w,
        vvvv,
        is256,
        pp,
        mm,
    } = vex;
    let Some(&op) = bs.get(op_pos) else {
        return Err("truncated VEX opcode".to_string());
    };
    let pos1 = op_pos + 1;
    // `vzeroupper`: VEX.128.0F.WIG 77 (`mm=1, pp=0, L=0, vvvv=0`)
    if mm == 1 && pp == 0 && op == 0x77 && !is256 && vvvv == 0 {
        return Ok(pos1);
    }
    let Some(&m) = bs.get(pos1) else {
        return Err(format!("truncated VEX ModRM for opcode 0x{op:02x}"));
    };
    let Some(mlen) = skip_modrm_strict(bs, pos1) else {
        return Err(format!(
            "invalid, truncated, or RIP-relative VEX ModRM for opcode 0x{op:02x}"
        ));
    };
    let pos2 = pos1 + mlen;
    let mod_bits = m >> 6;
    let reg3 = (m >> 3) & 7;
    let rm3 = m & 7;
    let reg_f = reg3 + 8 * ext_r;
    let rm_f = rm3 + 8 * ext_b;

    match (mm, pp, op) {
        // 0F map (`mm = 1`)
        (1, 2, 0x6F) | (1, 2, 0x7F) | (1, 1, 0x6F) | (1, 1, 0x7F) if vvvv == 0 => Ok(pos2),
        (1, 1, 0x6E) if !is256 && vvvv == 0 && mod_bits == 3 => Ok(pos2),
        (1, 1, 0x6C) | (1, 1, 0x74) | (1, 1, 0xDB) | (1, 1, 0xEB) | (1, 1, 0xEF) => Ok(pos2),
        (1, 1, 0x71) if reg3 == 2 && mod_bits == 3 => {
            if pos2 < bs.len() {
                Ok(pos2 + 1)
            } else {
                Err("truncated VEX vpsrlw imm8".to_string())
            }
        }
        (1, 1, 0xD7) if vvvv == 0 && mod_bits == 3 => Ok(pos2),
        // AVX-512BW VEX-encoded 64-bit opmask instructions (`kmovq`, `knotq`)
        (1, 3, 0x92) if vex_w && !is256 && vvvv == 0 && reg_f < 8 && mod_bits == 3 => Ok(pos2),
        (1, 3, 0x93) if vex_w && !is256 && vvvv == 0 && rm_f < 8 && mod_bits == 3 => Ok(pos2),
        (1, 0, 0x90) | (1, 0, 0x44)
            if vex_w && !is256 && vvvv == 0 && reg_f < 8 && rm_f < 8 && mod_bits == 3 =>
        {
            Ok(pos2)
        }
        // 0F 38 map (`mm = 2`)
        (2, 1, 0x00) => Ok(pos2),
        (2, 1, 0x78) if vvvv == 0 => Ok(pos2),
        // BMI1 `blsr r64, r64` & BMI2 `shrx r64, r64, r64` (RESP AVX-512 template)
        (2, 0, 0xF3) if vex_w && !is256 && ext_r == 0 && ext_x == 0 && reg3 == 1 && mod_bits == 3 => {
            Ok(pos2)
        }
        (2, 3, 0xF7) if vex_w && !is256 && ext_x == 0 && mod_bits == 3 => Ok(pos2),
        // 0F 3A map (`mm = 3`)
        (3, 1, 0x38) if is256 => {
            if pos2 < bs.len() {
                Ok(pos2 + 1)
            } else {
                Err("truncated VEX vinserti128 imm8".to_string())
            }
        }
        _ => Err(format!(
            "unsupported VEX instruction (mm={mm}, pp={pp}, op=0x{op:02x}, L={}, W={}, vvvv={vvvv}, mod={mod_bits}, reg=/{reg3})",
            u8::from(is256),
            u8::from(vex_w)
        )),
    }
}

/// Strict 4-byte EVEX (`0x62 P0 P1 P2`) decoder matching `X86_64Avx2Sem.lean::decodeEvexBody` and
/// `X86_64RespIndexSem.lean::decodeEvexWith`. Returns `next_pos` in `bs` or a failure reason.
fn skip_evex_strict(bs: &[u8], pos: usize) -> Result<usize, String> {
    let (Some(&p0), Some(&p1), Some(&p2), Some(&op)) = (
        bs.get(pos + 1),
        bs.get(pos + 2),
        bs.get(pos + 3),
        bs.get(pos + 4),
    ) else {
        return Err("truncated 4-byte EVEX prefix/opcode".to_string());
    };
    let p0_fixed_ok = ((p0 >> 2) & 3) == 0;
    let p1_fixed_ok = ((p1 >> 2) & 1) == 1;
    let ext_r = 1 - ((p0 >> 7) & 1);
    let ext_r_prime = 1 - ((p0 >> 4) & 1);
    let mm = p0 & 3;
    let evex_w = (p1 & 0x80) != 0;
    let vvvv = 15 - ((p1 >> 3) & 0x0F);
    let pp = p1 & 3;
    let zeroing = (p2 & 0x80) != 0;
    let ll = (p2 >> 5) & 3;
    let evex_b = (p2 & 0x10) != 0;
    let ext_v_prime = 1 - ((p2 >> 3) & 1);
    let aaa = p2 & 7;

    if !p0_fixed_ok
        || !p1_fixed_ok
        || ext_r_prime != 0
        || ext_v_prime != 0
        || evex_b
        || ll != 2
        || (aaa == 0 && zeroing)
    {
        return Err(format!(
            "invalid or unsupported EVEX header bytes (P0=0x{p0:02x}, P1=0x{p1:02x}, P2=0x{p2:02x})"
        ));
    }

    let pos1 = pos + 5;
    let Some(&m) = bs.get(pos1) else {
        return Err(format!("truncated EVEX ModRM for opcode 0x{op:02x}"));
    };
    let Some(mlen) = skip_modrm_strict(bs, pos1) else {
        return Err(format!(
            "invalid, truncated, or RIP-relative EVEX ModRM for opcode 0x{op:02x}"
        ));
    };
    let pos2 = pos1 + mlen;
    let mod_bits = m >> 6;
    let reg3 = (m >> 3) & 7;
    let reg_f = reg3 + 8 * ext_r;
    let unmasked = aaa == 0 && !zeroing;

    match (mm, pp, op) {
        // 0F map (`mm = 1`)
        (1, 3, 0x6F) if !evex_w && vvvv == 0 => Ok(pos2),
        (1, 3, 0x7F) if !evex_w && vvvv == 0 && unmasked => Ok(pos2),
        (1, 2, 0x6F) if evex_w && vvvv == 0 => Ok(pos2),
        (1, 2, 0x7F) if evex_w && vvvv == 0 && unmasked => Ok(pos2),
        (1, 1, 0x71) if reg3 == 2 && unmasked && mod_bits == 3 => {
            if pos2 < bs.len() {
                Ok(pos2 + 1)
            } else {
                Err("truncated EVEX vpsrlw imm8".to_string())
            }
        }
        (1, 1, 0xDB) | (1, 1, 0xEB) | (1, 1, 0xEF) if unmasked => Ok(pos2),
        (1, 1, 0x74) if !zeroing && reg_f < 8 => Ok(pos2),
        // 0F 38 map (`mm = 2`)
        (2, 1, 0x00) if unmasked => Ok(pos2),
        (2, 1, 0x26) if !evex_w && !zeroing && reg_f < 8 => Ok(pos2),
        (2, 1, 0x78) if !evex_w && vvvv == 0 && unmasked => Ok(pos2),
        (2, 1, 0x7A) if !evex_w && vvvv == 0 && unmasked && mod_bits == 3 => Ok(pos2),
        (2, 1, 0x7C) if evex_w && vvvv == 0 && unmasked && mod_bits == 3 => Ok(pos2),
        // 0F 3A map (`mm = 3`)
        (3, 1, 0x43) if evex_w && unmasked => {
            if pos2 < bs.len() {
                Ok(pos2 + 1)
            } else {
                Err("truncated EVEX vshufi64x2 imm8".to_string())
            }
        }
        (3, 1, 0x3F) if !evex_w && !zeroing && reg_f < 8 => {
            if pos2 < bs.len() {
                Ok(pos2 + 1)
            } else {
                Err("truncated EVEX vpcmpb imm8".to_string())
            }
        }
        _ => Err(format!(
            "unsupported EVEX instruction (mm={mm}, pp={pp}, op=0x{op:02x}, W={}, vvvv={vvvv}, aaa={aaa}, z={})",
            u8::from(evex_w),
            u8::from(zeroing)
        )),
    }
}

/// Strict full-stream x86_64 (scalar or SIMD vector) stack-footprint candidate estimator
/// (`R37-P1-2`, `R38-P1-1`, `R40-P2`).
///
/// Sums:
/// - `8` bytes per `push reg` (`0x50..=0x57` without `0x66`),
/// - `imm` bytes per positive `sub $imm, %rsp` (`REX.W=1, REX.B=0` with opcode `0x83`/`0x81`,
///   ModRM `mod=3, reg=5, rm=4`), and
/// - `|imm|` bytes per negative `add $imm, %rsp` (`REX.W=1, REX.B=0` with opcode `0x83`/`0x81`,
///   ModRM `mod=3, reg=0, rm=4`).
///
/// Always fails closed with `E_PCC_MEM_UNSUPPORTED_OPCODE` on ANY truncated, invalid, RIP-relative,
/// or unrecognized instruction (NEVER silently stopping on unknown opcodes).
///
/// **TCB Note (`R38-P1-1`):** This Rust scanner is ONLY an untrusted candidate hint — NEVER a
/// stack-safety certificate! Inside the Lean 4.35 kernel:
/// - `ProofMode::Bounded` enforces `peakStack ≤ stackBound` dynamically via
///   `X86_64MemSem.execX86MemAbiWithStack` (`memAbiRefinesStackAware`), and
/// - `ProofMode::Unbounded` proves `peakStack ≤ stackBound` via
///   `X86_64LoopInv.checkUnboundedStackBound bytes stackBound = true` (`rfl` inside
///   `X86_64LoopInv.memAbiRefinesUnbounded_to_stackAware`).
fn scan_static_stack_bound_bytes(
    text_bytes: &[u8],
    isa: StackScanIsa,
) -> Result<u64, PccElfError> {
    let mut pos = 0usize;
    let mut stack_bytes = 0u64;
    let mode_label = match isa {
        StackScanIsa::ScalarOnly => "scalar",
        StackScanIsa::VectorSimd => "vector",
    };

    let fail_unsupported = |offset: usize, reason: &str| -> PccElfError {
        PccElfError::new(
            "E_PCC_MEM_UNSUPPORTED_OPCODE",
            format!(
                "{mode_label} stack-bound scan failed at byte offset {offset} (len {}): {reason}",
                text_bytes.len()
            ),
        )
    };

    while pos < text_bytes.len() {
        // 1. `endbr64` (`F3 0F 1E FA`)
        if text_bytes[pos..].starts_with(&[0xF3, 0x0F, 0x1E, 0xFA]) {
            pos += 4;
            continue;
        }

        // 1b. Vector-mode prefixes: EVEX (`0x62`), VEX 2-byte (`0xC5`), VEX 3-byte (`0xC4`),
        //     and `0xF3` POPCNT (`F3 [REX] 0F B8 /r`) / TZCNT (`F3 [REX] 0F BC /r`).
        if isa == StackScanIsa::VectorSimd {
            match text_bytes[pos] {
                0x62 => {
                    pos = skip_evex_strict(text_bytes, pos)
                        .map_err(|reason| fail_unsupported(pos, &reason))?;
                    continue;
                }
                0xC5 => {
                    let Some(&b1) = text_bytes.get(pos + 1) else {
                        return Err(fail_unsupported(pos, "truncated 2-byte VEX (0xC5) prefix"));
                    };
                    let vex = VexPrefixFields {
                        ext_r: 1 - ((b1 >> 7) & 1),
                        ext_x: 0,
                        ext_b: 0,
                        vex_w: false,
                        vvvv: 15 - ((b1 >> 3) & 0x0F),
                        is256: (b1 & 0x04) != 0,
                        pp: b1 & 3,
                        mm: 1,
                    };
                    pos = skip_vex_body_strict(text_bytes, pos + 2, vex)
                        .map_err(|reason| fail_unsupported(pos, &reason))?;
                    continue;
                }
                0xC4 => {
                    let (Some(&b1), Some(&b2)) = (text_bytes.get(pos + 1), text_bytes.get(pos + 2))
                    else {
                        return Err(fail_unsupported(pos, "truncated 3-byte VEX (0xC4) prefix"));
                    };
                    let vex = VexPrefixFields {
                        ext_r: 1 - ((b1 >> 7) & 1),
                        ext_x: 1 - ((b1 >> 6) & 1),
                        ext_b: 1 - ((b1 >> 5) & 1),
                        mm: b1 & 0x1F,
                        vex_w: (b2 & 0x80) != 0,
                        vvvv: 15 - ((b2 >> 3) & 0x0F),
                        is256: (b2 & 0x04) != 0,
                        pp: b2 & 3,
                    };
                    pos = skip_vex_body_strict(text_bytes, pos + 3, vex)
                        .map_err(|reason| fail_unsupported(pos, &reason))?;
                    continue;
                }
                0xF3 => {
                    let mut cur = pos + 1;
                    let (rex_w, rex_x) = match text_bytes.get(cur).copied() {
                        Some(b) if (b & 0xF0) == 0x40 => {
                            cur += 1;
                            ((b & 0x08) != 0, (b & 0x02) != 0)
                        }
                        _ => (false, false),
                    };
                    let (Some(&op0), Some(&op1)) = (text_bytes.get(cur), text_bytes.get(cur + 1))
                    else {
                        return Err(fail_unsupported(pos, "truncated 0xF3 prefix instruction"));
                    };
                    if op0 != 0x0F || !matches!(op1, 0xB8 | 0xBC) {
                        return Err(fail_unsupported(
                            pos,
                            &format!("unsupported 0xF3 0x{op0:02x} 0x{op1:02x} instruction"),
                        ));
                    }
                    if op1 == 0xBC && (!rex_w || rex_x) {
                        return Err(fail_unsupported(
                            pos,
                            "tzcnt (F3 0F BC) requires REX.W=1 and REX.X=0",
                        ));
                    }
                    let modrm_pos = cur + 2;
                    let Some(&m) = text_bytes.get(modrm_pos) else {
                        return Err(fail_unsupported(pos, "truncated 0xF3 popcnt/tzcnt ModRM"));
                    };
                    if (m >> 6) != 3 {
                        return Err(fail_unsupported(
                            pos,
                            "0xF3 popcnt/tzcnt requires register operand (mod=3)",
                        ));
                    }
                    let Some(mlen) = skip_modrm_strict(text_bytes, modrm_pos) else {
                        return Err(fail_unsupported(pos, "invalid 0xF3 popcnt/tzcnt ModRM"));
                    };
                    pos = modrm_pos + mlen;
                    continue;
                }
                _ => {}
            }
        }

        // 2. Multi-byte NOP prefixes (`66* [2E] 0F 1F /0 <ModRM>` or `66* 90`, up to 4 `0x66`s)
        {
            let mut n66 = 0usize;
            while n66 < 4 && pos + n66 < text_bytes.len() && text_bytes[pos + n66] == 0x66 {
                n66 += 1;
            }
            let tail = &text_bytes[pos + n66..];
            if tail.starts_with(&[0x2E, 0x0F, 0x1F]) {
                let modrm_pos = pos + n66 + 3;
                let Some(&m) = text_bytes.get(modrm_pos) else {
                    return Err(fail_unsupported(pos, "truncated 2E 0F 1F NOP ModRM"));
                };
                if ((m >> 3) & 7) != 0 {
                    return Err(fail_unsupported(
                        pos,
                        "non-/0 ModRM reg field on 2E 0F 1F NOP",
                    ));
                }
                let Some(mlen) = skip_x86_nop_modrm_bytes(text_bytes, modrm_pos) else {
                    return Err(fail_unsupported(pos, "truncated 2E 0F 1F NOP"));
                };
                pos = modrm_pos + mlen;
                continue;
            }
            if tail.starts_with(&[0x0F, 0x1F]) {
                let modrm_pos = pos + n66 + 2;
                let Some(&m) = text_bytes.get(modrm_pos) else {
                    return Err(fail_unsupported(pos, "truncated 0F 1F NOP ModRM"));
                };
                if ((m >> 3) & 7) != 0 {
                    return Err(fail_unsupported(
                        pos,
                        "non-/0 ModRM reg field on 0F 1F NOP",
                    ));
                }
                let Some(mlen) = skip_x86_nop_modrm_bytes(text_bytes, modrm_pos) else {
                    return Err(fail_unsupported(pos, "truncated 0F 1F NOP"));
                };
                pos = modrm_pos + mlen;
                continue;
            }
            if tail.first() == Some(&0x90) {
                pos += n66 + 1;
                continue;
            }
        }

        // 3. Optional `0x66` and optional REX (`0x40..=0x4F`)
        let mut cur = pos;
        let has66 = if text_bytes.get(cur) == Some(&0x66) {
            cur += 1;
            true
        } else {
            false
        };
        let (rex_w, rex_b) = match text_bytes.get(cur).copied() {
            Some(b) if (b & 0xF0) == 0x40 => {
                cur += 1;
                ((b & 0x08) != 0, (b & 0x01) != 0)
            }
            _ => (false, false),
        };
        let Some(op) = text_bytes.get(cur).copied() else {
            return Err(fail_unsupported(pos, "truncated prefix with no opcode"));
        };
        cur += 1;

        match op {
            0x0F => {
                let Some(op2) = text_bytes.get(cur).copied() else {
                    return Err(fail_unsupported(pos, "truncated 0x0F two-byte opcode"));
                };
                cur += 1;
                match op2 {
                    0x1F => {
                        let Some(&m) = text_bytes.get(cur) else {
                            return Err(fail_unsupported(pos, "truncated 0F 1F ModRM"));
                        };
                        if ((m >> 3) & 7) != 0 {
                            return Err(fail_unsupported(
                                pos,
                                "non-/0 ModRM reg field on 0F 1F NOP",
                            ));
                        }
                        let Some(mlen) = skip_x86_nop_modrm_bytes(text_bytes, cur) else {
                            return Err(fail_unsupported(pos, "truncated 0F 1F operand"));
                        };
                        pos = cur + mlen;
                    }
                    0xAF => {
                        if has66 {
                            return Err(fail_unsupported(
                                pos,
                                "0x66 prefix forbidden on 0x0F 0xAF (IMUL)",
                            ));
                        }
                        let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                            return Err(fail_unsupported(
                                pos,
                                "invalid, truncated, or RIP-relative 0x0F 0xAF ModRM operand",
                            ));
                        };
                        pos = cur + mlen;
                    }
                    0xB6 | 0xB7 | 0xBE | 0xBF | 0x40..=0x4F => {
                        if has66 && !rex_w {
                            return Err(fail_unsupported(
                                pos,
                                &format!("0x66 without REX.W forbidden on 0x0F 0x{op2:02x}"),
                            ));
                        }
                        let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                            return Err(fail_unsupported(
                                pos,
                                "invalid, truncated, or RIP-relative 0x0F ModRM operand",
                            ));
                        };
                        pos = cur + mlen;
                    }
                    0x90..=0x9F => {
                        let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                            return Err(fail_unsupported(
                                pos,
                                "invalid, truncated, or RIP-relative 0x0F SETcc ModRM operand",
                            ));
                        };
                        pos = cur + mlen;
                    }
                    0x80..=0x8F => {
                        if has66 {
                            return Err(fail_unsupported(
                                pos,
                                &format!("0x66 prefix forbidden on 0x0F 0x{op2:02x} (Jcc rel32)"),
                            ));
                        }
                        if cur + 4 > text_bytes.len() {
                            return Err(fail_unsupported(pos, "truncated 0x0F Jcc rel32"));
                        }
                        pos = cur + 4;
                    }
                    _ => {
                        return Err(fail_unsupported(
                            pos,
                            &format!("unsupported 0x0F 0x{op2:02x} opcode"),
                        ));
                    }
                }
            }
            0xC3 => {
                if has66 {
                    return Err(fail_unsupported(pos, "0x66 prefix forbidden on ret (0xC3)"));
                }
                pos = cur;
            }
            0x90 => {
                if rex_b {
                    return Err(fail_unsupported(
                        pos,
                        "REX.B=1 on 0x90 encodes xchg, not nop",
                    ));
                }
                pos = cur;
            }
            0xEB | 0x70..=0x7F => {
                if has66 {
                    return Err(fail_unsupported(
                        pos,
                        &format!("0x66 prefix forbidden on 0x{op:02x} (rel8 jump)"),
                    ));
                }
                if cur + 1 > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated rel8 jump operand"));
                }
                pos = cur + 1;
            }
            0x04 | 0x0C | 0x24 | 0x2C | 0x34 | 0x3C | 0xA8 | 0xB0..=0xB7 => {
                if cur + 1 > text_bytes.len() {
                    return Err(fail_unsupported(
                        pos,
                        "truncated 1-byte immediate operand",
                    ));
                }
                pos = cur + 1;
            }
            0xE9 | 0x05 | 0x0D | 0x25 | 0x2D | 0x35 | 0x3D | 0xA9 => {
                if has66 {
                    return Err(fail_unsupported(
                        pos,
                        &format!("0x66 prefix forbidden on 0x{op:02x}"),
                    ));
                }
                if cur + 4 > text_bytes.len() {
                    return Err(fail_unsupported(
                        pos,
                        "truncated 4-byte immediate/rel32 operand",
                    ));
                }
                pos = cur + 4;
            }
            // R40-P2: `LEA` (`0x8D`) matches `X86_64MemSem.lean:1480-1484`: forbids `0x66`,
            // rejects RIP-relative ModRM, and REQUIRES a memory operand (`mod != 3`).
            0x8D => {
                if has66 {
                    return Err(fail_unsupported(pos, "0x66 prefix forbidden on LEA (0x8D)"));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative ModRM operand on LEA (0x8D)",
                    ));
                };
                if (text_bytes[cur] >> 6) == 3 {
                    return Err(fail_unsupported(
                        pos,
                        "register operand (mod=3) forbidden on LEA (0x8D)",
                    ));
                }
                pos = cur + mlen;
            }
            // R40-P2: `MOVSXD` (`0x63`) matches `X86_64MemSem.lean:1533-1538`: REQUIRES `REX.W=1`
            // and rejects RIP-relative ModRM.
            0x63 => {
                if !rex_w {
                    return Err(fail_unsupported(
                        pos,
                        "REX.W=1 required on MOVSXD (0x63)",
                    ));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative ModRM operand on MOVSXD (0x63)",
                    ));
                };
                pos = cur + mlen;
            }
            // R41-P2-2: `0x89`/`0x8B` match `X86_64MemSem.lean:1485-1500`: forbid `has66 && !rex_w`
            // on register-to-register (`mod == 3`) while allowing 16-bit memory loads/stores (`mod != 3`).
            0x89 | 0x8B => {
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative MOV ModRM operand",
                    ));
                };
                if has66 && !rex_w && (text_bytes[cur] >> 6) == 3 {
                    return Err(fail_unsupported(
                        pos,
                        &format!("0x66 without REX.W forbidden on register-to-register 0x{op:02x}"),
                    ));
                }
                pos = cur + mlen;
            }
            // R41-P2-2: 32/64-bit ALU & TEST ModRM opcodes forbid `has66` matching
            // `X86_64MemSem.lean:1559-1570, 1636-1641`.
            0x01 | 0x09 | 0x21 | 0x29 | 0x31 | 0x39 | 0x03 | 0x0B | 0x23 | 0x2B | 0x33 | 0x3B
            | 0x85 => {
                if has66 {
                    return Err(fail_unsupported(
                        pos,
                        &format!("0x66 prefix forbidden on 0x{op:02x}"),
                    ));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative ModRM operand",
                    ));
                };
                pos = cur + mlen;
            }
            // 8-bit MOV/ALU/TEST ModRM opcodes (`X86_64MemSem.lean:1501-1510, 1576-1589, 1629-1635`).
            0x88 | 0x8A | 0x00 | 0x08 | 0x20 | 0x28 | 0x30 | 0x38 | 0x02 | 0x0A | 0x22 | 0x2A
            | 0x32 | 0x3A | 0x84 => {
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 8-bit ModRM operand",
                    ));
                };
                pos = cur + mlen;
            }
            // R39-P2-1: Grouped ModRM `/reg` extensions MUST match `X86_64MemSem.lean::decodeOne`
            // exactly (`0xFE`: `/0` inc8, `/1` dec8; `0xFF`: `!has66`, `/0` inc, `/1` dec —
            // rejecting `/2` call, `/6` push r/m64, etc. fail-closed!).
            0xFE | 0xFF => {
                if op == 0xFF && has66 {
                    return Err(fail_unsupported(pos, "0x66 prefix forbidden on 0xFF"));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0xFE/0xFF ModRM operand",
                    ));
                };
                let ext = (text_bytes[cur] >> 3) & 7;
                if !matches!(ext, 0 | 1) {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported ModRM /{ext} extension on 0x{op:02x} (only /0, /1 supported)"),
                    ));
                }
                pos = cur + mlen;
            }
            // R39-P2-1: `0xD1` / `0xD3` shifts match `X86_64MemSem.lean::shiftOpOfExt`
            // (`/0` rol, `/1` ror, `/4` shl, `/5` shr, `/7` sar) on register operands (`mod == 3`).
            0xD1 | 0xD3 => {
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid or truncated 0xD1/0xD3 ModRM operand",
                    ));
                };
                let m = text_bytes[cur];
                let ext = (m >> 3) & 7;
                if (m >> 6) != 3 || !matches!(ext, 0 | 1 | 4 | 5 | 7) {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported 0x{op:02x} shift encoding (mod={}, /{ext})", m >> 6),
                    ));
                }
                pos = cur + mlen;
            }
            // R41-P2-2: `0x6B` (`IMUL r, r/m, imm8`) forbids `has66` matching `X86_64MemSem.lean:1539-1546`.
            0x6B => {
                if has66 {
                    return Err(fail_unsupported(
                        pos,
                        "0x66 prefix forbidden on 0x6B (IMUL imm8)",
                    ));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0x6B ModRM+imm8 operand",
                    ));
                };
                if cur + mlen + 1 > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0x6B imm8 operand"));
                }
                pos = cur + mlen + 1;
            }
            // R39-P2-1: `0xC6` supports ONLY `/0` (`mov r/m8, imm8`).
            0xC6 => {
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0xC6 ModRM+imm8 operand",
                    ));
                };
                let ext = (text_bytes[cur] >> 3) & 7;
                if ext != 0 {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported ModRM /{ext} extension on 0xC6 (only /0 supported)"),
                    ));
                }
                if cur + mlen + 1 > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0xC6 imm8 operand"));
                }
                pos = cur + mlen + 1;
            }
            // R39-P2-1: `0x80` supports ONLY `X86_64MemSem.lean::aluOpOfExt` (`/0, /1, /4, /5, /6, /7`).
            0x80 => {
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0x80 ModRM+imm8 operand",
                    ));
                };
                let ext = (text_bytes[cur] >> 3) & 7;
                if !matches!(ext, 0 | 1 | 4 | 5 | 6 | 7) {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported ModRM /{ext} extension on 0x80 (only /0,/1,/4,/5,/6,/7 supported)"),
                    ));
                }
                if cur + mlen + 1 > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0x80 imm8 operand"));
                }
                pos = cur + mlen + 1;
            }
            // R39-P2-1: `0xC1` shift-by-imm8 matches `X86_64MemSem.lean::shiftOpOfExt` (`/0,/1,/4,/5,/7`)
            // on register operands (`mod == 3`).
            0xC1 => {
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid or truncated 0xC1 ModRM+imm8 operand",
                    ));
                };
                let m = text_bytes[cur];
                let ext = (m >> 3) & 7;
                if (m >> 6) != 3 || !matches!(ext, 0 | 1 | 4 | 5 | 7) {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported 0xC1 shift encoding (mod={}, /{ext})", m >> 6),
                    ));
                }
                if cur + mlen + 1 > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0xC1 imm8 operand"));
                }
                pos = cur + mlen + 1;
            }
            // R39-P2-1: `0x83` supports `!has66` and ONLY `aluOpOfExt` (`/0, /1, /4, /5, /6, /7`).
            0x83 => {
                if has66 {
                    return Err(fail_unsupported(pos, "0x66 prefix forbidden on 0x83"));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0x83 ModRM operand",
                    ));
                };
                let m = text_bytes[cur];
                let ext = (m >> 3) & 7;
                if !matches!(ext, 0 | 1 | 4 | 5 | 6 | 7) {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported ModRM /{ext} extension on 0x83 (only /0,/1,/4,/5,/6,/7 supported)"),
                    ));
                }
                if cur + mlen + 1 > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0x83 imm8 operand"));
                }
                let imm_i8 = text_bytes[cur + mlen] as i8;
                if rex_w && !rex_b && (m >> 6) == 3 && (m & 7) == 4 {
                    if ext == 5 && imm_i8 > 0 {
                        stack_bytes = stack_bytes.saturating_add(imm_i8 as u64);
                    } else if ext == 0 && imm_i8 < 0 {
                        stack_bytes = stack_bytes.saturating_add(u64::from(imm_i8.unsigned_abs()));
                    }
                }
                pos = cur + mlen + 1;
            }
            // R39-P2-1: `0x81` supports `!has66` and ONLY `aluOpOfExt` (`/0, /1, /4, /5, /6, /7`).
            0x81 => {
                if has66 {
                    return Err(fail_unsupported(pos, "0x66 prefix forbidden on 0x81"));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0x81 ModRM operand",
                    ));
                };
                let m = text_bytes[cur];
                let ext = (m >> 3) & 7;
                if !matches!(ext, 0 | 1 | 4 | 5 | 6 | 7) {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported ModRM /{ext} extension on 0x81 (only /0,/1,/4,/5,/6,/7 supported)"),
                    ));
                }
                if cur + mlen + 4 > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0x81 imm32 operand"));
                }
                let imm_bytes: [u8; 4] = [
                    text_bytes[cur + mlen],
                    text_bytes[cur + mlen + 1],
                    text_bytes[cur + mlen + 2],
                    text_bytes[cur + mlen + 3],
                ];
                let imm_i32 = i32::from_le_bytes(imm_bytes);
                if rex_w && !rex_b && (m >> 6) == 3 && (m & 7) == 4 {
                    if ext == 5 && imm_i32 > 0 {
                        stack_bytes = stack_bytes.saturating_add(imm_i32 as u64);
                    } else if ext == 0 && imm_i32 < 0 {
                        stack_bytes = stack_bytes.saturating_add(u64::from(imm_i32.unsigned_abs()));
                    }
                }
                pos = cur + mlen + 4;
            }
            // R39-P2-1: `0xC7` supports ONLY `/0` (and forbids `has66 && !rex_w` on register dst).
            0xC7 => {
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0xC7 ModRM operand",
                    ));
                };
                let m = text_bytes[cur];
                let ext = (m >> 3) & 7;
                if ext != 0 {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported ModRM /{ext} extension on 0xC7 (only /0 supported)"),
                    ));
                }
                if has66 && !rex_w && (m >> 6) == 3 {
                    return Err(fail_unsupported(
                        pos,
                        "0x66 without REX.W forbidden on register-dest 0xC7",
                    ));
                }
                let imm_len = if has66 && !rex_w && (m >> 6) != 3 {
                    2
                } else {
                    4
                };
                if cur + mlen + imm_len > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0xC7 immediate operand"));
                }
                pos = cur + mlen + imm_len;
            }
            // R41-P2-2: `0x69` (`IMUL r, r/m, imm32`) forbids `has66` matching `X86_64MemSem.lean:1547-1558`.
            0x69 => {
                if has66 {
                    return Err(fail_unsupported(
                        pos,
                        "0x66 prefix forbidden on 0x69 (IMUL imm32)",
                    ));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0x69 ModRM operand",
                    ));
                };
                if cur + mlen + 4 > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0x69 imm32 operand"));
                }
                pos = cur + mlen + 4;
            }
            // R39-P2-1: `0xF6` supports ONLY `/0` (test8), `/2` (not8), `/3` (neg8).
            0xF6 => {
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0xF6 ModRM operand",
                    ));
                };
                let ext = (text_bytes[cur] >> 3) & 7;
                if !matches!(ext, 0 | 2 | 3) {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported ModRM /{ext} extension on 0xF6 (only /0,/2,/3 supported)"),
                    ));
                }
                let imm_len = if ext == 0 { 1 } else { 0 };
                if cur + mlen + imm_len > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0xF6 immediate operand"));
                }
                pos = cur + mlen + imm_len;
            }
            // R39-P2-1: `0xF7` supports `!has66` and ONLY `/0` (test), `/2` (not), `/3` (neg).
            0xF7 => {
                if has66 {
                    return Err(fail_unsupported(pos, "0x66 prefix forbidden on 0xF7"));
                }
                let Some(mlen) = skip_modrm_strict(text_bytes, cur) else {
                    return Err(fail_unsupported(
                        pos,
                        "invalid, truncated, or RIP-relative 0xF7 ModRM operand",
                    ));
                };
                let ext = (text_bytes[cur] >> 3) & 7;
                if !matches!(ext, 0 | 2 | 3) {
                    return Err(fail_unsupported(
                        pos,
                        &format!("unsupported ModRM /{ext} extension on 0xF7 (only /0,/2,/3 supported)"),
                    ));
                }
                let imm_len = if ext == 0 { 4 } else { 0 };
                if cur + mlen + imm_len > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated 0xF7 immediate operand"));
                }
                pos = cur + mlen + imm_len;
            }
            0x50..=0x57 => {
                if has66 {
                    return Err(fail_unsupported(pos, "0x66 prefix forbidden on push"));
                }
                stack_bytes = stack_bytes.saturating_add(8);
                pos = cur;
            }
            0x58..=0x5F => {
                if has66 {
                    return Err(fail_unsupported(pos, "0x66 prefix forbidden on pop"));
                }
                pos = cur;
            }
            0xB8..=0xBF => {
                if has66 && !rex_w {
                    return Err(fail_unsupported(
                        pos,
                        "0x66 without REX.W forbidden on mov imm",
                    ));
                }
                let imm_len = if rex_w { 8 } else { 4 };
                if cur + imm_len > text_bytes.len() {
                    return Err(fail_unsupported(pos, "truncated mov imm operand"));
                }
                pos = cur + imm_len;
            }
            _ => {
                return Err(fail_unsupported(
                    pos,
                    &format!("unsupported {mode_label} opcode 0x{op:02x}"),
                ));
            }
        }
    }

    Ok(stack_bytes)
}

/// Strict full-stream scalar candidate stack-bound hint derivation (`R38-P1-1`, `R40-P2`).
///
/// Fails closed with `E_PCC_MEM_UNSUPPORTED_OPCODE` on ANY unrecognized, truncated, RIP-relative,
/// register-operand `LEA`, or non-`REX.W` `MOVSXD` opcode instead of silently returning a partial
/// accumulated count. Used by both scalar `ProofMode::Bounded` and scalar `ProofMode::Unbounded`;
/// the Lean 4.35 kernel independently certifies `peakStack ≤ stackBound` via
/// `X86_64MemSem.execX86MemAbiWithStack` (bounded) or `X86_64LoopInv.checkUnboundedStackBound`
/// (`rfl` inside `memAbiRefinesUnbounded_to_stackAware` for scalar unbounded).
pub fn derive_scalar_stack_bound_bytes(text_bytes: &[u8]) -> Result<u64, PccElfError> {
    scan_static_stack_bound_bytes(text_bytes, StackScanIsa::ScalarOnly)
}

/// Strict full-stream vector SIMD candidate stack-bound hint derivation (`R40-P2`).
///
/// Strictly decodes ALL instructions used in Noble's AVX2, AVX-512BW, and RESP AVX-512+BMI
/// templates (standard scalar ops + VEX 2-byte `0xC5` / 3-byte `0xC4` + EVEX 4-byte `0x62`
/// prefixes + `0xF3` POPCNT/TZCNT + exact `push`/`pop`/`sub rsp`/`add rsp` accounting), failing
/// closed with `E_PCC_MEM_UNSUPPORTED_OPCODE` on ANY truncated, invalid, or unrecognized
/// instruction rather than silently stopping.
pub fn derive_vector_stack_bound_bytes(text_bytes: &[u8]) -> Result<u64, PccElfError> {
    scan_static_stack_bound_bytes(text_bytes, StackScanIsa::VectorSimd)
}

/// Formats the callee stack arena + 8-byte saved return-address slot interval in Lean syntax:
/// `(init.rsp0, 8#64)` when `stack_bound_bytes == 0`, or
/// `(init.rsp0 - {stack_bound_bytes}#64, {stack_bound_bytes + 8}#64)` when `stack_bound_bytes > 0`.
fn format_stack_arena_range_lean(
    ssa_fn_name: &str,
    stack_bound_bytes: u64,
) -> Result<(String, u64), PccElfError> {
    let stack_arena_len = stack_bound_bytes.checked_add(8).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{ssa_fn_name}` static stack bound ({stack_bound_bytes} bytes) + 8-byte return slot overflows u64"
            ),
        )
    })?;
    let range = if stack_bound_bytes == 0 {
        "(init.rsp0, 8#64)".to_string()
    } else {
        format!("(init.rsp0 - {stack_bound_bytes}#64, {stack_arena_len}#64)")
    };
    Ok((range, stack_arena_len))
}

/// Concrete inhabitation witness proving that a bounded `verify-mem-pcc` clause's entry
/// preconditions (`init.readable`, loop bound, direct dynamic index bounds, `noWrapB`,
/// pairwise `rangesDisjointB`, and non-wrapping callee stack arena + 8-byte saved return-address
/// slot `(init.rsp0 - stack_bound, stack_bound + 8)`) are jointly satisfiable in the 64-bit
/// unsigned address space `[0, 2^64)` (`R35-P1-1`, `R36-P1-3`, `R37-P1-2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemClauseEntryWitness {
    /// Concrete witness values for `[rdi, rsi, rdx, rcx]`.
    pub reg_vals: [u64; 4],
    /// Concrete witnessed stack pointer `init.rsp0` such that
    /// `(rsp0 - stack_bound_bytes, stack_bound_bytes + 8)` does not wrap and is disjoint from
    /// every required buffer range.
    pub rsp0: u64,
    /// Conservative static local stack bound (bytes below `rsp0`).
    pub stack_bound_bytes: u64,
    /// Concrete `(base, byte_len)` pairs for `init.readable` (read-only active buffers).
    pub read_only_ranges: Vec<(u64, u64)>,
    /// Concrete `(base, byte_len)` pairs for writable active buffers.
    pub writable_ranges: Vec<(u64, u64)>,
    /// Exact sum of all active buffer byte lengths in `u128` (proven `<= 2^64`).
    pub total_bytes: u128,
}

/// Convenience wrapper for 0-stack-frame (`stack_bound_bytes = 0`) witness construction.
pub fn compute_mem_clause_entry_witness(
    ssa_fn: &PccMemFunction,
    concrete_bound: Option<u64>,
) -> Result<MemClauseEntryWitness, PccElfError> {
    compute_mem_clause_entry_witness_with_stack(ssa_fn, concrete_bound, 0)
}

/// Compute and verify a concrete entry-state witness for a single bounded memory clause
/// (`R35-P1-1`, `R36-P1-3`, `R37-P1-2`), failing closed with `E_PCC_MEM_VACUOUS_ENTRY_FRAME` whenever:
/// - any active buffer's exact `u128` byte length overflows `u64`,
/// - `stack_bound_bytes + 8` overflows `u64`,
/// - when `stack_bound_bytes > 0`: `total_bytes + stack_bound_bytes + 8 > 2^64` (because the
///   callee writes below `rsp0`, so the stack arena must be disjoint from BOTH read-only AND
///   writable active buffers),
/// - when `stack_bound_bytes == 0`: `total_bytes > 2^64` or writable buffers leave `< 8` bytes for
///   the saved return-address slot `(init.rsp0, 8#64)`,
/// - any active parameter / direct index / loop bound sits outside System V registers `0..4`
///   or collides in register assignment,
/// - any direct dynamic index bound has `max_elems == 0`, or
/// - any concrete `noWrapB` or pairwise `rangesDisjointB` check fails.
pub fn compute_mem_clause_entry_witness_with_stack(
    ssa_fn: &PccMemFunction,
    concrete_bound: Option<u64>,
    stack_bound_bytes: u64,
) -> Result<MemClauseEntryWitness, PccElfError> {
    const ADDR_SPACE_BYTES: u128 = 1u128 << 64;
    const RET_SLOT_BYTES: u128 = 8;

    let stack_arena_len_u64 = stack_bound_bytes.checked_add(8).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` static stack bound ({stack_bound_bytes} bytes) + 8-byte return slot overflows u64",
                ssa_fn.name
            ),
        )
    })?;
    let stack_arena_len_u128 = u128::from(stack_arena_len_u64);

    let mut reg_vals = [0u64; 4];
    let mut assigned = [false; 4];

    if let (Some(n), Some(bp)) = (concrete_bound, ssa_fn.loop_bound_param) {
        if bp >= 4 {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` loop bound param id {bp} exceeds 4-arg System V ABI registers",
                    ssa_fn.name
                ),
            ));
        }
        reg_vals[bp] = n;
        assigned[bp] = true;
    }

    let direct_idx_params = collect_direct_buf_idx_params(ssa_fn);
    for &(idx_pid, max_elems) in &direct_idx_params {
        if idx_pid >= 4 || max_elems == 0 {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` direct dynamic index param id {idx_pid} has unsatisfiable bound {max_elems}",
                    ssa_fn.name
                ),
            ));
        }
        if assigned[idx_pid] {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` direct dynamic index param id {idx_pid} collides with another register constraint",
                    ssa_fn.name
                ),
            ));
        }
        reg_vals[idx_pid] = 0;
        assigned[idx_pid] = true;
    }

    // Collect all active buffer lengths in exact `u128` (read-only and writable separately).
    let mut ro_bufs: Vec<(usize, u64)> = Vec::new();
    let mut wr_bufs: Vec<(usize, u64)> = Vec::new();
    let mut total_ro_bytes: u128 = 0;
    let mut total_wr_bytes: u128 = 0;
    let mut total_bytes: u128 = 0;

    for is_writable_pass in [false, true] {
        for p in &ssa_fn.params {
            if p.kind == PccMemParamKind::I64 {
                continue;
            }
            let active_in_pass = if is_writable_pass {
                p.written
            } else {
                !p.written && p.read
            };
            if !active_in_pass {
                continue;
            }
            if p.id >= 4 {
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` active buffer param `{}` (id {}) exceeds 4-arg System V ABI registers",
                        ssa_fn.name, p.name, p.id
                    ),
                ));
            }
            if assigned[p.id] {
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` active buffer param `{}` (id {}) collides with another register constraint",
                        ssa_fn.name, p.name, p.id
                    ),
                ));
            }
            let Some(byte_len) = derive_checked_param_byte_len_u64(p, ssa_fn, concrete_bound)?
            else {
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` bounded clause requires concrete extent for dynamic buffer `{}`",
                        ssa_fn.name, p.name
                    ),
                ));
            };
            total_bytes = total_bytes.checked_add(u128::from(byte_len)).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` total active buffer bytes overflow u128",
                        ssa_fn.name
                    ),
                )
            })?;
            if total_bytes > ADDR_SPACE_BYTES {
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` joint active buffer footprint ({total_bytes} bytes) exceeds 64-bit address space (2^64 = {ADDR_SPACE_BYTES} bytes); clause entry preconditions are unsatisfiable (vacuous)",
                        ssa_fn.name
                    ),
                ));
            }
            assigned[p.id] = true;
            if is_writable_pass {
                total_wr_bytes += u128::from(byte_len);
                wr_bufs.push((p.id, byte_len));
            } else {
                total_ro_bytes += u128::from(byte_len);
                ro_bufs.push((p.id, byte_len));
            }
        }
    }

    // R36-P1-3 + R37-P1-2:
    // - When `stack_bound_bytes > 0`: the callee writes below `rsp0`, so the ENTIRE stack arena
    //   `(init.rsp0 - stack_bound_bytes, stack_bound_bytes + 8)` MUST be disjoint from BOTH
    //   read-only AND writable active buffers (`total_bytes + stack_arena_len <= 2^64`).
    // - When `stack_bound_bytes == 0`: every writable range must be disjoint from the 8-byte
    //   saved return-address slot `(init.rsp0, 8#64)` (`total_wr_bytes + 8 <= 2^64`).
    if stack_bound_bytes > 0 {
        if total_bytes
            .checked_add(stack_arena_len_u128)
            .is_none_or(|s| s > ADDR_SPACE_BYTES)
        {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` active buffer footprint ({total_bytes} bytes) + stack arena ({stack_arena_len_u128} bytes = {stack_bound_bytes} local + 8 ret slot) exceeds 64-bit address space",
                    ssa_fn.name
                ),
            ));
        }
    } else if total_wr_bytes > 0
        && total_wr_bytes
            .checked_add(RET_SLOT_BYTES)
            .is_none_or(|s| s > ADDR_SPACE_BYTES)
    {
        return Err(PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` writable buffer footprint ({total_wr_bytes} bytes) leaves < 8 bytes for saved return-address slot `(init.rsp0, 8#64)` in 64-bit address space",
                ssa_fn.name
            ),
        ));
    }

    // Construct concrete non-wrapping pairwise-disjoint witness base addresses `b_0 = 0`,
    // `b_{k+1} = b_k + l_k` in exact `u128`, plus a concrete callee stack arena + saved
    // return-address slot `(rsp0 - stack_bound_bytes, stack_bound_bytes + 8)`.
    let pack_writable_first = stack_bound_bytes == 0
        && total_wr_bytes > 0
        && total_bytes + RET_SLOT_BYTES > ADDR_SPACE_BYTES
        && total_ro_bytes < RET_SLOT_BYTES;
    let mut ordered_bufs: Vec<(usize, u64, bool)> = Vec::with_capacity(ro_bufs.len() + wr_bufs.len());
    if pack_writable_first {
        for &(pid, len) in &wr_bufs {
            ordered_bufs.push((pid, len, true));
        }
        for &(pid, len) in &ro_bufs {
            ordered_bufs.push((pid, len, false));
        }
    } else {
        for &(pid, len) in &ro_bufs {
            ordered_bufs.push((pid, len, false));
        }
        for &(pid, len) in &wr_bufs {
            ordered_bufs.push((pid, len, true));
        }
    }

    let mut next_base: u128 = 0;
    let mut read_only_ranges: Vec<(u64, u64)> = Vec::new();
    let mut writable_ranges: Vec<(u64, u64)> = Vec::new();
    let mut all_ranges: Vec<(u64, u64)> = Vec::new();

    for (pid, byte_len, is_writable) in ordered_bufs {
        let base = if byte_len == 0 {
            0u64
        } else {
            let b = u64::try_from(next_base).map_err(|_| {
                PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` witness base address {next_base} overflows u64",
                        ssa_fn.name
                    ),
                )
            })?;
            next_base += u128::from(byte_len);
            b
        };
        reg_vals[pid] = base;
        if is_writable {
            writable_ranges.push((base, byte_len));
        } else {
            read_only_ranges.push((base, byte_len));
        }
        all_ranges.push((base, byte_len));
    }

    let rsp0_u128: u128 = if stack_bound_bytes > 0 {
        total_bytes + u128::from(stack_bound_bytes)
    } else if total_wr_bytes == 0 {
        0
    } else if pack_writable_first {
        total_wr_bytes
    } else if total_bytes + RET_SLOT_BYTES <= ADDR_SPACE_BYTES {
        total_bytes
    } else {
        0
    };
    let rsp0 = u64::try_from(rsp0_u128).map_err(|_| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` witness rsp0 {rsp0_u128} overflows u64",
                ssa_fn.name
            ),
        )
    })?;
    let (stack_arena_base, stack_arena_len_u64) =
        if rsp0 > stack_bound_bytes && rsp0 <= u64::MAX - 8 {
            core_checked_stack_arena_range(rsp0, stack_bound_bytes).map_err(|err| {
                PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` witness stack arena (rsp0=0x{rsp0:x}, stack_bound={stack_bound_bytes}) failed checked_stack_arena_range: {err:?}",
                        ssa_fn.name
                    ),
                )
            })?
        } else {
            (rsp0.wrapping_sub(stack_bound_bytes), stack_arena_len_u64)
        };

    // Explicitly verify every witness precondition matching `NobleMemSem` bit-for-bit.
    if let (Some(n), Some(bp)) = (concrete_bound, ssa_fn.loop_bound_param) {
        if reg_vals[bp] != n {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` witness failed loop bound equality check",
                    ssa_fn.name
                ),
            ));
        }
    }
    for &(idx_pid, max_elems) in &direct_idx_params {
        if reg_vals[idx_pid] >= max_elems {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` witness failed direct index bound check ({} < {max_elems})",
                    ssa_fn.name, reg_vals[idx_pid]
                ),
            ));
        }
    }
    for &(base, len) in &all_ranges {
        if !mem_range_no_wrap_u64(base, len) {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` witness range (0x{base:x}, {len}) violates noWrapB",
                    ssa_fn.name
                ),
            ));
        }
    }
    for i in 0..all_ranges.len() {
        for j in (i + 1)..all_ranges.len() {
            let (b1, l1) = all_ranges[i];
            let (b2, l2) = all_ranges[j];
            if !mem_ranges_disjoint_u64(b1, l1, b2, l2) {
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` witness ranges (0x{b1:x}, {l1}) and (0x{b2:x}, {l2}) violate rangesDisjointB",
                        ssa_fn.name
                    ),
                ));
            }
        }
    }
    if !mem_range_no_wrap_u64(stack_arena_base, stack_arena_len_u64) {
        return Err(PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` witness stack arena (0x{stack_arena_base:x}, {stack_arena_len_u64}) violates noWrapB",
                ssa_fn.name
            ),
        ));
    }
    let stack_protected_ranges = if stack_bound_bytes > 0 {
        &all_ranges
    } else {
        &writable_ranges
    };
    for &(rb, rl) in stack_protected_ranges {
        if !mem_ranges_disjoint_u64(stack_arena_base, stack_arena_len_u64, rb, rl) {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` witness stack arena (0x{stack_arena_base:x}, {stack_arena_len_u64}) overlaps protected buffer range (0x{rb:x}, {rl})",
                    ssa_fn.name
                ),
            ));
        }
    }

    Ok(MemClauseEntryWitness {
        reg_vals,
        rsp0,
        stack_bound_bytes,
        read_only_ranges,
        writable_ranges,
        total_bytes,
    })
}

/// Finds EVERY scalar `i64` parameter used as a dynamic index (directly, via a derived SSA
/// `ParamOffset` temporary like `%j = i64.add %p, 2`, or via `slice.load*`/`slice.store*`) by
/// walking `ssa_fn.accesses` (`R38-P1-3`), emitting `BitVec.ult <reg> 16#64 = true` for each
/// `PccMemAccessOrigin::ScalarParam { param_id, .. }`.
fn collect_direct_buf_idx_params(ssa_fn: &PccMemFunction) -> Vec<(usize, u64)> {
    let mut set = BTreeSet::new();
    for access in &ssa_fn.accesses {
        let PccMemAccessSummary {
            buf_param_id: _,
            is_write: _,
            elem_stride: _,
            origin,
        } = access;
        if let PccMemAccessOrigin::ScalarParam {
            param_id,
            offset_elems: _,
        } = origin
        {
            if *param_id < ssa_fn.params.len()
                && ssa_fn.params[*param_id].kind == PccMemParamKind::I64
                && ssa_fn.loop_bound_param != Some(*param_id)
            {
                set.insert((*param_id, 16));
            }
        }
    }
    set.into_iter().collect()
}

struct BoundedMemClause {
    prop: String,
    hyp_count: usize,
    inhabitation_prop: String,
    inhabitation_thm_decl: String,
}

fn build_single_mem_clause_prop(
    clause_idx: usize,
    byte_list: &str,
    prog_term: &str,
    ssa_fn: &PccMemFunction,
    concrete_bound: Option<u64>,
    stack_bound_bytes: u64,
    fuel: usize,
) -> Result<BoundedMemClause, PccElfError> {
    let witness =
        compute_mem_clause_entry_witness_with_stack(ssa_fn, concrete_bound, stack_bound_bytes)?;
    let (read_only, writable) = derive_frame_ranges_lean(ssa_fn, concrete_bound)?;
    let readable_list = format!("[{}]", read_only.join(", "));
    let writable_list = format!("[{}]", writable.join(", "));
    let (stack_range, _stack_arena_len) =
        format_stack_arena_range_lean(&ssa_fn.name, stack_bound_bytes)?;

    let mut hyps: Vec<String> = Vec::new();
    if let (Some(n), Some(bp)) = (concrete_bound, ssa_fn.loop_bound_param) {
        hyps.push(format!("{} = {n}#64", abi_arg_expr(bp)));
    }
    hyps.push(format!("init.readable = {readable_list}"));
    for (idx_pid, max_elems) in collect_direct_buf_idx_params(ssa_fn) {
        hyps.push(format!(
            "BitVec.ult {} {max_elems}#64 = true",
            abi_arg_expr(idx_pid)
        ));
    }

    let mut all_ranges: Vec<String> = Vec::new();
    for r in &read_only {
        all_ranges.push(r.clone());
    }
    for w in &writable {
        all_ranges.push(w.clone());
    }
    for r in &all_ranges {
        hyps.push(format!("NobleMemSem.noWrapB {r} = true"));
    }
    for i in 0..all_ranges.len() {
        for j in (i + 1)..all_ranges.len() {
            hyps.push(format!(
                "NobleMemSem.rangesDisjointB {} {} = true",
                all_ranges[i], all_ranges[j]
            ));
        }
    }
    // R36-P1-3 + R37-P1-2: Explicit callee stack arena + saved return-address slot
    // `(init.rsp0 - stack_bound_bytes#64, (stack_bound_bytes + 8)#64)` non-wrap & disjointness:
    // - when `stack_bound_bytes > 0`: disjoint from ALL active buffers (both read-only & writable),
    //   because `push`/`sub rsp` writes below `rsp0` and could otherwise alias read-only inputs;
    // - when `stack_bound_bytes == 0`: disjoint from every writable buffer range.
    hyps.push(format!("NobleMemSem.noWrapB {stack_range} = true"));
    let stack_protected_ranges = if stack_bound_bytes > 0 {
        &all_ranges
    } else {
        &writable
    };
    for r in stack_protected_ranges {
        hyps.push(format!(
            "NobleMemSem.rangesDisjointB {stack_range} {r} = true"
        ));
    }

    let concl = format!(
        "X86_64MemSem.memAbiRefinesStackAware {byte_list} {prog_term} {writable_list} {stack_bound_bytes} {fuel} stackMem0 init"
    );
    let hyp_count = hyps.len();
    let body = if hyps.is_empty() {
        concl
    } else {
        format!("{} → {concl}", hyps.join(" → "))
    };
    let prop = format!(
        "(∀ (init : X86_64MemSem.MemAbiInitState) (stackMem0 : NobleMemSem.Mem), {body})"
    );

    let hyps_conj = hyps.join(" ∧ ");
    let inhabitation_prop = format!("(∃ (init : X86_64MemSem.MemAbiInitState), {hyps_conj})");
    let witness_readable = witness
        .read_only_ranges
        .iter()
        .map(|(b, l)| format!("({b}#64, {l}#64)"))
        .collect::<Vec<_>>()
        .join(", ");
    let rfl_proofs = vec!["rfl"; hyps.len()].join(", ");
    let [r0, r1, r2, r3] = witness.reg_vals;
    let witness_rsp0 = witness.rsp0;
    let inhabitation_thm_decl = format!(
        "theorem pcc_mem_entry_inhabited_{clause_idx} :\n    {inhabitation_prop} :=\n  ⟨{{ rdi := {r0}#64, rsi := {r1}#64, rdx := {r2}#64, rcx := {r3}#64, rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64, rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64, rsp0 := {witness_rsp0}#64, retAddr := 0#64, zf0 := none, sf0 := none, of0 := none, cf0 := none, mem0 := fun _ => 0, readable := [{witness_readable}] }}, {rfl_proofs}⟩"
    );

    Ok(BoundedMemClause {
        prop,
        hyp_count,
        inhabitation_prop,
        inhabitation_thm_decl,
    })
}

/// Ordered list of Lean semantics modules required for `proof_mode`.
pub fn mem_closure_modules(proof_mode: ProofMode) -> &'static [&'static str] {
    match proof_mode {
        ProofMode::Bounded => &["NobleMemSem", "X86_64MemSem"],
        ProofMode::Unbounded => &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv"],
        ProofMode::Avx2Unbounded | ProofMode::Avx512Unbounded => &[
            "NobleMemSem",
            "X86_64MemSem",
            "X86_64LoopInv",
            "X86_64Avx2Sem",
        ],
        ProofMode::RespIndexAvx512 => &[
            "NobleMemSem",
            "X86_64MemSem",
            "X86_64LoopInv",
            "X86_64Avx2Sem",
            "X86_64RespIndexSem",
        ],
    }
}

/// Read every `.lean` module in the memory-verifier closure into memory ONCE and compute
/// `semantics_blake3` strictly from those in-memory bytes (R14 P1 #1 zero-TOCTOU snapshot).
pub fn read_mem_semantics_snapshot(
    proof_dir: &Path,
    proof_mode: ProofMode,
) -> Result<(BTreeMap<String, Vec<u8>>, String), PccElfError> {
    let mods = mem_closure_modules(proof_mode);
    let mut sources: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut buf = Vec::new();
    for (idx, &mod_name) in mods.iter().enumerate() {
        let path = proof_dir.join(format!("{mod_name}.lean"));
        let bytes = fs::read(&path).map_err(|e| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("failed reading {}: {e}", path.display()),
            )
        })?;
        if idx > 0 {
            buf.push(0);
        }
        buf.extend_from_slice(&bytes);
        sources.insert(mod_name.to_string(), bytes);
    }
    let domain = match proof_mode {
        ProofMode::Bounded => PCC_MEM_SEMANTICS_DOMAIN,
        ProofMode::Unbounded => PCC_MEM_SEMANTICS_DOMAIN_UNBOUNDED,
        ProofMode::Avx2Unbounded => PCC_MEM_SEMANTICS_DOMAIN_AVX2_UNBOUNDED,
        ProofMode::Avx512Unbounded => PCC_MEM_SEMANTICS_DOMAIN_AVX512_UNBOUNDED,
        ProofMode::RespIndexAvx512 => PCC_MEM_SEMANTICS_DOMAIN_RESP_INDEX_AVX512,
    };
    Ok((sources, blake3_domain(domain, &buf)))
}

pub fn compute_mem_semantics_blake3(proof_dir: &Path) -> Result<String, PccElfError> {
    compute_mem_semantics_blake3_for_mode(proof_dir, ProofMode::Bounded)
}

pub fn compute_mem_semantics_blake3_for_mode(
    proof_dir: &Path,
    proof_mode: ProofMode,
) -> Result<String, PccElfError> {
    read_mem_semantics_snapshot(proof_dir, proof_mode).map(|(_, h)| h)
}

/// Exact enumerated allowlist of verified `bv_decide` native helper axioms from
/// `NobleMemSem.lean` and `X86_64MemSem.lean`.
///
/// NO loose `startsWith "NobleMemSem."` prefix matching is permitted! Any unlisted axiom
/// in `NobleMemSem.*`, `X86_64MemSem.*`, or `X86_64LoopInv.*` is rejected fail-closed with
/// `E_PCC_FORBIDDEN_AXIOM`.
pub const ALLOWED_MEM_LIBRARY_AXIOMS: &[&str] = &[
    "NobleMemSem.rangesDisjointB_sound._native.bv_decide.ax_1_5",
    "NobleMemSem.readU16_writeU16_same._native.bv_decide.ax_1_5",
    "NobleMemSem.readU32_writeU32_same._native.bv_decide.ax_1_5",
    "NobleMemSem.readU64_writeU64Cond_base0._native.bv_decide.ax_1_5",
    "NobleMemSem.readU64_writeU64Cond_base_off._native.bv_decide.ax_1_5",
    "NobleMemSem.readU64_writeU64Cond_disjoint._native.bv_decide.ax_1_5",
    "NobleMemSem.readU64_writeU64Cond_disjoint._native.bv_decide.ax_1_10",
    "NobleMemSem.readU64_writeU64Cond_disjoint._native.bv_decide.ax_1_15",
    "NobleMemSem.readU64_writeU64Cond_disjoint._native.bv_decide.ax_1_20",
    "NobleMemSem.readU64_writeU64Cond_disjoint._native.bv_decide.ax_1_25",
    "NobleMemSem.readU64_writeU64Cond_disjoint._native.bv_decide.ax_1_30",
    "NobleMemSem.readU64_writeU64Cond_disjoint._native.bv_decide.ax_1_35",
    "NobleMemSem.readU64_writeU64_same._native.bv_decide.ax_1_5",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_1._native.bv_decide.ax_1_5",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_2._native.bv_decide.ax_1_5",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_2._native.bv_decide.ax_1_10",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_4._native.bv_decide.ax_1_5",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_4._native.bv_decide.ax_1_10",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_4._native.bv_decide.ax_1_15",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_4._native.bv_decide.ax_1_20",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_5",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_10",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_15",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_20",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_25",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_30",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_35",
    "_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_40",
    "_private.NobleMemSem.0.NobleMemSem.writeU64Cond_apply_ne._native.bv_decide.ax_1_5",
    "_private.NobleMemSem.0.NobleMemSem.writeU64Cond_apply_ne._native.bv_decide.ax_1_10",
    "_private.NobleMemSem.0.NobleMemSem.writeU64Cond_apply_ne._native.bv_decide.ax_1_15",
    "_private.NobleMemSem.0.NobleMemSem.writeU64Cond_apply_ne._native.bv_decide.ax_1_20",
    "_private.NobleMemSem.0.NobleMemSem.writeU64Cond_apply_ne._native.bv_decide.ax_1_25",
    "_private.NobleMemSem.0.NobleMemSem.writeU64Cond_apply_ne._native.bv_decide.ax_1_30",
    "_private.NobleMemSem.0.NobleMemSem.writeU64Cond_apply_ne._native.bv_decide.ax_1_35",
    "_private.NobleMemSem.0.NobleMemSem.writeU64Cond_apply_ne._native.bv_decide.ax_1_40",
];

/// Exact enumerated allowlist of verified `bv_decide` native helper axioms from `X86_64LoopInv.lean`.
/// Strictly EMPTY: Unbounded `∀n` proofs require ZERO library native axioms!
pub const ALLOWED_LOOP_INV_LIBRARY_AXIOMS: &[&str] = &[];

pub fn emit_mem_pcc_audit_section(
    full_prop: &str,
    audit_nonce: &str,
    stmt_blake3: &str,
    proof_mode: ProofMode,
) -> Vec<String> {
    // In ProofMode::Unbounded, ZERO library native axioms are permitted (`exactLibAxioms := []`):
    // ONLY the 3 standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus the
    // consumer theorem's own strict anchored `bv_decide` axiom (`^noble_mem_btv_sound\._native\.bv_decide\.ax_[0-9]+_[0-9]+$`).
    let mut quoted_lib_axioms: Vec<String> = Vec::new();
    if proof_mode == ProofMode::Bounded {
        for ax in ALLOWED_MEM_LIBRARY_AXIOMS
            .iter()
            .chain(ALLOWED_LOOP_INV_LIBRARY_AXIOMS.iter())
        {
            quoted_lib_axioms.push(format!("\"{ax}\""));
        }
    }
    let exact_list_literal = format!("[{}]", quoted_lib_axioms.join(", "));
    let allow_consumer_bv = !proof_mode.is_pure_kernel_simd();
    let allowed_expr = if allow_consumer_bv {
        "    s == \"propext\" || s == \"Classical.choice\" || s == \"Quot.sound\" ||\n    isConsumerBvAx s || exactLibAxioms.contains s".to_string()
    } else {
        // STRICT ZERO NATIVE AXIOMS in `ProofMode::Avx2Unbounded` and `ProofMode::Avx512Unbounded`!
        "    s == \"propext\" || s == \"Classical.choice\" || s == \"Quot.sound\"".to_string()
    };
    vec![
        String::new(),
        "section NobleMemPccAudit".to_string(),
        "set_option maxRecDepth 4000".to_string(),
        "open Lean Elab Command Meta in".to_string(),
        "#eval show CommandElabM Unit from do".to_string(),
        "  if (← get).messages.hasErrors then".to_string(),
        "    throwError \"E_PCC_PRIOR_ERRORS: refusing audit after elaboration errors\"".to_string(),
        "  let env ← getEnv".to_string(),
        format!("  let thmName := ``_root_.{PCC_MEM_THEOREM_NAME}"),
        "  let some cinfo := env.find? thmName".to_string(),
        "    | throwError \"E_PCC_MISSING_THEOREM: constant not found\"".to_string(),
        "  match cinfo with".to_string(),
        "  | .thmInfo val =>".to_string(),
        "      if !val.levelParams.isEmpty then".to_string(),
        "        throwError \"E_PCC_TYPE_MISMATCH: theorem must have empty universe parameters\""
            .to_string(),
        "  | _ => throwError \"E_PCC_NOT_THEOREM: constant is not a kernel theorem\"".to_string(),
        "  let expectedType ← liftTermElabM do".to_string(),
        format!("    let stx ← `({full_prop})"),
        "    let e ← Term.elabType stx".to_string(),
        "    Term.synthesizeSyntheticMVarsNoPostponing".to_string(),
        "    instantiateMVars e".to_string(),
        "  let typeOk ← liftTermElabM do".to_string(),
        "    withReducible <| isDefEq cinfo.type expectedType".to_string(),
        "  if !typeOk then".to_string(),
        "    throwError \"E_PCC_TYPE_MISMATCH: ConstantInfo.type does not match consumer proposition\""
            .to_string(),
        "  let axioms ← Lean.collectAxioms thmName".to_string(),
        "  let isAllDigits (part : String) : Bool :=".to_string(),
        "    !part.isEmpty && part.toList.all Char.isDigit".to_string(),
        format!("  let consumerAxPfx := \"{PCC_MEM_THEOREM_NAME}._native.bv_decide.ax_\""),
        "  let isConsumerBvAx (s : String) : Bool :=".to_string(),
        "    if s.startsWith consumerAxPfx then".to_string(),
        "      let tail := (s.drop consumerAxPfx.length).toString".to_string(),
        "      match tail.splitOn \"_\" with".to_string(),
        "      | [a, b] => isAllDigits a && isAllDigits b".to_string(),
        "      | _ => false".to_string(),
        "    else false".to_string(),
        format!("  let exactLibAxioms : List String := {exact_list_literal}"),
        "  let allowed (ax : Name) : Bool :=".to_string(),
        "    let s := ax.toString".to_string(),
        allowed_expr,
        "  let forbidden := axioms.filter (fun ax => !allowed ax)".to_string(),
        "  if !forbidden.isEmpty then".to_string(),
        "    let fStr := String.intercalate \", \" (forbidden.toList.map Name.toString)"
            .to_string(),
        "    throwError \"E_PCC_FORBIDDEN_AXIOM: [{fStr}]\"".to_string(),
        "  let axList := String.intercalate \",\" (axioms.toList.map Name.toString)".to_string(),
        format!("  IO.println s!\"{PCC_AUDIT_NONCE_PREFIX}{audit_nonce}:{stmt_blake3}:[{{axList}}]\""),
        "end NobleMemPccAudit".to_string(),
        String::new(),
    ]
}

/// Compile-time validated bounded memory proof scope (`R36-P2-3`).
///
/// Private fields + fallible constructor guarantee that NO caller (internal or external library
/// consumer) can ever render a bounded Lean memory theorem with:
/// - empty `bounded_lengths` on a looping function (silently defaulting to `[0, 1, 2, 4]`),
/// - non-empty `bounded_lengths` on a loop-free function,
/// - duplicate or `> MAX_MEM_BOUNDED_LENGTH_CASES` bounded lengths,
/// - `max_unroll > MAX_MEM_UNROLL` or any `length > max_unroll` (which would cause
///   `NobleMemSem.evalMemForLoopAux` to silently truncate iterations), or
/// - an unconstrained/unquantified variable or out-of-range constant loop bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedBoundedMemScope<'a> {
    ssa_fn: &'a PccMemFunction,
    bounded_lengths: Vec<u64>,
    max_unroll: usize,
}

impl<'a> ValidatedBoundedMemScope<'a> {
    /// Validate `(ssa_fn, bounded_lengths, max_unroll)` fail-closed and return a proof-carrying
    /// scope witness bound to `ssa_fn`.
    pub fn new(
        ssa_fn: &'a PccMemFunction,
        bounded_lengths: &[u64],
        max_unroll: usize,
    ) -> Result<Self, PccElfError> {
        validate_bounded_mem_loops(ssa_fn, bounded_lengths, max_unroll)?;
        if !ssa_fn.has_loop && !bounded_lengths.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                format!(
                    "loop-free function `{}` must have empty bounded_lengths (got {:?})",
                    ssa_fn.name, bounded_lengths
                ),
            ));
        }
        Ok(Self {
            ssa_fn,
            bounded_lengths: bounded_lengths.to_vec(),
            max_unroll,
        })
    }

    pub fn ssa_fn(&self) -> &'a PccMemFunction {
        self.ssa_fn
    }

    pub fn bounded_lengths(&self) -> &[u64] {
        &self.bounded_lengths
    }

    pub const fn max_unroll(&self) -> usize {
        self.max_unroll
    }
}

/// Constructs the 100% consumer-owned Lean 4.35 bounded verification module with a per-run
/// cryptographic nonce, constructive per-clause entry-inhabitation witnesses
/// (`pcc_mem_entry_inhabited_<k>`), explicit saved return-address slot `(init.rsp0, 8#64)`
/// separation, and statement BLAKE3 commitment (`NOBLE_PCC_AUDIT_OK:<nonce>:<stmt_blake3>:[...]`).
///
/// Requires a compile-time [`ValidatedBoundedMemScope`] so NO public caller can ever render a
/// truncated-evaluator or silently-defaulted bounded theorem (`R36-P2-3`).
/// Returns `Ok((lean_source, stmt_blake3))`, failing closed with `E_PCC_MEM_VACUOUS_ENTRY_FRAME`
/// if ANY bounded clause has unsatisfiable or overflowing entry preconditions (`R35-P1-1`,
/// `R36-P1-1`, `R36-P1-3`).
pub fn render_mem_btv_lean_module_with_nonce(
    text_bytes: &[u8],
    scope: &ValidatedBoundedMemScope<'_>,
    fuel: usize,
    audit_nonce: &str,
) -> Result<(String, String), PccElfError> {
    if fuel == 0 || fuel > MAX_MEM_FUEL {
        return Err(PccElfError::new(
            "E_PCC_FUEL_INVALID",
            format!("fuel {fuel} must be in 1..={MAX_MEM_FUEL}"),
        ));
    }
    let ssa_fn = scope.ssa_fn();
    let bounded_lengths = scope.bounded_lengths();
    let max_unroll = scope.max_unroll();
    let byte_list = emit_lean_byte_list(text_bytes);
    let prog_term = emit_lean_mem_program(ssa_fn, max_unroll);
    let stack_bound_bytes = derive_scalar_stack_bound_bytes(text_bytes)?;

    let cases: Vec<Option<u64>> = if ssa_fn.has_loop {
        bounded_lengths.iter().copied().map(Some).collect()
    } else {
        vec![None]
    };

    let mut clauses: Vec<BoundedMemClause> = Vec::with_capacity(cases.len());
    for (clause_idx, &bound) in cases.iter().enumerate() {
        clauses.push(build_single_mem_clause_prop(
            clause_idx,
            &byte_list,
            &prog_term,
            ssa_fn,
            bound,
            stack_bound_bytes,
            fuel,
        )?);
    }

    let full_prop = clauses
        .iter()
        .map(|c| c.prop.as_str())
        .chain(clauses.iter().map(|c| c.inhabitation_prop.as_str()))
        .collect::<Vec<_>>()
        .join(" ∧ ");
    let stmt_blake3 = blake3::hash(full_prop.as_bytes()).to_hex().to_string();

    let total_conjuncts = clauses.len() * 2;
    let placeholders = vec!["?_"; total_conjuncts].join(", ");
    let mut proof_lines = vec![format!("  refine ⟨{placeholders}⟩")];
    for clause in &clauses {
        let h_names: Vec<String> = (0..clause.hyp_count).map(|i| format!("h{i}")).collect();
        proof_lines.push(format!(
            "  · intro init stackMem0 {}",
            h_names.join(" ")
        ));
        proof_lines.push("    noble_mem_btv_stack_aware".to_string());
    }
    for clause_idx in 0..clauses.len() {
        proof_lines.push(format!("  · exact pcc_mem_entry_inhabited_{clause_idx}"));
    }

    let mut lines = vec![
        "import Lean".to_string(),
        "import Std.Tactic.BVDecide".to_string(),
        "import NobleMemSem".to_string(),
        "import X86_64MemSem".to_string(),
        String::new(),
    ];
    for clause in &clauses {
        lines.push(clause.inhabitation_thm_decl.clone());
        lines.push(String::new());
    }
    lines.push("set_option maxHeartbeats 1600000 in".to_string());
    lines.push(format!("theorem {PCC_MEM_THEOREM_NAME} :"));
    lines.push(format!("    {full_prop} := by"));
    lines.extend(proof_lines);
    lines.extend(emit_mem_pcc_audit_section(
        &full_prop,
        audit_nonce,
        &stmt_blake3,
        ProofMode::Bounded,
    ));
    Ok((lines.join("\n"), stmt_blake3))
}

pub fn render_mem_btv_lean_module(
    text_bytes: &[u8],
    scope: &ValidatedBoundedMemScope<'_>,
    fuel: usize,
) -> Result<String, PccElfError> {
    render_mem_btv_lean_module_with_nonce(
        text_bytes,
        scope,
        fuel,
        "00000000000000000000000000000000",
    )
    .map(|(src, _)| src)
}

/// Returns `true` iff any `ForLoop` appears nested inside another `ForLoop`'s body (including
/// through `Ite` branches) (`R36-P1-2`).
///
/// Unbounded memory proof modes lower `MemProgram` with `maxUnroll = 0` and lift only a single
/// outer loop via `evalIterN`; any nested inner loop would otherwise silently truncate to 0
/// iterations and MUST fail closed with `E_PCC_MEM_NESTED_LOOP_UNSUPPORTED`.
pub fn has_nested_loop(stmts: &[PccMemStmt]) -> bool {
    fn visit(stmts: &[PccMemStmt], inside_loop: bool) -> bool {
        for stmt in stmts {
            match stmt {
                PccMemStmt::ForLoop {
                    iter_var: _,
                    bound: _,
                    acc_inits: _,
                    body,
                    acc_yields: _,
                    final_dsts: _,
                } => {
                    if inside_loop || visit(body, true) {
                        return true;
                    }
                }
                PccMemStmt::Ite {
                    dst: _,
                    cond: _,
                    then_stmts,
                    then_yield: _,
                    else_stmts,
                    else_yield: _,
                } => {
                    if visit(then_stmts, inside_loop) || visit(else_stmts, inside_loop) {
                        return true;
                    }
                }
                PccMemStmt::Bin {
                    dst: _,
                    op: _,
                    lhs: _,
                    rhs: _,
                }
                | PccMemStmt::Neg { dst: _, arg: _ }
                | PccMemStmt::BufLoadU8 {
                    dst: _,
                    base: _,
                    idx: _,
                }
                | PccMemStmt::BufStoreU8 {
                    base: _,
                    idx: _,
                    val: _,
                }
                | PccMemStmt::BufLoad {
                    dst: _,
                    base: _,
                    idx: _,
                }
                | PccMemStmt::BufStore {
                    base: _,
                    idx: _,
                    val: _,
                }
                | PccMemStmt::SliceLoadU8 {
                    dst: _,
                    base: _,
                    len: _,
                    idx: _,
                }
                | PccMemStmt::SliceStoreU8 {
                    base: _,
                    len: _,
                    idx: _,
                    val: _,
                }
                | PccMemStmt::SliceLoad {
                    dst: _,
                    base: _,
                    len: _,
                    idx: _,
                }
                | PccMemStmt::SliceStore {
                    base: _,
                    len: _,
                    idx: _,
                    val: _,
                } => {}
            }
        }
        false
    }
    visit(stmts, false)
}

/// Derives `UnboundedLoopSpec` data-only metadata from a parsed `PccMemFunction` using exact
/// checked `u128` extent arithmetic (`R35-P1-1`, `R36-P1-2`, `R36-P1-3`).
pub fn derive_unbounded_loop_spec(ssa_fn: &PccMemFunction) -> Result<UnboundedLoopSpec, PccElfError> {
    let actual_has_loop = noble_ssa::pcc_ssa::ast_has_loop(&ssa_fn.stmts);
    if ssa_fn.has_loop != actual_has_loop {
        return Err(PccElfError::new(
            "E_PCC_MEM_INVALID_AST_INVARIANT",
            format!(
                "function `{}` has inconsistent has_loop flag ({}) vs AST loop presence ({actual_has_loop})",
                ssa_fn.name, ssa_fn.has_loop
            ),
        ));
    }
    if has_nested_loop(&ssa_fn.stmts) {
        return Err(PccElfError::new(
            "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED",
            format!(
                "function `{}` contains nested source loops, which are unsupported in unbounded memory proof modes",
                ssa_fn.name
            ),
        ));
    }
    if !ssa_fn.has_loop {
        return Err(PccElfError::new(
            "E_PCC_UNBOUNDED_UNSUPPORTED",
            format!(
                "function `{}` has no loop; use loop-free / bounded mode instead",
                ssa_fn.name
            ),
        ));
    }
    let bp = ssa_fn.loop_bound_param.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_UNBOUNDED_UNSUPPORTED",
            format!(
                "function `{}` loop bound is not a scalar i64 parameter",
                ssa_fn.name
            ),
        )
    })?;
    // R38-P2-4: Bounds-check `bp` and enforce `I64` kind before indexing `ssa_fn.params[bp]`.
    let Some(bp_param) = ssa_fn.params.get(bp) else {
        return Err(PccElfError::new(
            "E_PCC_MEM_INVALID_AST_INVARIANT",
            format!(
                "function `{}` has out-of-bounds loop_bound_param index {bp} (params len = {})",
                ssa_fn.name,
                ssa_fn.params.len()
            ),
        ));
    };
    if bp_param.kind != PccMemParamKind::I64 {
        return Err(PccElfError::new(
            "E_PCC_MEM_INVALID_AST_INVARIANT",
            format!(
                "function `{}` loop_bound_param `{}` (id {bp}) has non-I64 kind {:?}",
                ssa_fn.name, bp_param.name, bp_param.kind
            ),
        ));
    }
    let loop_bound_param = bp_param.name.clone();

    // R38-P1-3: Validate exact scaled static extents across ALL active buffers (BOTH read-only AND
    // written, BOTH `BufU8` AND `BufWord64`), rejecting any static overflow or `LoopBoundParam`
    // mismatch cleanly with `E_PCC_MEM_VACUOUS_ENTRY_FRAME`.
    for p in &ssa_fn.params {
        let PccMemParam {
            id: _,
            name,
            kind,
            read: _,
            written: _,
            max_const_elem_idx,
            has_dynamic_idx: _,
            max_const_slice_base_elems,
            const_idx_overflow,
        } = p;
        if *const_idx_overflow {
            return Err(PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` buffer param `{name}` constant slice base + index overflows u64",
                    ssa_fn.name
                ),
            ));
        }
        let stride: u128 = match kind {
            PccMemParamKind::BufU8 => 1,
            PccMemParamKind::BufWord64 => 8,
            PccMemParamKind::I64 => continue,
        };
        if let Some(m) = *max_const_elem_idx {
            let elems = u128::from(m) + 1u128;
            let bytes = elems * stride;
            if bytes > u128::from(u64::MAX) {
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` buffer param `{name}` static extent ({elems} elems * stride {stride} = {bytes} bytes) overflows u64",
                        ssa_fn.name
                    ),
                ));
            }
        }
        if *max_const_slice_base_elems > 0 {
            let base_bytes = u128::from(*max_const_slice_base_elems) * stride;
            if base_bytes > u128::from(u64::MAX) {
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` buffer param `{name}` constant slice base ({max_const_slice_base_elems} elems * stride {stride} = {base_bytes} bytes) overflows u64",
                        ssa_fn.name
                    ),
                ));
            }
        }
    }

    let mut per_buf_static_elems: BTreeMap<usize, u128> = BTreeMap::new();
    let mut dynamic_buf_ids: BTreeSet<usize> = BTreeSet::new();
    for access in &ssa_fn.accesses {
        let PccMemAccessSummary {
            buf_param_id,
            is_write: _,
            elem_stride: _,
            origin,
        } = access;
        let Some(param) = ssa_fn.params.get(*buf_param_id) else {
            return Err(PccElfError::new(
                "E_PCC_MEM_INVALID_AST_INVARIANT",
                format!(
                    "function `{}` access references out-of-bounds buf_param_id {buf_param_id} (params len = {})",
                    ssa_fn.name,
                    ssa_fn.params.len()
                ),
            ));
        };
        let stride: u128 = match param.kind {
            PccMemParamKind::BufU8 => 1,
            PccMemParamKind::BufWord64 => 8,
            PccMemParamKind::I64 => {
                return Err(PccElfError::new(
                    "E_PCC_MEM_INVALID_AST_INVARIANT",
                    format!(
                        "function `{}` access references scalar I64 param `{}` (id {buf_param_id}) as a buffer",
                        ssa_fn.name, param.name
                    ),
                ));
            }
        };
        match origin {
            PccMemAccessOrigin::Const { elem_idx } => {
                let elems = u128::from(*elem_idx) + 1u128;
                let bytes = elems * stride;
                if bytes > u128::from(u64::MAX) {
                    return Err(PccElfError::new(
                        "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                        format!(
                            "function `{}` buffer param `{}` static access ({elems} elems * stride {stride} = {bytes} bytes) overflows u64",
                            ssa_fn.name, param.name
                        ),
                    ));
                }
                let entry = per_buf_static_elems.entry(*buf_param_id).or_insert(0);
                *entry = (*entry).max(elems);
            }
            PccMemAccessOrigin::ScalarParam {
                param_id: _,
                offset_elems,
            } => {
                let elems = 16u128 + u128::from(*offset_elems);
                let bytes = elems * stride;
                if bytes > u128::from(u64::MAX) {
                    return Err(PccElfError::new(
                        "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                        format!(
                            "function `{}` buffer param `{}` scalar-param access ({elems} elems * stride {stride} = {bytes} bytes) overflows u64",
                            ssa_fn.name, param.name
                        ),
                    ));
                }
                let entry = per_buf_static_elems.entry(*buf_param_id).or_insert(0);
                *entry = (*entry).max(elems);
            }
            PccMemAccessOrigin::LoopIv {
                bound,
                offset_elems,
            } => match bound {
                PccMemLoopBound::Literal(k) => {
                    let stride_u64 = stride as u64;
                    let bytes = core_checked_loop_iter_extent_bytes(
                        *k,
                        *offset_elems,
                        stride_u64,
                        u64::MAX,
                    )
                    .map_err(|_| {
                        PccElfError::new(
                            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                            format!(
                                "function `{}` buffer param `{}` literal loop-iv extent (k={k}, offset={offset_elems}, stride={stride}) overflows u64",
                                ssa_fn.name, param.name
                            ),
                        )
                    })?;
                    let entry = per_buf_static_elems.entry(*buf_param_id).or_insert(0);
                    *entry = (*entry).max(u128::from(bytes / stride_u64));
                }
                PccMemLoopBound::Param(pid) => {
                    if *pid != bp {
                        return Err(PccElfError::new(
                            "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                            format!(
                                "function `{}` buffer param `{}` loop-iv references param id {pid} != quantified loop_bound_param {bp}",
                                ssa_fn.name, param.name
                            ),
                        ));
                    }
                    dynamic_buf_ids.insert(*buf_param_id);
                    let _ = core_checked_const_access_end_bytes(
                        *offset_elems,
                        0,
                        stride as u64,
                        u64::MAX,
                    )
                    .map_err(|_| {
                        PccElfError::new(
                            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                            format!(
                                "function `{}` buffer param `{}` dynamic loop offset ({offset_elems} elems * stride {stride}) overflows u64",
                                ssa_fn.name, param.name
                            ),
                        )
                    })?;
                }
            },
            PccMemAccessOrigin::MonotoneLoopAcc {
                bound,
                offset_elems,
            } => match bound {
                PccMemLoopBound::Literal(k) => {
                    // R40-P1-4: Delegated directly to Verus-verified `checked_monotone_loop_acc_extent_bytes`.
                    let stride_u64 = stride as u64;
                    let bytes = core_checked_monotone_loop_acc_extent_bytes(
                        *k,
                        *offset_elems,
                        stride_u64,
                        u64::MAX,
                    )
                    .map_err(|_| {
                        PccElfError::new(
                            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                            format!(
                                "function `{}` buffer param `{}` literal monotone-acc extent (k={k}, offset={offset_elems}, stride={stride}) overflows u64",
                                ssa_fn.name, param.name
                            ),
                        )
                    })?;
                    let entry = per_buf_static_elems.entry(*buf_param_id).or_insert(0);
                    *entry = (*entry).max(u128::from(bytes / stride_u64));
                }
                PccMemLoopBound::Param(pid) => {
                    if *pid != bp {
                        return Err(PccElfError::new(
                            "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                            format!(
                                "function `{}` buffer param `{}` monotone-acc references param id {pid} != quantified loop_bound_param {bp}",
                                ssa_fn.name, param.name
                            ),
                        ));
                    }
                    dynamic_buf_ids.insert(*buf_param_id);
                    let _ = core_checked_const_access_end_bytes(
                        *offset_elems,
                        0,
                        stride as u64,
                        u64::MAX,
                    )
                    .map_err(|_| {
                        PccElfError::new(
                            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                            format!(
                                "function `{}` buffer param `{}` dynamic loop offset ({offset_elems} elems * stride {stride}) overflows u64",
                                ssa_fn.name, param.name
                            ),
                        )
                    })?;
                }
            },
            PccMemAccessOrigin::LoopBoundParam {
                param_id,
                offset_elems,
            } => {
                if *param_id != bp {
                    return Err(PccElfError::new(
                        "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                        format!(
                            "function `{}` buffer param `{}` indexes by loop_bound_param id {param_id} != quantified loop_bound_param {bp}",
                            ssa_fn.name, param.name
                        ),
                    ));
                }
                return Err(PccElfError::new(
                    "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                    format!(
                        "function `{}` buffer param `{}` indexes directly by loop_bound_param (id {param_id}, expected {bp}, offset {offset_elems}), which exceeds unbounded `[base, base + n)` frame",
                        ssa_fn.name, param.name
                    ),
                ));
            }
        }
    }

    let mut writable_words_u128: u128 = 0;
    for p in ssa_fn
        .params
        .iter()
        .filter(|p| p.kind == PccMemParamKind::BufWord64 && p.written)
    {
        let from_param = p.max_const_elem_idx.map(|m| u128::from(m) + 1u128);
        let from_accesses = match per_buf_static_elems.get(&p.id).copied() {
            Some(0) if dynamic_buf_ids.contains(&p.id) => None,
            other => other,
        };
        let elems_u128 = match (from_param, from_accesses) {
            (Some(a), Some(b)) => a.max(b),
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => 1u128,
        };
        writable_words_u128 = writable_words_u128.checked_add(elems_u128).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` writable BufWord64 word count overflows u128",
                    ssa_fn.name
                ),
            )
        })?;
    }
    let out_bytes_u128 = writable_words_u128.checked_mul(8).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` writable BufWord64 byte extent overflows u128",
                ssa_fn.name
            ),
        )
    })?;
    if out_bytes_u128
        .checked_add(8)
        .is_none_or(|s| s > (1u128 << 64))
    {
        return Err(PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` writable BufWord64 byte extent ({out_bytes_u128} bytes) leaves < 8 bytes for saved return-address slot `(init.rsp0, 8#64)`",
                ssa_fn.name
            ),
        ));
    }
    let writable_words = usize::try_from(writable_words_u128).map_err(|_| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` writable BufWord64 word count ({writable_words_u128}) overflows usize",
                ssa_fn.name
            ),
        )
    })?;
    Ok(UnboundedLoopSpec {
        loop_bound_param,
        max_admissible_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
        max_admissible_len_str: Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN.to_string()),
        writable_words,
        invariant_kind: PCC_UNBOUNDED_INVARIANT_KIND.to_string(),
    })
}

fn checked_unbounded_out_bytes(
    ssa_fn_name: &str,
    writable_words: usize,
    stack_bound_bytes: u64,
) -> Result<u64, PccElfError> {
    let words_u64 = u64::try_from(writable_words).map_err(|_| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!("function `{ssa_fn_name}` writable_words ({writable_words}) overflows u64"),
        )
    })?;
    let out_bytes = words_u64.checked_mul(8).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!("function `{ssa_fn_name}` writable_words ({writable_words}) * 8 overflows u64"),
        )
    })?;
    let stack_arena_len = stack_bound_bytes.checked_add(8).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{ssa_fn_name}` static stack bound ({stack_bound_bytes}) + 8 overflows u64"
            ),
        )
    })?;
    if u128::from(out_bytes) + u128::from(stack_arena_len) > (1u128 << 64) {
        return Err(PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{ssa_fn_name}` out_bytes ({out_bytes}) leaves < {stack_arena_len} bytes for callee stack arena + return-address slot"
            ),
        ));
    }
    Ok(out_bytes)
}

/// Shared stack+return-slot safety predicate expression (`R37-P1-1`) placed BOTH inside the
/// universal antecedent of every unbounded theorem AND inside its constructive existential
/// inhabitation witness (`pcc_mem_unbounded_entry_inhabited`).
fn build_unbounded_slot_safe_expr(stack_range: &str, out_range: &str, in_range: &str) -> String {
    format!(
        "(NobleMemSem.noWrapB {stack_range} = true ∧ NobleMemSem.rangesDisjointB {stack_range} {out_range} = true ∧ NobleMemSem.rangesDisjointB {stack_range} {in_range} = true)"
    )
}

/// Builds the shared `slot_safe_expr`, constructive Lean inhabitation proposition, and proof
/// theorem for unbounded modes using `X86_64LoopInv.unboundedPrecond` with explicit stack+return
/// slot separation from BOTH `(init.rsi, out_bytes#64)` AND `(init.rdi, n)` (`R36-P1-3`, `R37-P1-1`).
fn build_unbounded_slot_safe_and_inhabitation(
    ssa_fn_name: &str,
    out_bytes: u64,
    stack_bound_bytes: u64,
) -> Result<(String, String, String), PccElfError> {
    let (stack_range, _stack_arena_len) =
        format_stack_arena_range_lean(ssa_fn_name, stack_bound_bytes)?;
    let out_range = format!("(init.rsi, {out_bytes}#64)");
    let slot_safe_expr = build_unbounded_slot_safe_expr(&stack_range, &out_range, "(init.rdi, n)");
    let witness_rsp0 = out_bytes.checked_add(stack_bound_bytes).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{ssa_fn_name}` witness rsp0 ({out_bytes} + {stack_bound_bytes}) overflows u64"
            ),
        )
    })?;
    if out_bytes > 0 && witness_rsp0 <= u64::MAX - 8 {
        let _ = core_checked_stack_arena_range(witness_rsp0, stack_bound_bytes).map_err(|err| {
            PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{ssa_fn_name}` unbounded witness stack arena failed checked_stack_arena_range: {err:?}"
                ),
            )
        })?;
    }
    let inhabitation_prop = format!(
        "(∃ (init : X86_64MemSem.MemAbiInitState) (n : BitVec 64), X86_64LoopInv.unboundedPrecond init n {out_bytes}#64 ∧ {slot_safe_expr})"
    );
    let thm_decl = format!(
        "theorem pcc_mem_unbounded_entry_inhabited :\n    {inhabitation_prop} :=\n  ⟨{{ rdi := 0#64, rsi := 0#64, rdx := 0#64, rcx := 0#64, rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64, rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64, rsp0 := {witness_rsp0}#64, retAddr := 0#64, zf0 := none, sf0 := none, of0 := none, cf0 := none, mem0 := fun _ => 0, readable := [(0#64, 0#64)] }}, 0#64, ⟨rfl, by decide, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩"
    );
    Ok((slot_safe_expr, inhabitation_prop, thm_decl))
}

struct UnboundedLeanModuleSpec<'a> {
    imports: &'a [&'a str],
    inhabitation_thm: String,
    options: &'a [&'a str],
    full_prop: String,
    have_stmt: String,
    tactic: &'a str,
    discharge_lines: &'a [&'a str],
    audit_nonce: &'a str,
    mode: ProofMode,
}

fn render_unbounded_lean_module_common(spec: UnboundedLeanModuleSpec<'_>) -> (String, String) {
    let stmt_blake3 = blake3::hash(spec.full_prop.as_bytes()).to_hex().to_string();
    let mut lines: Vec<String> = spec.imports.iter().map(|s| format!("import {s}")).collect();
    lines.push(String::new());
    lines.push(spec.inhabitation_thm);
    lines.push(String::new());
    lines.extend(spec.options.iter().map(|s| (*s).to_string()));
    lines.push(format!("theorem {PCC_MEM_THEOREM_NAME} :"));
    lines.push(format!("    {} := by", spec.full_prop));
    lines.push("  refine ⟨?_, ?_⟩".to_string());
    lines.push(format!("  · {}", spec.have_stmt));
    lines.push(format!("      {}", spec.tactic));
    lines.extend(spec.discharge_lines.iter().map(|s| (*s).to_string()));
    lines.push("  · exact pcc_mem_unbounded_entry_inhabited".to_string());
    lines.extend(emit_mem_pcc_audit_section(
        &spec.full_prop,
        spec.audit_nonce,
        &stmt_blake3,
        spec.mode,
    ));
    (lines.join("\n"), stmt_blake3)
}

/// Constructs the 100% consumer-owned Lean 4.35 stack-aware unbounded `∀n < 2^62` inductive
/// loop-invariant module directly against `X86_64LoopInv.memAbiRefinesUnboundedStackAware`.
pub fn render_unbounded_mem_btv_lean_module_with_nonce(
    text_bytes: &[u8],
    ssa_fn: &PccMemFunction,
    audit_nonce: &str,
) -> Result<(String, String), PccElfError> {
    let spec = derive_unbounded_loop_spec(ssa_fn)?;
    let byte_list = emit_lean_byte_list(text_bytes);
    let prog_term = emit_lean_mem_program(ssa_fn, 0);
    let stack_bound_bytes = derive_scalar_stack_bound_bytes(text_bytes)?;
    let out_bytes =
        checked_unbounded_out_bytes(&ssa_fn.name, spec.writable_words, stack_bound_bytes)?;
    let stack_arena_len = stack_bound_bytes.checked_add(8).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` static stack bound ({stack_bound_bytes} bytes) + 8-byte return slot overflows u64",
                ssa_fn.name
            ),
        )
    })?;
    let witness_rsp0 = out_bytes.checked_add(stack_bound_bytes).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` witness rsp0 ({out_bytes} + {stack_bound_bytes}) overflows u64",
                ssa_fn.name
            ),
        )
    })?;
    let stack_range_exact = format!("(init.rsp0 - {stack_bound_bytes}#64, {stack_arena_len}#64)");
    let inhabitation_prop = format!(
        "(∃ (init : X86_64MemSem.MemAbiInitState) (n : BitVec 64), X86_64LoopInv.unboundedPrecond init n {out_bytes}#64 ∧ NobleMemSem.noWrapB {stack_range_exact} = true ∧ NobleMemSem.rangesDisjointB {stack_range_exact} (init.rdi, n) = true ∧ NobleMemSem.rangesDisjointB {stack_range_exact} (init.rsi, {out_bytes}#64) = true)"
    );
    let inhabitation_thm = format!(
        "theorem pcc_mem_unbounded_entry_inhabited :\n    {inhabitation_prop} :=\n  ⟨{{ rdi := 0#64, rsi := 0#64, rdx := 0#64, rcx := 0#64, rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64, rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64, rsp0 := {witness_rsp0}#64, retAddr := 0#64, zf0 := none, sf0 := none, of0 := none, cf0 := none, mem0 := fun _ => 0, readable := [(0#64, 0#64)] }}, 0#64, ⟨rfl, by decide, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩"
    );
    let full_prop = format!(
        "(X86_64LoopInv.memAbiRefinesUnboundedStackAware {byte_list} (X86_64LoopInv.evalMemProgramUnboundedSpec {prog_term}) (fun init => [(init.rsi, {out_bytes}#64)]) {out_bytes}#64 {stack_bound_bytes} (X86_64LoopInv.linearFuel 32 64)) ∧ {inhabitation_prop}"
    );
    Ok(render_unbounded_lean_module_common(UnboundedLeanModuleSpec {
        imports: &["Lean", "Std.Tactic.BVDecide", "NobleMemSem", "X86_64MemSem", "X86_64LoopInv"],
        inhabitation_thm,
        options: &["set_option maxRecDepth 4096 in", "set_option maxHeartbeats 1600000 in"],
        full_prop,
        have_stmt: format!("have hRef : X86_64LoopInv.memAbiRefinesUnboundedProg {byte_list} {prog_term} {out_bytes}#64 (X86_64LoopInv.linearFuel 32 64) := by"),
        tactic: "unbounded_loop_btv_prove",
        discharge_lines: &["    exact X86_64LoopInv.memAbiRefinesUnbounded_to_stackAware hRef rfl"],
        audit_nonce,
        mode: ProofMode::Unbounded,
    }))
}

/// Constructs the 100% consumer-owned Lean 4.35 pure-kernel AVX2 unbounded `∀n < 2^62` module.
pub fn render_avx2_unbounded_mem_btv_lean_module_with_nonce(
    text_bytes: &[u8],
    ssa_fn: &PccMemFunction,
    audit_nonce: &str,
) -> Result<(String, String), PccElfError> {
    let spec = derive_unbounded_loop_spec(ssa_fn)?;
    let byte_list = emit_lean_byte_list(text_bytes);
    let prog_term = emit_lean_mem_program(ssa_fn, 0);
    let stack_bound_bytes = derive_vector_stack_bound_bytes(text_bytes)?;
    let out_bytes =
        checked_unbounded_out_bytes(&ssa_fn.name, spec.writable_words, stack_bound_bytes)?;
    let (slot_safe_expr, inhabitation_prop, inhabitation_thm) =
        build_unbounded_slot_safe_and_inhabitation(&ssa_fn.name, out_bytes, stack_bound_bytes)?;
    let full_prop = format!(
        "(∀ (init : X86_64MemSem.MemAbiInitState) (ymmInit : X86_64Avx2Sem.YmmReg → X86_64Avx2Sem.Ymm) (n : BitVec 64), X86_64LoopInv.unboundedPrecond init n {out_bytes}#64 → {slot_safe_expr} → ∃ post, X86_64Avx2Sem.execX86Avx2Abi {byte_list} [(init.rsi, {out_bytes}#64)] (X86_64Avx2Sem.avx2LinearFuel 64 24 n.toNat) {{ base := init, ymmInit := ymmInit }} = some post ∧ post.rax = (X86_64LoopInv.evalMemProgramUnboundedSpec {prog_term} init n).1 ∧ (∀ addr : BitVec 64, post.mem addr = (X86_64LoopInv.evalMemProgramUnboundedSpec {prog_term} init n).2 addr) ∧ NobleMemSem.memFramePreserved init.mem0 post.mem [(init.rsi, {out_bytes}#64)] ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧ post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧ post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧ post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr) ∧ {inhabitation_prop}"
    );
    Ok(render_unbounded_lean_module_common(UnboundedLeanModuleSpec {
        imports: &["Lean", "NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem"],
        inhabitation_thm,
        options: &["set_option maxHeartbeats 1600000 in"],
        full_prop,
        have_stmt: format!("have hRef : X86_64Avx2Sem.memAbiRefinesAvx2UnboundedProg {byte_list} {prog_term} {out_bytes}#64 (X86_64Avx2Sem.avx2LinearFuel 64 24) := by"),
        tactic: "avx2_nibble_lut_btv_prove",
        discharge_lines: &["    intro init ymmInit n hpre _hslot", "    exact hRef init ymmInit n hpre"],
        audit_nonce,
        mode: ProofMode::Avx2Unbounded,
    }))
}

/// Constructs the 100% consumer-owned Lean 4.35 pure-kernel AVX-512BW unbounded `∀n < 2^62` module.
pub fn render_avx512_unbounded_mem_btv_lean_module_with_nonce(
    text_bytes: &[u8],
    ssa_fn: &PccMemFunction,
    audit_nonce: &str,
) -> Result<(String, String), PccElfError> {
    let spec = derive_unbounded_loop_spec(ssa_fn)?;
    let byte_list = emit_lean_byte_list(text_bytes);
    let prog_term = emit_lean_mem_program(ssa_fn, 0);
    let stack_bound_bytes = derive_vector_stack_bound_bytes(text_bytes)?;
    let out_bytes =
        checked_unbounded_out_bytes(&ssa_fn.name, spec.writable_words, stack_bound_bytes)?;
    let (slot_safe_expr, inhabitation_prop, inhabitation_thm) =
        build_unbounded_slot_safe_and_inhabitation(&ssa_fn.name, out_bytes, stack_bound_bytes)?;
    let full_prop = format!(
        "(∀ (init : X86_64MemSem.MemAbiInitState) (zmmInit : X86_64Avx2Sem.YmmReg → X86_64Avx2Sem.Zmm) (kInit : X86_64Avx2Sem.KReg → BitVec 64) (n : BitVec 64), X86_64LoopInv.unboundedPrecond init n {out_bytes}#64 → {slot_safe_expr} → ∃ post, X86_64Avx2Sem.execX86Avx2Abi {byte_list} [(init.rsi, {out_bytes}#64)] (X86_64Avx2Sem.avx512LinearFuel 96 32 n.toNat) {{ base := init, ymmInit := fun r => BitVec.extractLsb' 0 256 (zmmInit r), zmmHiInit := fun r => BitVec.extractLsb' 256 256 (zmmInit r), kInit := kInit }} = some post ∧ post.rax = (X86_64LoopInv.evalMemProgramUnboundedSpec {prog_term} init n).1 ∧ (∀ addr : BitVec 64, post.mem addr = (X86_64LoopInv.evalMemProgramUnboundedSpec {prog_term} init n).2 addr) ∧ NobleMemSem.memFramePreserved init.mem0 post.mem [(init.rsi, {out_bytes}#64)] ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧ post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧ post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧ post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr) ∧ {inhabitation_prop}"
    );
    Ok(render_unbounded_lean_module_common(UnboundedLeanModuleSpec {
        imports: &["Lean", "NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem"],
        inhabitation_thm,
        options: &["set_option maxRecDepth 4000 in", "set_option maxHeartbeats 1600000 in"],
        full_prop,
        have_stmt: format!("have hRef : X86_64Avx2Sem.memAbiRefinesAvx512UnboundedProg {byte_list} {prog_term} {out_bytes}#64 (X86_64Avx2Sem.avx512LinearFuel 96 32) := by"),
        tactic: "avx512_nibble_lut_btv_prove",
        discharge_lines: &["    intro init zmmInit kInit n hpre _hslot", "    exact hRef init zmmInit kInit n hpre"],
        audit_nonce,
        mode: ProofMode::Avx512Unbounded,
    }))
}

/// Constructs the 100% consumer-owned Lean 4.35 pure-kernel AVX-512BW RESP indexer module.
pub fn render_resp_index_avx512_mem_btv_lean_module_with_nonce(
    text_bytes: &[u8],
    ssa_fn: &PccMemFunction,
    audit_nonce: &str,
) -> Result<(String, String), PccElfError> {
    let _spec = derive_unbounded_loop_spec(ssa_fn)?;
    let byte_list = emit_lean_byte_list(text_bytes);
    let prog_term = emit_lean_mem_program(ssa_fn, 0);
    let stack_bound_bytes = derive_vector_stack_bound_bytes(text_bytes)?;
    let (stack_range, stack_arena_len) =
        format_stack_arena_range_lean(&ssa_fn.name, stack_bound_bytes)?;
    if 8u128 + u128::from(stack_arena_len) > (1u128 << 64) {
        return Err(PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` RESP witness output (8 bytes) + stack arena ({stack_arena_len} bytes) exceeds 64-bit address space",
                ssa_fn.name
            ),
        ));
    }
    let witness_rsp0 = 8u64.checked_add(stack_bound_bytes).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
            format!(
                "function `{}` RESP witness rsp0 (8 + {stack_bound_bytes}) overflows u64",
                ssa_fn.name
            ),
        )
    })?;
    if witness_rsp0 <= u64::MAX - 8 {
        let _ = core_checked_stack_arena_range(witness_rsp0, stack_bound_bytes).map_err(|err| {
            PccElfError::new(
                "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                format!(
                    "function `{}` RESP witness stack arena failed checked_stack_arena_range: {err:?}",
                    ssa_fn.name
                ),
            )
        })?;
    }
    let slot_safe_expr = build_unbounded_slot_safe_expr(
        &stack_range,
        "(init.rsi, maxOff <<< 3#64)",
        "(init.rdi, n)",
    );
    let inhabitation_prop = format!(
        "(∃ (init : X86_64MemSem.MemAbiInitState) (n maxOff : BitVec 64), X86_64RespIndexSem.respIndexPrecond init n maxOff ∧ {slot_safe_expr})"
    );
    let inhabitation_thm = format!(
        "theorem pcc_mem_unbounded_entry_inhabited :\n    {inhabitation_prop} :=\n  ⟨{{ rdi := 0#64, rsi := 0#64, rdx := 0#64, rcx := 1#64, rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64, rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64, rsp0 := {witness_rsp0}#64, retAddr := 0#64, zf0 := none, sf0 := none, of0 := none, cf0 := none, mem0 := fun _ => 0, readable := [(0#64, 0#64)] }}, 0#64, 1#64, ⟨rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩"
    );
    let full_prop = format!(
        "(∀ (init : X86_64MemSem.MemAbiInitState) (zmmInit : X86_64Avx2Sem.YmmReg → BitVec 512) (kInit : X86_64Avx2Sem.KReg → BitVec 64) (n maxOff : BitVec 64), X86_64RespIndexSem.respIndexPrecond init n maxOff → {slot_safe_expr} → ∃ post, X86_64RespIndexSem.execRespIndexAbi {byte_list} [(init.rsi, maxOff <<< 3#64)] (X86_64RespIndexSem.respIndexLinearFuel n.toNat) {{ base := init, ymmInit := fun r => BitVec.extractLsb' 0 256 (zmmInit r), zmmHiInit := fun r => BitVec.extractLsb' 256 256 (zmmInit r), kInit := kInit }} = some post ∧ post.rax = (X86_64RespIndexSem.evalMemProgramUnboundedRespSpec {prog_term} init n maxOff).1 ∧ (∀ addr : BitVec 64, post.mem addr = (X86_64RespIndexSem.evalMemProgramUnboundedRespSpec {prog_term} init n maxOff).2 addr) ∧ NobleMemSem.memFramePreserved init.mem0 post.mem [(init.rsi, maxOff <<< 3#64)] ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧ post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧ post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧ post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr) ∧ {inhabitation_prop}"
    );
    Ok(render_unbounded_lean_module_common(UnboundedLeanModuleSpec {
        imports: &["Lean", "NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem", "X86_64RespIndexSem"],
        inhabitation_thm,
        options: &["set_option maxRecDepth 4000 in", "set_option maxHeartbeats 1600000 in"],
        full_prop,
        have_stmt: format!("have hRef : X86_64RespIndexSem.memAbiRefinesRespIndexUnboundedProg {byte_list} {prog_term} X86_64RespIndexSem.respIndexLinearFuel := by"),
        tactic: "resp_index_avx512_btv_prove",
        discharge_lines: &["    intro init zmmInit kInit n maxOff hpre _hslot", "    exact hRef init zmmInit kInit n maxOff hpre"],
        audit_nonce,
        mode: ProofMode::RespIndexAvx512,
    }))
}

/// Compute the canonical domain-separated BLAKE3 digest of a `verify-mem-pcc` `.nssa` source
/// string (used by `pcc_report` to authenticate `PinnedMemProofManifest` entries, `R32 P1-B`).
pub fn compute_mem_ssa_blake3(ssa_source: &str) -> String {
    hash_pcc_ssa_source(ssa_source)
}

/// Parse a `verify-mem-pcc` `.nssa` function for offline report authority authentication
/// (`R32 P1-B`).
pub fn parse_mem_ssa_for_report(
    ssa_source: &str,
    fn_name: &str,
) -> Result<PccMemFunction, PccElfError> {
    parse_pcc_mem_ssa_function(ssa_source, fn_name)
}

/// Deterministically recompute the consumer-owned Lean `stmt_blake3` commitment for a
/// `verify-mem-pcc` entry across all 5 `ProofMode`s without invoking Lean (`R32 P1-B`).
pub fn recompute_mem_stmt_blake3(
    proof_mode: ProofMode,
    text_bytes: &[u8],
    ssa_fn: &PccMemFunction,
    bounded_lengths: &[u64],
    max_unroll: usize,
    fuel: usize,
) -> Result<String, PccElfError> {
    const DETERMINISTIC_DUMMY_NONCE: &str = "00000000000000000000000000000000";
    match proof_mode {
        ProofMode::Bounded => {
            // R37-P2-4: Validate recorded `bounded_lengths` AS SUPPLIED (never strip non-empty
            // lengths on loop-free ASTs via `compute_effective_bounded_lengths`!).
            let scope = ValidatedBoundedMemScope::new(ssa_fn, bounded_lengths, max_unroll)?;
            if fuel == 0 || fuel > MAX_MEM_FUEL {
                return Err(PccElfError::new(
                    "E_PCC_FUEL_INVALID",
                    format!("fuel {fuel} must be in 1..={MAX_MEM_FUEL}"),
                ));
            }
            let (_src, stmt_blake3) = render_mem_btv_lean_module_with_nonce(
                text_bytes,
                &scope,
                fuel,
                DETERMINISTIC_DUMMY_NONCE,
            )?;
            Ok(stmt_blake3)
        }
        ProofMode::Unbounded
        | ProofMode::Avx2Unbounded
        | ProofMode::Avx512Unbounded
        | ProofMode::RespIndexAvx512 => {
            // R38-P2-3: Unbounded receipts MUST carry empty `bounded_lengths` (fail closed instead
            // of ignoring noncanonical bounded_lengths during offline recomputation!).
            if !bounded_lengths.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "unbounded proof mode {proof_mode:?} for `{}` must have empty bounded_lengths (got {bounded_lengths:?})",
                        ssa_fn.name
                    ),
                ));
            }
            // R39-P2-6: Live unbounded verification always emits `max_unroll == 0`; reject any
            // non-zero `max_unroll` on offline unbounded receipts across all 4 unbounded modes!
            if max_unroll != 0 {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "unbounded proof mode {proof_mode:?} for `{}` must have max_unroll == 0 (got {max_unroll})",
                        ssa_fn.name
                    ),
                ));
            }
            let (_src, stmt_blake3) = match proof_mode {
                ProofMode::Unbounded => render_unbounded_mem_btv_lean_module_with_nonce(
                    text_bytes,
                    ssa_fn,
                    DETERMINISTIC_DUMMY_NONCE,
                )?,
                ProofMode::Avx2Unbounded => render_avx2_unbounded_mem_btv_lean_module_with_nonce(
                    text_bytes,
                    ssa_fn,
                    DETERMINISTIC_DUMMY_NONCE,
                )?,
                ProofMode::Avx512Unbounded => {
                    render_avx512_unbounded_mem_btv_lean_module_with_nonce(
                        text_bytes,
                        ssa_fn,
                        DETERMINISTIC_DUMMY_NONCE,
                    )?
                }
                ProofMode::RespIndexAvx512 => {
                    render_resp_index_avx512_mem_btv_lean_module_with_nonce(
                        text_bytes,
                        ssa_fn,
                        DETERMINISTIC_DUMMY_NONCE,
                    )?
                }
                ProofMode::Bounded => unreachable!("handled in ProofMode::Bounded arm"),
            };
            Ok(stmt_blake3)
        }
    }
}

/// Computes the effective bounded lengths for `ProofMode::Bounded`:
/// defaults empty lengths on looping functions to `[0, 1, 2, 4]`, and preserves non-empty
/// requested lengths verbatim without silently stripping them on loop-free functions (`R39-P2-2`)
/// so callers and `ValidatedBoundedMemScope::new` ALWAYS reject invalid lengths fail-closed.
pub fn compute_effective_bounded_lengths(
    ssa_fn: &PccMemFunction,
    requested_lengths: &[u64],
) -> Vec<u64> {
    if ssa_fn.has_loop && requested_lengths.is_empty() {
        DEFAULT_MEM_BOUNDED_LENGTHS.to_vec()
    } else {
        requested_lengths.to_vec()
    }
}

/// Validate a bounded-length case list BEFORE rendering any Lean statement (`R33 P2-2/P2-3`):
/// - When `require_non_empty` is `true`, rejects empty lists (`E_PCC_MEM_BOUNDED_LENGTHS_INVALID`)
///   so an empty scope can never silently default to a 4-case theorem on receipt ingestion.
/// - Rejects lists with length `> MAX_MEM_BOUNDED_LENGTH_CASES` (`E_PCC_MEM_BOUNDED_LENGTHS_INVALID`).
/// - Rejects duplicate entries in `lengths` (`E_PCC_MEM_BOUNDED_LENGTHS_INVALID`).
pub fn validate_mem_bounded_lengths(
    lengths: &[u64],
    require_non_empty: bool,
) -> Result<(), PccElfError> {
    if require_non_empty && lengths.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            "bounded_lengths must be non-empty for bounded-loop proof scope",
        ));
    }
    if lengths.len() > MAX_MEM_BOUNDED_LENGTH_CASES {
        return Err(PccElfError::new(
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            format!(
                "bounded_lengths count ({}) exceeds MAX_MEM_BOUNDED_LENGTH_CASES ({MAX_MEM_BOUNDED_LENGTH_CASES})",
                lengths.len()
            ),
        ));
    }
    let mut seen = BTreeSet::new();
    for &len in lengths {
        if !seen.insert(len) {
            return Err(PccElfError::new(
                "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                format!("duplicate bounded length entry `{len}` in bounded_lengths"),
            ));
        }
    }
    Ok(())
}


/// Recursively collects every `ForLoop` bound operand inside `stmts` (including nested loops
/// and loops inside `Ite` branches).
fn collect_mem_loop_bounds(stmts: &[PccMemStmt], out: &mut Vec<PccMemOperand>) {
    for stmt in stmts {
        match stmt {
            PccMemStmt::ForLoop {
                iter_var: _,
                bound,
                acc_inits: _,
                body,
                acc_yields: _,
                final_dsts: _,
            } => {
                out.push(bound.clone());
                collect_mem_loop_bounds(body, out);
            }
            PccMemStmt::Ite {
                dst: _,
                cond: _,
                then_stmts,
                then_yield: _,
                else_stmts,
                else_yield: _,
            } => {
                collect_mem_loop_bounds(then_stmts, out);
                collect_mem_loop_bounds(else_stmts, out);
            }
            PccMemStmt::Bin {
                dst: _,
                op: _,
                lhs: _,
                rhs: _,
            }
            | PccMemStmt::Neg { dst: _, arg: _ }
            | PccMemStmt::BufLoadU8 {
                dst: _,
                base: _,
                idx: _,
            }
            | PccMemStmt::BufStoreU8 {
                base: _,
                idx: _,
                val: _,
            }
            | PccMemStmt::BufLoad {
                dst: _,
                base: _,
                idx: _,
            }
            | PccMemStmt::BufStore {
                base: _,
                idx: _,
                val: _,
            }
            | PccMemStmt::SliceLoadU8 {
                dst: _,
                base: _,
                len: _,
                idx: _,
            }
            | PccMemStmt::SliceStoreU8 {
                base: _,
                len: _,
                idx: _,
                val: _,
            }
            | PccMemStmt::SliceLoad {
                dst: _,
                base: _,
                len: _,
                idx: _,
            }
            | PccMemStmt::SliceStore {
                base: _,
                len: _,
                idx: _,
                val: _,
            } => {}
        }
    }
}

/// Validates bounded-mode unroll caps and per-loop bound constraints BEFORE rendering Lean:
/// 0. Enforces case-count budget (`<= MAX_MEM_BOUNDED_LENGTH_CASES`), non-emptiness for looping
///    functions, and duplicate rejection (`E_PCC_MEM_BOUNDED_LENGTHS_INVALID`, `R33 P2-2/P2-3`).
/// 1. Enforces `max_unroll <= MAX_MEM_UNROLL` and every `n` in `eff_bounds` `<= MAX_MEM_UNROLL`
///    (`E_PCC_BOUND_TOO_LARGE`).
/// 2. For any function containing loops, requires every `n` in `eff_bounds` to satisfy
///    `n <= max_unroll` (`E_PCC_UNROLL_CAP_TOO_SMALL`) so `NobleMemSem.evalMemForLoopAux`
///    never silently truncates iterations while claiming `ProofScope::Bounded { lengths }`.
/// 3. Inspects EVERY `ForLoop` in `ssa_fn` (including nested/branch loops) and verifies that:
///    - Every variable loop bound is the exact ABI scalar `i64` parameter quantified by
///      `ssa_fn.loop_bound_param` (and within System V register params `0..4`) with non-empty
///      `eff_bounds`, and
///    - Every constant immediate loop bound satisfies `0 <= imm <= max_unroll`.
///
///    Otherwise fails closed with `E_PCC_UNBOUNDED_LOOP_PARAM`.
pub fn validate_bounded_mem_loops(
    ssa_fn: &PccMemFunction,
    eff_bounds: &[u64],
    max_unroll: usize,
) -> Result<(), PccElfError> {
    let actual_has_loop = noble_ssa::pcc_ssa::ast_has_loop(&ssa_fn.stmts);
    if ssa_fn.has_loop != actual_has_loop {
        return Err(PccElfError::new(
            "E_PCC_MEM_INVALID_AST_INVARIANT",
            format!(
                "function `{}` has inconsistent has_loop flag ({}) vs AST loop presence ({actual_has_loop})",
                ssa_fn.name, ssa_fn.has_loop
            ),
        ));
    }
    validate_mem_bounded_lengths(eff_bounds, ssa_fn.has_loop)?;
    if max_unroll > MAX_MEM_UNROLL || eff_bounds.iter().any(|&n| n > MAX_MEM_UNROLL as u64) {
        return Err(PccElfError::new(
            "E_PCC_BOUND_TOO_LARGE",
            format!("unroll/bound exceeds MAX_MEM_UNROLL ({MAX_MEM_UNROLL})"),
        ));
    }

    let mut loop_bounds = Vec::new();
    collect_mem_loop_bounds(&ssa_fn.stmts, &mut loop_bounds);
    if !ssa_fn.has_loop && loop_bounds.is_empty() {
        return Ok(());
    }

    if let Some(&bad_n) = eff_bounds.iter().find(|&&n| n > max_unroll as u64) {
        return Err(PccElfError::new(
            "E_PCC_UNROLL_CAP_TOO_SMALL",
            format!(
                "bounded length {bad_n} exceeds max_unroll ({max_unroll}); NobleMemSem loop unroll cap would silently truncate iterations"
            ),
        ));
    }

    if eff_bounds.is_empty()
        && loop_bounds
            .iter()
            .any(|b| matches!(b, PccMemOperand::Var(_)))
    {
        return Err(PccElfError::new(
            "E_PCC_UNBOUNDED_LOOP_PARAM",
            format!(
                "function `{}` contains a variable-bound loop with empty bounded_lengths",
                ssa_fn.name
            ),
        ));
    }

    for bound in &loop_bounds {
        match bound {
            PccMemOperand::Var(vid) => {
                let is_quantified_param = ssa_fn.loop_bound_param == Some(*vid)
                    && *vid < ssa_fn.params.len()
                    && *vid < 4
                    && ssa_fn.params[*vid].kind == PccMemParamKind::I64;
                if !is_quantified_param {
                    return Err(PccElfError::new(
                        "E_PCC_UNBOUNDED_LOOP_PARAM",
                        format!(
                            "function `{}` contains a loop with unconstrained bound variable id {vid} (only quantified scalar i64 loop_bound_param {:?} is bounded by eff_bounds)",
                            ssa_fn.name, ssa_fn.loop_bound_param
                        ),
                    ));
                }
            }
            PccMemOperand::Imm(imm) => {
                if *imm < 0 || (*imm as u64) > max_unroll as u64 {
                    return Err(PccElfError::new(
                        "E_PCC_UNBOUNDED_LOOP_PARAM",
                        format!(
                            "function `{}` contains a loop with constant bound {imm} outside 0..={max_unroll}",
                            ssa_fn.name
                        ),
                    ));
                }
            }
        }
    }

    Ok(())
}
