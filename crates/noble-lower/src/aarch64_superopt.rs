#![forbid(unsafe_code)]
//! Multi-ISA Typed LAP AArch64 (`ARMv8-A`) Superoptimized Flagship Kernels (`aarch64_superopt`).
//!
//! Emits optimized AArch64 machine-code implementations for Noble's 4 flagship benchmark kernels:
//! 1. `adler32_a64` — 8-byte SWAR `Mul`-weighted unrolled loop + `NMAX = 5552` deferred
//!    division-free base-`2^16` modulo-65521 reduction (`0 B` stack).
//! 2. `blake3_compress_a64` — Fully unrolled 7-round BLAKE3 compression holding 14 state words
//!    in `x0..x13` + `io` in `x14` + 2 state words in a `32 B` stack frame, with static direct
//!    `LdrU32` message schedule (zero permutation overhead).
//! 3. `levenshtein_a64` — Myers bit-parallel 64-position-per-word edit distance (`m == 0`,
//!    `m == 1`, register-resident bit-63-aligned `2 <= m <= 64`, and multi-word `W >= 2` with
//!    hardware `AddsReg` carry propagation, `64 B` stack).
//! 4. `literal_find_a64` — 8-byte SWAR 2-byte (`first` + `last`) zero-byte filter + exact middle
//!    confirmation + zero-overread scalar tail (`0 B` stack).
//!
//! **Strict Structural Invariants:**
//! - Untrusted compiler module: NEVER claims `independent_kernel_verified`.
//! - Strictly `#![forbid(unsafe_code)]`, ZERO safety-lint `#[allow(...)]`, ZERO `..` wildcards
//!   in digest/receipt/audit code, ZERO raw machine-byte arrays: every instruction is constructed
//!   as a typed [`A64Inst`] and encoded exclusively via [`crate::aarch64_typed::encode`].
//! - Every emitted kernel automatically passes:
//!   (a) Bidirectional LAP roundtrip: `decode_stream(&bytes) == Ok(insts)`.
//!   (b) Static AAPCS64 callee-saved audit: zero writes to `x18..=x30`, balanced `sp`.
//!   (c) Exact byte length, BLAKE3 digest, static stack bound, and worst-case step bound.
//! - Honest execution provenance via [`Aarch64ExecutionProvenance`]: NEVER claims native silicon
//!   on an `x86_64` host.

use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};

use noble_ssa::nssa_call_ir::Blake3Hex;
use serde::Serialize;

use crate::aarch64_lower::{
    audit_aapcs64_callee_saved, eval_a64_insts, finalize_aarch64_kernel,
    verify_a64_static_cfg_and_sp, A64EvalError, A64EvalState, A64TvMode, A64TvWitness,
    Aarch64LowerError, Aarch64LoweredKernel, Aarch64StepBound,
};
use crate::aarch64_typed::{decode_stream, encode, A64Cond, A64Inst, A64Reg};
use crate::adler32_avx512::{adler32_reference_checked, ADLER32_MAX_LEN, ADLER32_MOD};
use crate::blake3_superopt_x86::{blake3_compress_reference, BLAKE3_IV, BLAKE3_MSG_SCHEDULE};
use crate::levenshtein_superopt::{reference_levenshtein, LEVENSHTEIN_MAX_LEN};

/// Maximum admitted haystack length for `literal_find_a64` (`65,536` bytes).
pub const LITERAL_FIND_A64_MAX_LEN: u64 = 65_536;

/// Maximum admitted needle length for `literal_find_a64` (`64` bytes).
pub const LITERAL_FIND_A64_MAX_NEEDLE_LEN: u64 = 64;

/// Static stack bound for `adler32_a64` (`0 B`).
pub const ADLER32_A64_STACK_BYTES: u32 = 0;
/// Static stack bound for `blake3_compress_a64` (`32 B`, 16-byte aligned).
pub const BLAKE3_COMPRESS_A64_STACK_BYTES: u32 = 32;
/// Static stack bound for `levenshtein_a64` (`64 B`, 16-byte aligned).
pub const LEVENSHTEIN_A64_STACK_BYTES: u32 = 64;
/// Static stack bound for `literal_find_a64` (`0 B`).
pub const LITERAL_FIND_A64_STACK_BYTES: u32 = 0;

/// Domain tag for canonical BLAKE3 receipts over emitted AArch64 superopt kernels.
pub const A64_SUPEROPT_RECEIPT_DOMAIN: &str = "noble-aarch64-superopt-receipt/v1";

/// Closed enumeration of Noble's 4 flagship AArch64 superopt kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SuperoptAarch64Kernel {
    Adler32A64,
    Blake3CompressA64,
    LevenshteinA64,
    LiteralFindA64,
}

impl SuperoptAarch64Kernel {
    /// All 4 flagship AArch64 superopt kernels in canonical order.
    pub const ALL: [Self; 4] = [
        Self::Adler32A64,
        Self::Blake3CompressA64,
        Self::LevenshteinA64,
        Self::LiteralFindA64,
    ];

    /// Canonical exported symbol name.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Adler32A64 => "adler32_a64",
            Self::Blake3CompressA64 => "blake3_compress_a64",
            Self::LevenshteinA64 => "levenshtein_a64",
            Self::LiteralFindA64 => "literal_find_a64",
        }
    }

    /// Exact AAPCS64 C ABI signature.
    pub const fn abi_signature(self) -> &'static str {
        match self {
            Self::Adler32A64 => {
                "int64_t adler32_a64(uint8_t *ctx, const uint8_t *io, int64_t init, int64_t len)"
            }
            Self::Blake3CompressA64 => {
                "int64_t blake3_compress_a64(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len)"
            }
            Self::LevenshteinA64 => {
                "int64_t levenshtein_a64(uint8_t *ctx, const uint8_t *io, int64_t m, int64_t n)"
            }
            Self::LiteralFindA64 => {
                "int64_t literal_find_a64(const uint8_t *ctx, const uint8_t *io, int64_t op, int64_t len)"
            }
        }
    }

    /// Strict fail-closed parser from kernel name.
    pub fn parse_strict(raw: &str) -> Result<Self, Aarch64LowerError> {
        match raw {
            "adler32_a64" => Ok(Self::Adler32A64),
            "blake3_compress_a64" => Ok(Self::Blake3CompressA64),
            "levenshtein_a64" => Ok(Self::LevenshteinA64),
            "literal_find_a64" => Ok(Self::LiteralFindA64),
            other => Err(Aarch64LowerError::UnknownKernel {
                name: other.to_string(),
            }),
        }
    }
}

/// Honest execution provenance for AArch64 parity runs (Invariant #15).
///
/// `Aarch64NativeSilicon` is ONLY valid when running on an actual `aarch64` host;
/// [`Aarch64ExecutionProvenance::validate_host_honesty`] fails closed if native silicon
/// is ever claimed on a non-`aarch64` host (such as `x86_64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Aarch64ExecutionProvenance {
    /// Executed directly on native ARMv8-A silicon (`cfg!(target_arch = "aarch64")`).
    Aarch64NativeSilicon,
    /// Executed via live `qemu-aarch64` user-mode TCG emulation of a static AArch64 ELF64 binary.
    QemuAarch64Emulated,
    /// Executed via the deterministic in-process Rust architectural evaluator (`eval_a64_insts`).
    Aarch64FormalModelSim,
}

impl Aarch64ExecutionProvenance {
    /// Canonical lowercase label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Aarch64NativeSilicon => "aarch64_native_silicon",
            Self::QemuAarch64Emulated => "qemu_aarch64_emulated",
            Self::Aarch64FormalModelSim => "aarch64_formal_model_sim",
        }
    }

    /// Fail closed if `Aarch64NativeSilicon` is ever claimed on a non-`aarch64` host.
    pub const fn validate_host_honesty(self) -> Result<(), &'static str> {
        match self {
            Self::Aarch64NativeSilicon => {
                if cfg!(target_arch = "aarch64") {
                    Ok(())
                } else {
                    Err("E_A64_DISHONEST_PROVENANCE: cannot claim aarch64_native_silicon on non-aarch64 host")
                }
            }
            Self::QemuAarch64Emulated | Self::Aarch64FormalModelSim => Ok(()),
        }
    }
}

impl fmt::Display for Aarch64ExecutionProvenance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Auditable untrusted build & self-check receipt for one emitted AArch64 superopt kernel.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Aarch64SuperoptKernelReceipt {
    pub kernel: SuperoptAarch64Kernel,
    pub compiler_trust_role: &'static str,
    pub isa: &'static str,
    pub abi: &'static str,
    pub inst_count: usize,
    pub byte_len: usize,
    pub blake3_hex: Blake3Hex,
    pub static_stack_bound_bytes: u32,
    pub step_bound: Aarch64StepBound,
    pub lap_roundtrip_verified: bool,
    pub aapcs64_callee_saved_audit_passed: bool,
    pub tv_witness_blake3: Blake3Hex,
    pub tv_differential_cases: usize,
    pub independent_kernel_verified: bool,
}

impl Aarch64SuperoptKernelReceipt {
    /// Construct a receipt from a finalized [`Aarch64LoweredKernel`] (exhaustive destructure).
    pub fn from_lowered(kernel: SuperoptAarch64Kernel, lowered: &Aarch64LoweredKernel) -> Self {
        let Aarch64LoweredKernel {
            kernel_name: _,
            insts,
            words: _,
            bytes: _,
            byte_len,
            blake3_hex,
            static_stack_bound_bytes,
            step_bound,
            lap_roundtrip_verified,
            aapcs64_callee_saved_audit_passed,
            pure_sem_subset_only: _,
            tv_witness,
        } = lowered;
        Self {
            kernel,
            compiler_trust_role: "untrusted",
            isa: "aarch64",
            abi: "aapcs64",
            inst_count: insts.len(),
            byte_len: *byte_len,
            blake3_hex: blake3_hex.clone(),
            static_stack_bound_bytes: *static_stack_bound_bytes,
            step_bound: *step_bound,
            lap_roundtrip_verified: *lap_roundtrip_verified,
            aapcs64_callee_saved_audit_passed: *aapcs64_callee_saved_audit_passed,
            tv_witness_blake3: tv_witness.witness_blake3.clone(),
            tv_differential_cases: tv_witness.differential_cases_passed,
            independent_kernel_verified: false,
        }
    }

    /// Canonical domain-separated BLAKE3-256 digest binding EVERY field (zero `..` wildcards).
    pub fn canonical_blake3(&self) -> [u8; 32] {
        let Self {
            kernel,
            compiler_trust_role,
            isa,
            abi,
            inst_count,
            byte_len,
            blake3_hex,
            static_stack_bound_bytes,
            step_bound,
            lap_roundtrip_verified,
            aapcs64_callee_saved_audit_passed,
            tv_witness_blake3,
            tv_differential_cases,
            independent_kernel_verified,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(A64_SUPEROPT_RECEIPT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(kernel.as_str().as_bytes());
        h.update(&[0u8]);
        h.update(compiler_trust_role.as_bytes());
        h.update(&[0u8]);
        h.update(isa.as_bytes());
        h.update(&[0u8]);
        h.update(abi.as_bytes());
        h.update(&[0u8]);
        h.update(&(*inst_count as u64).to_le_bytes());
        h.update(&(*byte_len as u64).to_le_bytes());
        h.update(blake3_hex.as_bytes());
        h.update(&[0u8]);
        h.update(&static_stack_bound_bytes.to_le_bytes());
        match *step_bound {
            Aarch64StepBound::Exact { steps } => {
                h.update(&[1u8]);
                h.update(&steps.to_le_bytes());
            }
            Aarch64StepBound::Bounded { max_steps } => {
                h.update(&[2u8]);
                h.update(&max_steps.to_le_bytes());
            }
            Aarch64StepBound::DynamicLoop { static_inst_count } => {
                h.update(&[3u8]);
                h.update(&static_inst_count.to_le_bytes());
            }
        }
        h.update(tv_witness_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&(*tv_differential_cases as u64).to_le_bytes());
        h.update(&[
            u8::from(*lap_roundtrip_verified),
            u8::from(*aapcs64_callee_saved_audit_passed),
            u8::from(*independent_kernel_verified),
        ]);
        *h.finalize().as_bytes()
    }
}

// ============================================================================
// Typed Symbolic AArch64 Assembler (ZERO Raw Bytes — `A64Inst` Only)
// ============================================================================

#[derive(Clone, Debug)]
enum Fixup {
    B {
        inst_idx: usize,
        label: String,
    },
    Bl {
        inst_idx: usize,
        label: String,
    },
    BCond {
        inst_idx: usize,
        cond: A64Cond,
        label: String,
    },
    Cbz {
        inst_idx: usize,
        rt: A64Reg,
        label: String,
    },
    Cbnz {
        inst_idx: usize,
        rt: A64Reg,
        label: String,
    },
}

struct TypedA64Asm {
    insts: Vec<A64Inst>,
    labels: BTreeMap<String, usize>,
    fixups: Vec<Fixup>,
}

impl TypedA64Asm {
    fn with_capacity(cap: usize) -> Self {
        Self {
            insts: Vec::with_capacity(cap),
            labels: BTreeMap::new(),
            fixups: Vec::new(),
        }
    }

    fn emit(&mut self, inst: A64Inst) {
        self.insts.push(inst);
    }

    fn label(&mut self, name: &str) {
        self.labels.insert(name.to_string(), self.insts.len());
    }

    fn emit_b(&mut self, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(Fixup::B {
            inst_idx,
            label: label.to_string(),
        });
    }

    fn emit_bl(&mut self, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(Fixup::Bl {
            inst_idx,
            label: label.to_string(),
        });
    }

    fn emit_bcond(&mut self, cond: A64Cond, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(Fixup::BCond {
            inst_idx,
            cond,
            label: label.to_string(),
        });
    }

    fn emit_cbz(&mut self, rt: A64Reg, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(Fixup::Cbz {
            inst_idx,
            rt,
            label: label.to_string(),
        });
    }

    fn emit_cbnz(&mut self, rt: A64Reg, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(Fixup::Cbnz {
            inst_idx,
            rt,
            label: label.to_string(),
        });
    }

    fn emit_mov_imm64(&mut self, rd: A64Reg, val: u64) {
        if val == 0 {
            self.emit(A64Inst::Movz {
                rd,
                imm16: 0,
                hw: 0,
            });
            return;
        }
        let inv = !val;
        if inv <= u64::from(u16::MAX) {
            self.emit(A64Inst::Movn {
                rd,
                imm16: inv as u16,
                hw: 0,
            });
            return;
        }
        let mut first = true;
        for hw in 0..4u8 {
            let chunk = ((val >> (u32::from(hw) * 16)) & 0xFFFF) as u16;
            if chunk != 0 {
                if first {
                    self.emit(A64Inst::Movz {
                        rd,
                        imm16: chunk,
                        hw,
                    });
                    first = false;
                } else {
                    self.emit(A64Inst::Movk {
                        rd,
                        imm16: chunk,
                        hw,
                    });
                }
            }
        }
    }

    fn resolve(mut self) -> Result<Vec<A64Inst>, Aarch64LowerError> {
        for fixup in self.fixups {
            match fixup {
                Fixup::B { inst_idx, label } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = branch_delta_bytes(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::B { byte_offset };
                }
                Fixup::Bl { inst_idx, label } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = branch_delta_bytes(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::Bl { byte_offset };
                }
                Fixup::BCond {
                    inst_idx,
                    cond,
                    label,
                } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = branch_delta_bytes(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::BCond { cond, byte_offset };
                }
                Fixup::Cbz {
                    inst_idx,
                    rt,
                    label,
                } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = branch_delta_bytes(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::Cbz { rt, byte_offset };
                }
                Fixup::Cbnz {
                    inst_idx,
                    rt,
                    label,
                } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = branch_delta_bytes(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::Cbnz { rt, byte_offset };
                }
            }
        }
        Ok(self.insts)
    }
}

fn branch_delta_bytes(
    from_idx: usize,
    to_idx: usize,
    label: &str,
) -> Result<i32, Aarch64LowerError> {
    let from_b = i64::try_from(from_idx)
        .ok()
        .and_then(|v| v.checked_mul(4))
        .ok_or_else(|| Aarch64LowerError::BranchOffsetOverflow {
            label: label.to_string(),
        })?;
    let to_b = i64::try_from(to_idx)
        .ok()
        .and_then(|v| v.checked_mul(4))
        .ok_or_else(|| Aarch64LowerError::BranchOffsetOverflow {
            label: label.to_string(),
        })?;
    let delta =
        to_b.checked_sub(from_b)
            .ok_or_else(|| Aarch64LowerError::BranchOffsetOverflow {
                label: label.to_string(),
            })?;
    i32::try_from(delta).map_err(|_| Aarch64LowerError::BranchOffsetOverflow {
        label: label.to_string(),
    })
}

// ============================================================================
// Public Dispatcher
// ============================================================================

/// Emit any of the 4 flagship AArch64 superopt kernels through the typed [`A64Inst`] +
/// [`encode`] pipeline with automatic LAP roundtrip + AAPCS64 callee-saved audit.
pub fn emit_superopt_aarch64_kernel(
    kernel: SuperoptAarch64Kernel,
) -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    match kernel {
        SuperoptAarch64Kernel::Adler32A64 => emit_adler32_a64(),
        SuperoptAarch64Kernel::Blake3CompressA64 => emit_blake3_compress_a64(),
        SuperoptAarch64Kernel::LevenshteinA64 => emit_levenshtein_a64(),
        SuperoptAarch64Kernel::LiteralFindA64 => emit_literal_find_a64(),
    }
}

/// Re-audit an existing byte stream + expected stack bound for bidirectional LAP roundtrip
/// and AAPCS64 callee-saved preservation (used by fail-closed tamper tests).
pub fn audit_aarch64_bytes_strict(
    bytes: &[u8],
    expected_stack_bytes: u32,
) -> Result<Vec<A64Inst>, Aarch64LowerError> {
    let insts = decode_stream(bytes).map_err(|e| Aarch64LowerError::LapRoundtripMismatch {
        detail: e.to_string(),
    })?;
    audit_aapcs64_callee_saved(&insts, expected_stack_bytes)?;
    let mut reencoded = Vec::with_capacity(bytes.len());
    for inst in &insts {
        let word = encode(inst).map_err(Aarch64LowerError::EncodeFailed)?;
        reencoded.extend_from_slice(&word);
    }
    if reencoded != bytes {
        return Err(Aarch64LowerError::LapRoundtripMismatch {
            detail: "re-encoded AArch64 byte stream diverged from input bytes".to_string(),
        });
    }
    Ok(insts)
}

// ============================================================================
// 1. `adler32_a64`: 8-Byte SWAR Weighted Unrolled + Deferred NMAX=5552 Mod
// ============================================================================

fn emit_mod65521(
    a: &mut TypedA64Asm,
    reg: A64Reg,
    mod_reg: A64Reg,
    t1: A64Reg,
    t2: A64Reg,
    done_lbl: &str,
) {
    // Round 1: reg < 2^32 => reg' <= 65535 + 15 * 65535 = 1_048_560
    a.emit(A64Inst::LsrImm {
        rd: t1,
        rn: reg,
        shamt: 16,
    });
    a.emit(A64Inst::AndImm {
        rd: reg,
        rn: reg,
        imm: 0xFFFF,
    });
    a.emit(A64Inst::LslImm {
        rd: t2,
        rn: t1,
        shamt: 4,
    });
    a.emit(A64Inst::SubReg {
        rd: t2,
        rn: t2,
        rm: t1,
    });
    a.emit(A64Inst::AddReg {
        rd: reg,
        rn: reg,
        rm: t2,
    });
    // Round 2: reg' <= 65535 + 15 * 15 = 65760 < 2 * 65521
    a.emit(A64Inst::LsrImm {
        rd: t1,
        rn: reg,
        shamt: 16,
    });
    a.emit(A64Inst::AndImm {
        rd: reg,
        rn: reg,
        imm: 0xFFFF,
    });
    a.emit(A64Inst::LslImm {
        rd: t2,
        rn: t1,
        shamt: 4,
    });
    a.emit(A64Inst::SubReg {
        rd: t2,
        rn: t2,
        rm: t1,
    });
    a.emit(A64Inst::AddReg {
        rd: reg,
        rn: reg,
        rm: t2,
    });
    // Single conditional subtract: guaranteed 0 <= reg < 65521
    a.emit(A64Inst::cmp_reg(reg, mod_reg));
    a.emit_bcond(A64Cond::Lo, done_lbl);
    a.emit(A64Inst::SubReg {
        rd: reg,
        rn: reg,
        rm: mod_reg,
    });
    a.label(done_lbl);
}

/// Emit `adler32_a64(ctx=x0, io=x1, init=x2, len=x3) -> x0`.
///
/// - 8-byte SWAR `Mul`-weighted loop: loads 8 bytes in one `LdrU64` and computes exact
///   `sum = b0..b7` and `wsum = 8*b0 + 7*b1 + ... + 1*b7` with zero overflow across 16-bit lanes.
/// - Deferred modulo-65521 every `NMAX = 5552` bytes using division-free base-`2^16` folding.
/// - Exact 1-byte scalar tail (zero over-read past `io + len`).
/// - `0 B` stack, zero callee-saved writes (`x0..=x17` only).
pub fn emit_adler32_a64() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    use A64Reg as R;
    let mut a = TypedA64Asm::with_capacity(112);

    // 1. Admission: unsigned len <= 1 GiB (ADLER32_MAX_LEN), else -1
    a.emit_mov_imm64(R::X12, ADLER32_MAX_LEN);
    a.emit(A64Inst::cmp_reg(R::X3, R::X12));
    a.emit_bcond(A64Cond::Hi, "bad_len");

    // 2. Unpack & normalize initial s1, s2 mod 65521
    a.emit(A64Inst::Movz {
        rd: R::X6,
        imm16: ADLER32_MOD as u16,
        hw: 0,
    });
    a.emit(A64Inst::AndImm {
        rd: R::X4,
        rn: R::X2,
        imm: 0xFFFF,
    });
    a.emit(A64Inst::LsrImm {
        rd: R::X5,
        rn: R::X2,
        shamt: 16,
    });
    a.emit(A64Inst::AndImm {
        rd: R::X5,
        rn: R::X5,
        imm: 0xFFFF,
    });
    a.emit(A64Inst::cmp_reg(R::X4, R::X6));
    a.emit_bcond(A64Cond::Lo, "s1_ok");
    a.emit(A64Inst::SubReg {
        rd: R::X4,
        rn: R::X4,
        rm: R::X6,
    });
    a.label("s1_ok");
    a.emit(A64Inst::cmp_reg(R::X5, R::X6));
    a.emit_bcond(A64Cond::Lo, "s2_ok");
    a.emit(A64Inst::SubReg {
        rd: R::X5,
        rn: R::X5,
        rm: R::X6,
    });
    a.label("s2_ok");

    // Empty buffer fast exit
    a.emit_cbz(R::X3, "done");

    // 3. SWAR constants + NMAX=5552
    a.emit_mov_imm64(R::X7, 0x00FF_00FF_00FF_00FF);
    a.emit_mov_imm64(R::X8, 0x0001_0001_0001_0001);
    a.emit_mov_imm64(R::X9, 0x0007_0005_0003_0001);
    a.emit(A64Inst::Movz {
        rd: R::X11,
        imm16: 5552,
        hw: 0,
    });

    // 4. Outer deferred-modulo chunk loop
    a.label("outer_loop");
    a.emit_cbz(R::X3, "done");
    a.emit(A64Inst::mov_reg(R::X10, R::X3));
    a.emit(A64Inst::cmp_reg(R::X10, R::X11));
    a.emit_bcond(A64Cond::Ls, "chunk_ready");
    a.emit(A64Inst::mov_reg(R::X10, R::X11));
    a.label("chunk_ready");
    a.emit(A64Inst::SubReg {
        rd: R::X3,
        rn: R::X3,
        rm: R::X10,
    });

    // 5. 8-byte SWAR hot loop (exact weighted sum with zero inter-lane carry)
    a.label("loop8");
    a.emit(A64Inst::cmp_imm(R::X10, 8));
    a.emit_bcond(A64Cond::Lo, "tail_loop");
    a.emit(A64Inst::LdrU64 {
        rt: R::X12,
        rn: R::X1,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X1,
        rn: R::X1,
        imm12: 8,
    });
    a.emit(A64Inst::SubImm {
        rd: R::X10,
        rn: R::X10,
        imm12: 8,
    });
    // lo = b0 | b2<<16 | b4<<32 | b6<<48
    a.emit(A64Inst::AndReg {
        rd: R::X13,
        rn: R::X12,
        rm: R::X7,
    });
    // hi = b1 | b3<<16 | b5<<32 | b7<<48
    a.emit(A64Inst::LsrImm {
        rd: R::X14,
        rn: R::X12,
        shamt: 8,
    });
    a.emit(A64Inst::AndReg {
        rd: R::X14,
        rn: R::X14,
        rm: R::X7,
    });
    // sum_pair = (b0+b1) | (b2+b3)<<16 | (b4+b5)<<32 | (b6+b7)<<48
    a.emit(A64Inst::AddReg {
        rd: R::X15,
        rn: R::X13,
        rm: R::X14,
    });
    // sum8 = (sum_pair * 0x0001_0001_0001_0001) >> 48
    a.emit(A64Inst::Mul {
        rd: R::X16,
        rn: R::X15,
        rm: R::X8,
    });
    a.emit(A64Inst::LsrImm {
        rd: R::X16,
        rn: R::X16,
        shamt: 48,
    });
    // wsum_pairs = (sum_pair * 0x0007_0005_0003_0001) >> 48 = 7p0+5p1+3p2+1p3
    a.emit(A64Inst::Mul {
        rd: R::X17,
        rn: R::X15,
        rm: R::X9,
    });
    a.emit(A64Inst::LsrImm {
        rd: R::X17,
        rn: R::X17,
        shamt: 48,
    });
    // even_sum = (lo * 0x0001_0001_0001_0001) >> 48 = b0+b2+b4+b6
    a.emit(A64Inst::Mul {
        rd: R::X12,
        rn: R::X13,
        rm: R::X8,
    });
    a.emit(A64Inst::LsrImm {
        rd: R::X12,
        rn: R::X12,
        shamt: 48,
    });
    // wsum = 8b0 + 7b1 + 6b2 + 5b3 + 4b4 + 3b5 + 2b6 + 1b7
    a.emit(A64Inst::AddReg {
        rd: R::X17,
        rn: R::X17,
        rm: R::X12,
    });
    // s2 += 8*s1 + wsum; s1 += sum8
    a.emit(A64Inst::LslImm {
        rd: R::X12,
        rn: R::X4,
        shamt: 3,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X5,
        rn: R::X5,
        rm: R::X12,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X5,
        rn: R::X5,
        rm: R::X17,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X4,
        rn: R::X4,
        rm: R::X16,
    });
    a.emit_b("loop8");

    // 6. Scalar tail (< 8 bytes, strictly 1-byte loads)
    a.label("tail_loop");
    a.emit_cbz(R::X10, "reduce");
    a.emit(A64Inst::LdrU8 {
        rt: R::X12,
        rn: R::X1,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X1,
        rn: R::X1,
        imm12: 1,
    });
    a.emit(A64Inst::SubImm {
        rd: R::X10,
        rn: R::X10,
        imm12: 1,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X4,
        rn: R::X4,
        rm: R::X12,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X5,
        rn: R::X5,
        rm: R::X4,
    });
    a.emit_b("tail_loop");

    // 7. Division-free base-2^16 mod 65521 reduction
    a.label("reduce");
    emit_mod65521(&mut a, R::X4, R::X6, R::X12, R::X13, "mod_s1_done");
    emit_mod65521(&mut a, R::X5, R::X6, R::X12, R::X13, "mod_s2_done");
    a.emit_b("outer_loop");

    // 8. Pack result ((s2 << 16) | s1)
    a.label("done");
    a.emit(A64Inst::LslImm {
        rd: R::X5,
        rn: R::X5,
        shamt: 16,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X0,
        rn: R::X5,
        rm: R::X4,
    });
    a.emit(A64Inst::ret_lr());

    a.label("bad_len");
    a.emit(A64Inst::Movn {
        rd: R::X0,
        imm16: 0,
        hw: 0,
    });
    a.emit(A64Inst::ret_lr());

    let insts = a.resolve()?;
    let static_inst_count = insts.len() as u64;
    finalize_superopt_a64_kernel(
        SuperoptAarch64Kernel::Adler32A64,
        insts,
        ADLER32_A64_STACK_BYTES,
        Aarch64StepBound::DynamicLoop { static_inst_count },
    )
}

// ============================================================================
// 2. `blake3_compress_a64`: Fully Unrolled 7-Round 14-GPR + 2-Slot Compression
// ============================================================================

const fn b3_state_reg(idx: usize) -> Option<A64Reg> {
    match idx {
        0 => Some(A64Reg::X0),
        1 => Some(A64Reg::X1),
        2 => Some(A64Reg::X2),
        3 => Some(A64Reg::X3),
        4 => Some(A64Reg::X4),
        5 => Some(A64Reg::X5),
        6 => Some(A64Reg::X6),
        7 => Some(A64Reg::X7),
        8 => Some(A64Reg::X8),
        9 => Some(A64Reg::X9),
        10 => Some(A64Reg::X10),
        11 => Some(A64Reg::X11),
        12 => Some(A64Reg::X12),
        13 => Some(A64Reg::X13),
        _ => None,
    }
}

const fn b3_spill_offset(idx: usize) -> Option<u16> {
    match idx {
        14 => Some(16),
        15 => Some(24),
        _ => None,
    }
}

fn emit_b3_half_g(
    a: &mut TypedA64Asm,
    ra: A64Reg,
    rb: A64Reg,
    rc: A64Reg,
    rd: A64Reg,
    msg_word_idx: u8,
    rot1: u8,
    rot2: u8,
) {
    const MASK32: u64 = 0xFFFF_FFFF;
    let io_reg = A64Reg::X14;
    let t0 = A64Reg::X16;
    let t1 = A64Reg::X17;

    a.emit(A64Inst::LdrU32 {
        rt: t0,
        rn: io_reg,
        byte_offset: u16::from(msg_word_idx) * 4,
    });
    a.emit(A64Inst::AddReg {
        rd: ra,
        rn: ra,
        rm: rb,
    });
    a.emit(A64Inst::AddReg {
        rd: ra,
        rn: ra,
        rm: t0,
    });
    a.emit(A64Inst::AndImm {
        rd: ra,
        rn: ra,
        imm: MASK32,
    });
    a.emit(A64Inst::EorReg { rd, rn: rd, rm: ra });
    a.emit(A64Inst::LsrImm {
        rd: t0,
        rn: rd,
        shamt: rot1,
    });
    a.emit(A64Inst::LslImm {
        rd: t1,
        rn: rd,
        shamt: 32 - rot1,
    });
    a.emit(A64Inst::OrrReg { rd, rn: t0, rm: t1 });
    a.emit(A64Inst::AndImm {
        rd,
        rn: rd,
        imm: MASK32,
    });
    a.emit(A64Inst::AddReg {
        rd: rc,
        rn: rc,
        rm: rd,
    });
    a.emit(A64Inst::AndImm {
        rd: rc,
        rn: rc,
        imm: MASK32,
    });
    a.emit(A64Inst::EorReg {
        rd: rb,
        rn: rb,
        rm: rc,
    });
    a.emit(A64Inst::LsrImm {
        rd: t0,
        rn: rb,
        shamt: rot2,
    });
    a.emit(A64Inst::LslImm {
        rd: t1,
        rn: rb,
        shamt: 32 - rot2,
    });
    a.emit(A64Inst::OrrReg {
        rd: rb,
        rn: t0,
        rm: t1,
    });
    a.emit(A64Inst::AndImm {
        rd: rb,
        rn: rb,
        imm: MASK32,
    });
}

fn emit_b3_g(
    a: &mut TypedA64Asm,
    ia: usize,
    ib: usize,
    ic: usize,
    id: usize,
    mx_idx: u8,
    my_idx: u8,
) {
    let ra = b3_state_reg(ia).expect("a in 0..4");
    let rb = b3_state_reg(ib).expect("b in 4..8");
    let rc = b3_state_reg(ic).expect("c in 8..12");
    let (rd, spill_off) = match b3_state_reg(id) {
        Some(r) => (r, None),
        None => {
            let off = b3_spill_offset(id).expect("d in 14..16");
            a.emit(A64Inst::LdrU64 {
                rt: A64Reg::X15,
                rn: A64Reg::SP,
                byte_offset: off,
            });
            (A64Reg::X15, Some(off))
        }
    };
    emit_b3_half_g(a, ra, rb, rc, rd, mx_idx, 16, 12);
    emit_b3_half_g(a, ra, rb, rc, rd, my_idx, 8, 7);
    if let Some(off) = spill_off {
        a.emit(A64Inst::StrU64 {
            rt: A64Reg::X15,
            rn: A64Reg::SP,
            byte_offset: off,
        });
    }
}

/// Emit `blake3_compress_a64(ctx=x0, io=x1, op=x2, len=x3) -> x0`.
///
/// Exact 4-arg ABI matching `blake3_superopt_x86`:
/// - `op == 1`: writes 64-byte `out[0..15]` to `io[64..128)`, returns `64`.
/// - `op == 2`: writes 32-byte `out[0..7]`  to `io[64..96)`,  returns `32`.
/// - other `op`: returns `-44` with zero writes to `ctx`, `io`, or stack.
/// - `32 B` stack frame, zero callee-saved writes (`x0..=x17` only).
pub fn emit_blake3_compress_a64() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    use A64Reg as R;
    let mut a = TypedA64Asm::with_capacity(2100);

    // Prologue: 32-byte frame at idx=0 (required by AAPCS64 leaf auditor)
    a.emit(A64Inst::SubImm {
        rd: R::SP,
        rn: R::SP,
        imm12: BLAKE3_COMPRESS_A64_STACK_BYTES as u16,
    });

    // Validate op in {1, 2}, else return -44 with zero memory/stack writes
    a.emit(A64Inst::SubImm {
        rd: R::X15,
        rn: R::X2,
        imm12: 1,
    });
    a.emit(A64Inst::cmp_imm(R::X15, 1));
    a.emit_bcond(A64Cond::Hi, "bad_op");

    // Save ctx ([sp+0]), op ([sp+8]), keep io in X14
    a.emit(A64Inst::StrU64 {
        rt: R::X0,
        rn: R::SP,
        byte_offset: 0,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X2,
        rn: R::SP,
        byte_offset: 8,
    });
    a.emit(A64Inst::mov_reg(R::X14, R::X1));

    // Load v14 (block_len), v15 (flags) into [sp+16], [sp+24]
    a.emit(A64Inst::LdrU32 {
        rt: R::X15,
        rn: R::X0,
        byte_offset: 40,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X15,
        rn: R::SP,
        byte_offset: 16,
    });
    a.emit(A64Inst::LdrU32 {
        rt: R::X15,
        rn: R::X0,
        byte_offset: 44,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X15,
        rn: R::SP,
        byte_offset: 24,
    });

    // Load counter t0 -> X12, t1 -> X13
    a.emit(A64Inst::LdrU32 {
        rt: R::X12,
        rn: R::X0,
        byte_offset: 32,
    });
    a.emit(A64Inst::LdrU32 {
        rt: R::X13,
        rn: R::X0,
        byte_offset: 36,
    });

    // Load BLAKE3_IV[0..4] -> X8..X11
    for i in 0..4usize {
        let reg = b3_state_reg(8 + i).expect("iv reg");
        a.emit_mov_imm64(reg, u64::from(BLAKE3_IV[i]));
    }

    // Load cv[1..7] -> X1..X7, then cv[0] -> X0 last (overwriting ctx pointer)
    for i in 1..8usize {
        let reg = b3_state_reg(i).expect("cv reg");
        a.emit(A64Inst::LdrU32 {
            rt: reg,
            rn: R::X0,
            byte_offset: (i * 4) as u16,
        });
    }
    a.emit(A64Inst::LdrU32 {
        rt: R::X0,
        rn: R::X0,
        byte_offset: 0,
    });

    // 7 fully unrolled rounds with zero message-permutation instructions
    for sched in &BLAKE3_MSG_SCHEDULE {
        emit_b3_g(&mut a, 0, 4, 8, 12, sched[0], sched[1]);
        emit_b3_g(&mut a, 1, 5, 9, 13, sched[2], sched[3]);
        emit_b3_g(&mut a, 2, 6, 10, 14, sched[4], sched[5]);
        emit_b3_g(&mut a, 3, 7, 11, 15, sched[6], sched[7]);
        emit_b3_g(&mut a, 0, 5, 10, 15, sched[8], sched[9]);
        emit_b3_g(&mut a, 1, 6, 11, 12, sched[10], sched[11]);
        emit_b3_g(&mut a, 2, 7, 8, 13, sched[12], sched[13]);
        emit_b3_g(&mut a, 3, 4, 9, 14, sched[14], sched[15]);
    }

    // Write out[0..7] = s[i] ^ s[i+8] to io[64..96)
    for i in 0..8usize {
        let lo = b3_state_reg(i).expect("lo reg");
        let hi = match b3_state_reg(i + 8) {
            Some(r) => r,
            None => {
                let off = b3_spill_offset(i + 8).expect("spill off");
                a.emit(A64Inst::LdrU64 {
                    rt: R::X15,
                    rn: R::SP,
                    byte_offset: off,
                });
                R::X15
            }
        };
        a.emit(A64Inst::EorReg {
            rd: R::X16,
            rn: lo,
            rm: hi,
        });
        a.emit(A64Inst::StrU32 {
            rt: R::X16,
            rn: R::X14,
            byte_offset: (64 + i * 4) as u16,
        });
    }

    // Branch on op == 2 (32-byte chaining value only) vs op == 1 (64-byte full output)
    a.emit(A64Inst::LdrU64 {
        rt: R::X16,
        rn: R::SP,
        byte_offset: 8,
    });
    a.emit(A64Inst::cmp_imm(R::X16, 2));
    a.emit_bcond(A64Cond::Eq, "ret_32");

    // op == 1: write out[8..15] = s[i+8] ^ cv[i] to io[96..128)
    a.emit(A64Inst::LdrU64 {
        rt: R::X17,
        rn: R::SP,
        byte_offset: 0,
    });
    for i in 0..8usize {
        let hi = match b3_state_reg(i + 8) {
            Some(r) => r,
            None => {
                let off = b3_spill_offset(i + 8).expect("spill off");
                a.emit(A64Inst::LdrU64 {
                    rt: R::X15,
                    rn: R::SP,
                    byte_offset: off,
                });
                R::X15
            }
        };
        a.emit(A64Inst::LdrU32 {
            rt: R::X16,
            rn: R::X17,
            byte_offset: (i * 4) as u16,
        });
        a.emit(A64Inst::EorReg {
            rd: R::X16,
            rn: hi,
            rm: R::X16,
        });
        a.emit(A64Inst::StrU32 {
            rt: R::X16,
            rn: R::X14,
            byte_offset: (96 + i * 4) as u16,
        });
    }
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 64,
        hw: 0,
    });
    a.emit_b("epilogue");

    a.label("ret_32");
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 32,
        hw: 0,
    });
    a.emit_b("epilogue");

    a.label("bad_op");
    a.emit(A64Inst::Movn {
        rd: R::X0,
        imm16: 43,
        hw: 0,
    });

    a.label("epilogue");
    a.emit(A64Inst::AddImm {
        rd: R::SP,
        rn: R::SP,
        imm12: BLAKE3_COMPRESS_A64_STACK_BYTES as u16,
    });
    a.emit(A64Inst::ret_lr());

    let insts = a.resolve()?;
    let max_steps = insts.len() as u64;
    finalize_superopt_a64_kernel(
        SuperoptAarch64Kernel::Blake3CompressA64,
        insts,
        BLAKE3_COMPRESS_A64_STACK_BYTES,
        Aarch64StepBound::Bounded { max_steps },
    )
}

// ============================================================================
// 3. `levenshtein_a64`: Myers Bit-Parallel 64-Bit (W=1 Fast + General Multi-Word)
// ============================================================================

/// Emit `levenshtein_a64(ctx=x0, io=x1, m=x2, n=x3) -> x0`.
///
/// Exact 4-arg ABI matching `kernels/search/levenshtein.nssa` and `levenshtein_superopt`:
/// - Refuses `(u64)n > 1_073_741_823 || (u64)m > (u64)n` with `-1` (zero memory access).
/// - `m == 0`: returns `n` (zero memory access).
/// - `ctx[0..8)` = `x_off`, `ctx[8..16)` = `y_off`, `ctx[16..)` = `>= 2048 + 40*m` scratch.
/// - `m == 1`: tight scalar scan returning `n - 1` on hit, `n` on miss.
/// - `2 <= m <= 64`: 100% register-resident bit-63-aligned Myers loop (zero inner-loop stores).
/// - `m > 64` (`W >= 2`): general multi-word Myers loop with hardware `AddsReg` carry chain.
/// - `64 B` stack frame, zero callee-saved writes (`x0..=x17` only).
pub fn emit_levenshtein_a64() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    use A64Reg as R;
    let mut a = TypedA64Asm::with_capacity(260);

    // Prologue: 64-byte frame at idx=0
    a.emit(A64Inst::SubImm {
        rd: R::SP,
        rn: R::SP,
        imm12: LEVENSHTEIN_A64_STACK_BYTES as u16,
    });

    // Admission: unsigned n <= LEVENSHTEIN_MAX_LEN and m <= n
    a.emit_mov_imm64(R::X4, LEVENSHTEIN_MAX_LEN);
    a.emit(A64Inst::cmp_reg(R::X3, R::X4));
    a.emit_bcond(A64Cond::Hi, "bad_args");
    a.emit(A64Inst::cmp_reg(R::X2, R::X3));
    a.emit_bcond(A64Cond::Hi, "bad_args");

    // m == 0 => return n
    a.emit_cbnz(R::X2, "m_nonzero");
    a.emit(A64Inst::mov_reg(R::X0, R::X3));
    a.emit_b("epilogue");

    // Load x_base (X4), y_base (X5), scr (X6 = ctx + 16)
    a.label("m_nonzero");
    a.emit(A64Inst::LdrU64 {
        rt: R::X4,
        rn: R::X0,
        byte_offset: 0,
    });
    a.emit(A64Inst::LdrU64 {
        rt: R::X5,
        rn: R::X0,
        byte_offset: 8,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X4,
        rn: R::X1,
        rm: R::X4,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X5,
        rn: R::X1,
        rm: R::X5,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X6,
        rn: R::X0,
        imm12: 16,
    });

    // m == 1 fast path
    a.emit(A64Inst::cmp_imm(R::X2, 1));
    a.emit_bcond(A64Cond::Ne, "m_ge_2");
    a.emit(A64Inst::LdrU8 {
        rt: R::X7,
        rn: R::X4,
        byte_offset: 0,
    });
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: 0,
        hw: 0,
    });
    a.label("m1_loop");
    a.emit(A64Inst::cmp_reg(R::X8, R::X3));
    a.emit_bcond(A64Cond::Hs, "m1_miss");
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X5,
        rm: R::X8,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X10,
        rn: R::X9,
        byte_offset: 0,
    });
    a.emit(A64Inst::cmp_reg(R::X10, R::X7));
    a.emit_bcond(A64Cond::Eq, "m1_hit");
    a.emit(A64Inst::AddImm {
        rd: R::X8,
        rn: R::X8,
        imm12: 1,
    });
    a.emit_b("m1_loop");
    a.label("m1_hit");
    a.emit(A64Inst::SubImm {
        rd: R::X0,
        rn: R::X3,
        imm12: 1,
    });
    a.emit_b("epilogue");
    a.label("m1_miss");
    a.emit(A64Inst::mov_reg(R::X0, R::X3));
    a.emit_b("epilogue");

    // W = (m + 63) >> 6 in X7
    a.label("m_ge_2");
    a.emit(A64Inst::AddImm {
        rd: R::X7,
        rn: R::X2,
        imm12: 63,
    });
    a.emit(A64Inst::LsrImm {
        rd: R::X7,
        rn: R::X7,
        shamt: 6,
    });
    a.emit(A64Inst::cmp_imm(R::X7, 1));
    a.emit_bcond(A64Cond::Ne, "multi_word");

    // ------------------------------------------------------------------------
    // Single-Word Fast Path: 2 <= m <= 64 (W == 1)
    // ------------------------------------------------------------------------
    a.emit(A64Inst::cmp_imm(R::X3, 48));
    a.emit_bcond(A64Cond::Hs, "w1_bulk_clear");

    // Sparse PEQ clear for n < 48: clear slots touched by x and y
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: 0,
        hw: 0,
    });
    a.label("w1_sparse_x");
    a.emit(A64Inst::cmp_reg(R::X8, R::X2));
    a.emit_bcond(A64Cond::Hs, "w1_sparse_y_init");
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X4,
        rm: R::X8,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X9,
        rn: R::X9,
        byte_offset: 0,
    });
    a.emit(A64Inst::LslImm {
        rd: R::X9,
        rn: R::X9,
        shamt: 3,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X6,
        rm: R::X9,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X9,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X8,
        rn: R::X8,
        imm12: 1,
    });
    a.emit_b("w1_sparse_x");

    a.label("w1_sparse_y_init");
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: 0,
        hw: 0,
    });
    a.label("w1_sparse_y");
    a.emit(A64Inst::cmp_reg(R::X8, R::X3));
    a.emit_bcond(A64Cond::Hs, "w1_clear_done");
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X5,
        rm: R::X8,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X9,
        rn: R::X9,
        byte_offset: 0,
    });
    a.emit(A64Inst::LslImm {
        rd: R::X9,
        rn: R::X9,
        shamt: 3,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X6,
        rm: R::X9,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X9,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X8,
        rn: R::X8,
        imm12: 1,
    });
    a.emit_b("w1_sparse_y");

    // Bulk 32B/iter clear of 2048 B PEQ table (64 iterations)
    a.label("w1_bulk_clear");
    a.emit(A64Inst::mov_reg(R::X8, R::X6));
    a.emit(A64Inst::Movz {
        rd: R::X9,
        imm16: 64,
        hw: 0,
    });
    a.label("w1_bulk_loop");
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X8,
        byte_offset: 0,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X8,
        byte_offset: 8,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X8,
        byte_offset: 16,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X8,
        byte_offset: 24,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X8,
        rn: R::X8,
        imm12: 32,
    });
    a.emit(A64Inst::SubsImm {
        rd: R::X9,
        rn: R::X9,
        imm12: 1,
    });
    a.emit_bcond(A64Cond::Ne, "w1_bulk_loop");

    // Populate PEQ aligned so last bit is bit 63: start = 1 << (64 - m)
    a.label("w1_clear_done");
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: 64,
        hw: 0,
    });
    a.emit(A64Inst::SubReg {
        rd: R::X8,
        rn: R::X8,
        rm: R::X2,
    });
    a.emit(A64Inst::Movz {
        rd: R::X9,
        imm16: 1,
        hw: 0,
    });
    a.emit(A64Inst::LslReg {
        rd: R::X9,
        rn: R::X9,
        rm: R::X8,
    });
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: 0,
        hw: 0,
    });
    a.label("w1_pop_loop");
    a.emit(A64Inst::cmp_reg(R::X8, R::X2));
    a.emit_bcond(A64Cond::Hs, "w1_run_init");
    a.emit(A64Inst::AddReg {
        rd: R::X10,
        rn: R::X4,
        rm: R::X8,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X10,
        rn: R::X10,
        byte_offset: 0,
    });
    a.emit(A64Inst::LslImm {
        rd: R::X10,
        rn: R::X10,
        shamt: 3,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X10,
        rn: R::X6,
        rm: R::X10,
    });
    a.emit(A64Inst::LdrU64 {
        rt: R::X11,
        rn: R::X10,
        byte_offset: 0,
    });
    a.emit(A64Inst::LslReg {
        rd: R::X12,
        rn: R::X9,
        rm: R::X8,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X11,
        rn: R::X11,
        rm: R::X12,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X11,
        rn: R::X10,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X8,
        rn: R::X8,
        imm12: 1,
    });
    a.emit_b("w1_pop_loop");

    // Register-resident W=1 Myers loop
    a.label("w1_run_init");
    a.emit(A64Inst::Movn {
        rd: R::X10,
        imm16: 0,
        hw: 0,
    }); // vp = !0
    a.emit(A64Inst::Movz {
        rd: R::X11,
        imm16: 0,
        hw: 0,
    }); // vn = 0
    a.emit(A64Inst::mov_reg(R::X12, R::X2)); // score = m
    a.emit(A64Inst::Movn {
        rd: R::X13,
        imm16: 0,
        hw: 0,
    }); // ONES = !0
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: 0,
        hw: 0,
    }); // i = 0

    a.label("w1_loop");
    a.emit(A64Inst::cmp_reg(R::X8, R::X3));
    a.emit_bcond(A64Cond::Hs, "w1_done");
    a.emit(A64Inst::AddReg {
        rd: R::X14,
        rn: R::X5,
        rm: R::X8,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X14,
        rn: R::X14,
        byte_offset: 0,
    });
    a.emit(A64Inst::LslImm {
        rd: R::X14,
        rn: R::X14,
        shamt: 3,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X14,
        rn: R::X6,
        rm: R::X14,
    });
    a.emit(A64Inst::LdrU64 {
        rt: R::X14,
        rn: R::X14,
        byte_offset: 0,
    }); // eq
    a.emit(A64Inst::OrrReg {
        rd: R::X15,
        rn: R::X14,
        rm: R::X11,
    }); // xv = eq | vn
    a.emit(A64Inst::AndReg {
        rd: R::X16,
        rn: R::X14,
        rm: R::X10,
    }); // t = eq & vp
    a.emit(A64Inst::AddReg {
        rd: R::X16,
        rn: R::X16,
        rm: R::X10,
    }); // u = t + vp
    a.emit(A64Inst::EorReg {
        rd: R::X16,
        rn: R::X16,
        rm: R::X10,
    }); // v = u ^ vp
    a.emit(A64Inst::OrrReg {
        rd: R::X16,
        rn: R::X16,
        rm: R::X14,
    }); // d0 = v | eq
    a.emit(A64Inst::AndReg {
        rd: R::X17,
        rn: R::X10,
        rm: R::X16,
    }); // hneg = vp & d0
    a.emit(A64Inst::OrrReg {
        rd: R::X0,
        rn: R::X10,
        rm: R::X16,
    });
    a.emit(A64Inst::EorReg {
        rd: R::X0,
        rn: R::X0,
        rm: R::X13,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X0,
        rn: R::X11,
        rm: R::X0,
    }); // hpos = vn | ~(vp | d0)
    a.emit(A64Inst::LsrImm {
        rd: R::X1,
        rn: R::X0,
        shamt: 63,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X12,
        rn: R::X12,
        rm: R::X1,
    });
    a.emit(A64Inst::LsrImm {
        rd: R::X1,
        rn: R::X17,
        shamt: 63,
    });
    a.emit(A64Inst::SubReg {
        rd: R::X12,
        rn: R::X12,
        rm: R::X1,
    });
    a.emit(A64Inst::LslImm {
        rd: R::X0,
        rn: R::X0,
        shamt: 1,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X0,
        rn: R::X0,
        rm: R::X9,
    }); // ph = (hpos << 1) | start
    a.emit(A64Inst::LslImm {
        rd: R::X17,
        rn: R::X17,
        shamt: 1,
    }); // mh = hneg << 1
    a.emit(A64Inst::AndReg {
        rd: R::X11,
        rn: R::X0,
        rm: R::X15,
    }); // vn = ph & xv
    a.emit(A64Inst::OrrReg {
        rd: R::X10,
        rn: R::X0,
        rm: R::X15,
    });
    a.emit(A64Inst::EorReg {
        rd: R::X10,
        rn: R::X10,
        rm: R::X13,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X10,
        rn: R::X17,
        rm: R::X10,
    }); // vp = mh | ~(ph | xv)
    a.emit(A64Inst::AddImm {
        rd: R::X8,
        rn: R::X8,
        imm12: 1,
    });
    a.emit_b("w1_loop");

    a.label("w1_done");
    a.emit(A64Inst::mov_reg(R::X0, R::X12));
    a.emit_b("epilogue");

    // ------------------------------------------------------------------------
    // General Multi-Word Path: m > 64 (W >= 2)
    // Stack frame [sp+0..64):
    //   +0: scr, +8: stbase, +16: y_cur, +24: y_end, +32: W, +40: tpos, +48: score, +56: rstride
    // ------------------------------------------------------------------------
    a.label("multi_word");
    a.emit(A64Inst::LslImm {
        rd: R::X8,
        rn: R::X7,
        shamt: 11,
    }); // tbytes = W * 2048
    a.emit(A64Inst::AddReg {
        rd: R::X8,
        rn: R::X6,
        rm: R::X8,
    }); // stbase = scr + tbytes
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X5,
        rm: R::X3,
    }); // y_end = y_base + n
    a.emit(A64Inst::SubImm {
        rd: R::X10,
        rn: R::X2,
        imm12: 1,
    });
    a.emit(A64Inst::AndImm {
        rd: R::X10,
        rn: R::X10,
        imm: 63,
    }); // tpos = (m - 1) & 63
    a.emit(A64Inst::LslImm {
        rd: R::X11,
        rn: R::X7,
        shamt: 3,
    }); // rstride = W * 8

    a.emit(A64Inst::StrU64 {
        rt: R::X6,
        rn: R::SP,
        byte_offset: 0,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X8,
        rn: R::SP,
        byte_offset: 8,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X5,
        rn: R::SP,
        byte_offset: 16,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X9,
        rn: R::SP,
        byte_offset: 24,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X7,
        rn: R::SP,
        byte_offset: 32,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X10,
        rn: R::SP,
        byte_offset: 40,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X2,
        rn: R::SP,
        byte_offset: 48,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X11,
        rn: R::SP,
        byte_offset: 56,
    });

    // Zero PEQ table [scr .. stbase)
    a.emit(A64Inst::mov_reg(R::X12, R::X6));
    a.label("mw_zero_loop");
    a.emit(A64Inst::cmp_reg(R::X12, R::X8));
    a.emit_bcond(A64Cond::Hs, "mw_pop_init");
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X12,
        byte_offset: 0,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X12,
        byte_offset: 8,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X12,
        byte_offset: 16,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X12,
        byte_offset: 24,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X12,
        rn: R::X12,
        imm12: 32,
    });
    a.emit_b("mw_zero_loop");

    // Populate PEQ[ch * W + blk] |= 1 << (p & 63) for p in 0..m
    a.label("mw_pop_init");
    a.emit(A64Inst::Movz {
        rd: R::X12,
        imm16: 0,
        hw: 0,
    }); // p = 0
    a.emit(A64Inst::Movz {
        rd: R::X13,
        imm16: 1,
        hw: 0,
    }); // const 1
    a.label("mw_pop_loop");
    a.emit(A64Inst::cmp_reg(R::X12, R::X2));
    a.emit_bcond(A64Cond::Hs, "mw_dp_init");
    a.emit(A64Inst::AddReg {
        rd: R::X14,
        rn: R::X4,
        rm: R::X12,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X14,
        rn: R::X14,
        byte_offset: 0,
    }); // ch
    a.emit(A64Inst::LsrImm {
        rd: R::X15,
        rn: R::X12,
        shamt: 6,
    }); // blk
    a.emit(A64Inst::AndImm {
        rd: R::X16,
        rn: R::X12,
        imm: 63,
    }); // bit_pos
    a.emit(A64Inst::LslReg {
        rd: R::X16,
        rn: R::X13,
        rm: R::X16,
    }); // bit
    a.emit(A64Inst::Mul {
        rd: R::X14,
        rn: R::X14,
        rm: R::X7,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X14,
        rn: R::X14,
        rm: R::X15,
    });
    a.emit(A64Inst::LslImm {
        rd: R::X14,
        rn: R::X14,
        shamt: 3,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X14,
        rn: R::X6,
        rm: R::X14,
    });
    a.emit(A64Inst::LdrU64 {
        rt: R::X17,
        rn: R::X14,
        byte_offset: 0,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X17,
        rn: R::X17,
        rm: R::X16,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X17,
        rn: R::X14,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X12,
        rn: R::X12,
        imm12: 1,
    });
    a.emit_b("mw_pop_loop");

    // Initialize DP pairs at stbase[0..W): (Pv = !0, Mv = 0)
    a.label("mw_dp_init");
    a.emit(A64Inst::Movn {
        rd: R::X11,
        imm16: 0,
        hw: 0,
    }); // ONES = !0
    a.emit(A64Inst::mov_reg(R::X12, R::X8));
    a.emit(A64Inst::mov_reg(R::X13, R::X7));
    a.label("mw_dp_init_loop");
    a.emit(A64Inst::StrU64 {
        rt: R::X11,
        rn: R::X12,
        byte_offset: 0,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::XZR,
        rn: R::X12,
        byte_offset: 8,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X12,
        rn: R::X12,
        imm12: 16,
    });
    a.emit(A64Inst::SubsImm {
        rd: R::X13,
        rn: R::X13,
        imm12: 1,
    });
    a.emit_bcond(A64Cond::Ne, "mw_dp_init_loop");

    // Multi-word outer row loop over y_cur .. y_end
    a.label("mw_row_loop");
    a.emit(A64Inst::LdrU64 {
        rt: R::X0,
        rn: R::SP,
        byte_offset: 16,
    }); // y_cur
    a.emit(A64Inst::LdrU64 {
        rt: R::X1,
        rn: R::SP,
        byte_offset: 24,
    }); // y_end
    a.emit(A64Inst::cmp_reg(R::X0, R::X1));
    a.emit_bcond(A64Cond::Hs, "mw_done");

    a.emit(A64Inst::LdrU8 {
        rt: R::X2,
        rn: R::X0,
        byte_offset: 0,
    }); // ch
    a.emit(A64Inst::AddImm {
        rd: R::X0,
        rn: R::X0,
        imm12: 1,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X0,
        rn: R::SP,
        byte_offset: 16,
    });

    a.emit(A64Inst::LdrU64 {
        rt: R::X3,
        rn: R::SP,
        byte_offset: 56,
    }); // rstride
    a.emit(A64Inst::Mul {
        rd: R::X0,
        rn: R::X2,
        rm: R::X3,
    });
    a.emit(A64Inst::LdrU64 {
        rt: R::X3,
        rn: R::SP,
        byte_offset: 0,
    }); // scr
    a.emit(A64Inst::AddReg {
        rd: R::X0,
        rn: R::X0,
        rm: R::X3,
    }); // eq_ptr
    a.emit(A64Inst::LdrU64 {
        rt: R::X1,
        rn: R::SP,
        byte_offset: 8,
    }); // dp_ptr
    a.emit(A64Inst::LdrU64 {
        rt: R::X2,
        rn: R::SP,
        byte_offset: 32,
    }); // rem_w = W

    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: 0,
        hw: 0,
    }); // carry = 0
    a.emit(A64Inst::Movz {
        rd: R::X9,
        imm16: 1,
        hw: 0,
    }); // phc = 1
    a.emit(A64Inst::Movz {
        rd: R::X10,
        imm16: 0,
        hw: 0,
    }); // mhc = 0
    a.emit(A64Inst::Movn {
        rd: R::X11,
        imm16: 0,
        hw: 0,
    }); // ONES = !0

    let cset_cy_a = A64Inst::cset(R::X13, A64Cond::Hs).map_err(Aarch64LowerError::EncodeFailed)?;
    let cset_cy_b = A64Inst::cset(R::X14, A64Cond::Hs).map_err(Aarch64LowerError::EncodeFailed)?;

    a.label("mw_word_loop");
    a.emit(A64Inst::LdrU64 {
        rt: R::X3,
        rn: R::X0,
        byte_offset: 0,
    }); // eq
    a.emit(A64Inst::LdrU64 {
        rt: R::X4,
        rn: R::X1,
        byte_offset: 0,
    }); // pv
    a.emit(A64Inst::LdrU64 {
        rt: R::X5,
        rn: R::X1,
        byte_offset: 8,
    }); // mv
    a.emit(A64Inst::OrrReg {
        rd: R::X6,
        rn: R::X3,
        rm: R::X5,
    }); // xv = eq | mv
    a.emit(A64Inst::AndReg {
        rd: R::X7,
        rn: R::X3,
        rm: R::X4,
    }); // a = eq & pv
    a.emit(A64Inst::AddsReg {
        rd: R::X12,
        rn: R::X7,
        rm: R::X4,
    }); // u = a + pv (sets C)
    a.emit(cset_cy_a);
    a.emit(A64Inst::AddsReg {
        rd: R::X12,
        rn: R::X12,
        rm: R::X8,
    }); // v = u + carry (sets C)
    a.emit(cset_cy_b);
    a.emit(A64Inst::OrrReg {
        rd: R::X8,
        rn: R::X13,
        rm: R::X14,
    }); // carry = cy_a | cy_b
    a.emit(A64Inst::EorReg {
        rd: R::X12,
        rn: R::X12,
        rm: R::X4,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X12,
        rn: R::X12,
        rm: R::X3,
    }); // xh = (v ^ pv) | eq
    a.emit(A64Inst::OrrReg {
        rd: R::X13,
        rn: R::X12,
        rm: R::X4,
    });
    a.emit(A64Inst::EorReg {
        rd: R::X13,
        rn: R::X13,
        rm: R::X11,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X13,
        rn: R::X5,
        rm: R::X13,
    }); // ph = mv | ~(xh | pv)
    a.emit(A64Inst::AndReg {
        rd: R::X14,
        rn: R::X4,
        rm: R::X12,
    }); // mh = pv & xh
    a.emit(A64Inst::LslImm {
        rd: R::X15,
        rn: R::X13,
        shamt: 1,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X15,
        rn: R::X15,
        rm: R::X9,
    }); // sp_word = (ph << 1) | phc
    a.emit(A64Inst::LslImm {
        rd: R::X16,
        rn: R::X14,
        shamt: 1,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X16,
        rn: R::X16,
        rm: R::X10,
    }); // sm_word = (mh << 1) | mhc
    a.emit(A64Inst::LsrImm {
        rd: R::X9,
        rn: R::X13,
        shamt: 63,
    }); // next phc
    a.emit(A64Inst::LsrImm {
        rd: R::X10,
        rn: R::X14,
        shamt: 63,
    }); // next mhc
    a.emit(A64Inst::OrrReg {
        rd: R::X17,
        rn: R::X6,
        rm: R::X15,
    });
    a.emit(A64Inst::EorReg {
        rd: R::X17,
        rn: R::X17,
        rm: R::X11,
    });
    a.emit(A64Inst::OrrReg {
        rd: R::X17,
        rn: R::X16,
        rm: R::X17,
    }); // pn = sm_word | ~(xv | sp_word)
    a.emit(A64Inst::AndReg {
        rd: R::X7,
        rn: R::X15,
        rm: R::X6,
    }); // mn = sp_word & xv
    a.emit(A64Inst::StrU64 {
        rt: R::X17,
        rn: R::X1,
        byte_offset: 0,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X7,
        rn: R::X1,
        byte_offset: 8,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X0,
        rn: R::X0,
        imm12: 8,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X1,
        rn: R::X1,
        imm12: 16,
    });
    a.emit(A64Inst::SubsImm {
        rd: R::X2,
        rn: R::X2,
        imm12: 1,
    });
    a.emit_bcond(A64Cond::Ne, "mw_word_loop");

    // Score update from top block's X13 = ph_top and X14 = mh_top
    a.emit(A64Inst::LdrU64 {
        rt: R::X3,
        rn: R::SP,
        byte_offset: 40,
    }); // tpos
    a.emit(A64Inst::LdrU64 {
        rt: R::X4,
        rn: R::SP,
        byte_offset: 48,
    }); // score
    a.emit(A64Inst::LsrReg {
        rd: R::X5,
        rn: R::X13,
        rm: R::X3,
    });
    a.emit(A64Inst::AndImm {
        rd: R::X5,
        rn: R::X5,
        imm: 1,
    });
    a.emit(A64Inst::LsrReg {
        rd: R::X6,
        rn: R::X14,
        rm: R::X3,
    });
    a.emit(A64Inst::AndImm {
        rd: R::X6,
        rn: R::X6,
        imm: 1,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X4,
        rn: R::X4,
        rm: R::X5,
    });
    a.emit(A64Inst::SubReg {
        rd: R::X4,
        rn: R::X4,
        rm: R::X6,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X4,
        rn: R::SP,
        byte_offset: 48,
    });
    a.emit_b("mw_row_loop");

    a.label("mw_done");
    a.emit(A64Inst::LdrU64 {
        rt: R::X0,
        rn: R::SP,
        byte_offset: 48,
    });
    a.emit_b("epilogue");

    a.label("bad_args");
    a.emit(A64Inst::Movn {
        rd: R::X0,
        imm16: 0,
        hw: 0,
    });

    a.label("epilogue");
    a.emit(A64Inst::AddImm {
        rd: R::SP,
        rn: R::SP,
        imm12: LEVENSHTEIN_A64_STACK_BYTES as u16,
    });
    a.emit(A64Inst::ret_lr());

    let insts = a.resolve()?;
    let static_inst_count = insts.len() as u64;
    finalize_superopt_a64_kernel(
        SuperoptAarch64Kernel::LevenshteinA64,
        insts,
        LEVENSHTEIN_A64_STACK_BYTES,
        Aarch64StepBound::DynamicLoop { static_inst_count },
    )
}

// ============================================================================
// 4. `literal_find_a64`: 8-Byte SWAR 2-Byte Filter + Zero-Overread Tail
// ============================================================================

/// Emit `literal_find_a64(ctx=x0, io=x1, op=x2, len=x3) -> x0`.
///
/// Exact 4-arg ABI matching `kernels/search/literal_find.nssa` and `literal_find_avx512`:
/// - `op != 1` -> `-44`
/// - `(u64)len > 65536 || needle_len == 0 || needle_len > 64` -> `-1`
/// - not found (including `needle_len > len`) -> `-2`
/// - found -> first match offset `0..=len - needle_len`
/// - ZERO writes to `ctx` or `io`, ZERO stack usage (`0 B`), ZERO callee-saved writes.
pub fn emit_literal_find_a64() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    use A64Reg as R;
    let mut a = TypedA64Asm::with_capacity(140);

    // 1. op == 1 check -> else -44
    a.emit(A64Inst::cmp_imm(R::X2, 1));
    a.emit_bcond(A64Cond::Ne, "bad_op");

    // 2. len <= 65536 check -> else -1
    a.emit(A64Inst::Movz {
        rd: R::X4,
        imm16: 1,
        hw: 1,
    }); // 0x10000 = 65536
    a.emit(A64Inst::cmp_reg(R::X3, R::X4));
    a.emit_bcond(A64Cond::Hi, "bad_len");

    // 3. needle_len = *(u64*)(ctx + 0) in 1..=64 -> else -1
    a.emit(A64Inst::LdrU64 {
        rt: R::X4,
        rn: R::X0,
        byte_offset: 0,
    });
    a.emit_cbz(R::X4, "bad_len");
    a.emit(A64Inst::cmp_imm(
        R::X4,
        LITERAL_FIND_A64_MAX_NEEDLE_LEN as u16,
    ));
    a.emit_bcond(A64Cond::Hi, "bad_len");

    // 4. needle_len > len => -2 (not found)
    a.emit(A64Inst::cmp_reg(R::X4, R::X3));
    a.emit_bcond(A64Cond::Hi, "not_found");

    // 5. Prepare needle ptr (X5), span (X6 = needle_len - 1), limit (X7 = len - span)
    a.emit(A64Inst::AddImm {
        rd: R::X5,
        rn: R::X0,
        imm12: 8,
    });
    a.emit(A64Inst::SubImm {
        rd: R::X6,
        rn: R::X4,
        imm12: 1,
    });
    a.emit(A64Inst::SubReg {
        rd: R::X7,
        rn: R::X3,
        rm: R::X6,
    });

    // first = needle[0] (X8), last = needle[span] (X9)
    a.emit(A64Inst::LdrU8 {
        rt: R::X8,
        rn: R::X5,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X5,
        rm: R::X6,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X9,
        rn: R::X9,
        byte_offset: 0,
    });

    // SWAR constants & broadcast first/last bytes
    a.emit_mov_imm64(R::X10, 0x0101_0101_0101_0101);
    a.emit_mov_imm64(R::X11, 0x8080_8080_8080_8080);
    a.emit(A64Inst::Mul {
        rd: R::X12,
        rn: R::X8,
        rm: R::X10,
    }); // bcast_first
    a.emit(A64Inst::Mul {
        rd: R::X13,
        rn: R::X9,
        rm: R::X10,
    }); // bcast_last
    a.emit(A64Inst::Movn {
        rd: R::X14,
        imm16: 0,
        hw: 0,
    }); // ONES = !0
    a.emit(A64Inst::Movz {
        rd: R::X2,
        imm16: 0,
        hw: 0,
    }); // pos = 0

    // 6. 8-byte SWAR 2-byte filter hot loop (guaranteed pos + span + 8 <= len)
    a.label("swar_loop");
    a.emit(A64Inst::AddImm {
        rd: R::X15,
        rn: R::X2,
        imm12: 8,
    });
    a.emit(A64Inst::cmp_reg(R::X15, R::X7));
    a.emit_bcond(A64Cond::Hi, "tail_loop");

    a.emit(A64Inst::AddReg {
        rd: R::X15,
        rn: R::X1,
        rm: R::X2,
    });
    a.emit(A64Inst::LdrU64 {
        rt: R::X16,
        rn: R::X15,
        byte_offset: 0,
    }); // w0 = *(u64*)(io + pos)
    a.emit(A64Inst::AddReg {
        rd: R::X15,
        rn: R::X15,
        rm: R::X6,
    });
    a.emit(A64Inst::LdrU64 {
        rt: R::X17,
        rn: R::X15,
        byte_offset: 0,
    }); // w1 = *(u64*)(io + pos + span)

    // m0 = has_zero_byte(w0 ^ bcast_first)
    a.emit(A64Inst::EorReg {
        rd: R::X16,
        rn: R::X16,
        rm: R::X12,
    });
    a.emit(A64Inst::SubReg {
        rd: R::X15,
        rn: R::X16,
        rm: R::X10,
    });
    a.emit(A64Inst::EorReg {
        rd: R::X16,
        rn: R::X16,
        rm: R::X14,
    });
    a.emit(A64Inst::AndReg {
        rd: R::X15,
        rn: R::X15,
        rm: R::X16,
    });
    a.emit(A64Inst::AndReg {
        rd: R::X15,
        rn: R::X15,
        rm: R::X11,
    });

    // m1 = has_zero_byte(w1 ^ bcast_last)
    a.emit(A64Inst::EorReg {
        rd: R::X17,
        rn: R::X17,
        rm: R::X13,
    });
    a.emit(A64Inst::SubReg {
        rd: R::X16,
        rn: R::X17,
        rm: R::X10,
    });
    a.emit(A64Inst::EorReg {
        rd: R::X17,
        rn: R::X17,
        rm: R::X14,
    });
    a.emit(A64Inst::AndReg {
        rd: R::X16,
        rn: R::X16,
        rm: R::X17,
    });
    a.emit(A64Inst::AndReg {
        rd: R::X16,
        rn: R::X16,
        rm: R::X11,
    });

    // cand = m0 & m1
    a.emit(A64Inst::AndReg {
        rd: R::X15,
        rn: R::X15,
        rm: R::X16,
    });
    a.emit_cbnz(R::X15, "swar_cand");
    a.emit(A64Inst::AddImm {
        rd: R::X2,
        rn: R::X2,
        imm12: 8,
    });
    a.emit_b("swar_loop");

    // Candidate byte-lane verification
    a.label("swar_cand");
    a.emit(A64Inst::Movz {
        rd: R::X16,
        imm16: 0,
        hw: 0,
    }); // k = 0
    a.label("cand_bit_loop");
    a.emit_cbz(R::X15, "swar_next");
    a.emit(A64Inst::AndImm {
        rd: R::X17,
        rn: R::X15,
        imm: 0x80,
    });
    a.emit_cbz(R::X17, "cand_shift");

    // cand_pos = pos + k in X0; verify all needle bytes j in 0..=span (eliminates any
    // Mycroft SWAR cross-byte borrow false positive on adjacent 0x00/0x01 bytes).
    a.emit(A64Inst::AddReg {
        rd: R::X0,
        rn: R::X2,
        rm: R::X16,
    });
    a.emit(A64Inst::Movz {
        rd: R::X3,
        imm16: 0,
        hw: 0,
    });
    a.label("vfy_loop");
    a.emit(A64Inst::cmp_reg(R::X3, R::X6));
    a.emit_bcond(A64Cond::Hi, "found");
    a.emit(A64Inst::AddReg {
        rd: R::X4,
        rn: R::X1,
        rm: R::X0,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X4,
        rn: R::X4,
        rm: R::X3,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X4,
        rn: R::X4,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X17,
        rn: R::X5,
        rm: R::X3,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X17,
        rn: R::X17,
        byte_offset: 0,
    });
    a.emit(A64Inst::cmp_reg(R::X4, R::X17));
    a.emit_bcond(A64Cond::Ne, "cand_shift");
    a.emit(A64Inst::AddImm {
        rd: R::X3,
        rn: R::X3,
        imm12: 1,
    });
    a.emit_b("vfy_loop");

    a.label("cand_shift");
    a.emit(A64Inst::LsrImm {
        rd: R::X15,
        rn: R::X15,
        shamt: 8,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X16,
        rn: R::X16,
        imm12: 1,
    });
    a.emit_b("cand_bit_loop");

    a.label("swar_next");
    a.emit(A64Inst::AddImm {
        rd: R::X2,
        rn: R::X2,
        imm12: 8,
    });
    a.emit_b("swar_loop");

    // 7. Scalar tail for remaining pos < limit
    a.label("tail_loop");
    a.emit(A64Inst::cmp_reg(R::X2, R::X7));
    a.emit_bcond(A64Cond::Hs, "not_found");
    a.emit(A64Inst::AddReg {
        rd: R::X15,
        rn: R::X1,
        rm: R::X2,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X16,
        rn: R::X15,
        byte_offset: 0,
    });
    a.emit(A64Inst::cmp_reg(R::X16, R::X8));
    a.emit_bcond(A64Cond::Ne, "tail_next");
    a.emit(A64Inst::AddReg {
        rd: R::X15,
        rn: R::X15,
        rm: R::X6,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X16,
        rn: R::X15,
        byte_offset: 0,
    });
    a.emit(A64Inst::cmp_reg(R::X16, R::X9));
    a.emit_bcond(A64Cond::Ne, "tail_next");
    a.emit(A64Inst::mov_reg(R::X0, R::X2));
    a.emit(A64Inst::cmp_imm(R::X6, 1));
    a.emit_bcond(A64Cond::Ls, "found");

    a.emit(A64Inst::Movz {
        rd: R::X3,
        imm16: 1,
        hw: 0,
    });
    a.label("tail_vfy");
    a.emit(A64Inst::cmp_reg(R::X3, R::X6));
    a.emit_bcond(A64Cond::Hs, "found");
    a.emit(A64Inst::AddReg {
        rd: R::X4,
        rn: R::X1,
        rm: R::X0,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X4,
        rn: R::X4,
        rm: R::X3,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X4,
        rn: R::X4,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X17,
        rn: R::X5,
        rm: R::X3,
    });
    a.emit(A64Inst::LdrU8 {
        rt: R::X17,
        rn: R::X17,
        byte_offset: 0,
    });
    a.emit(A64Inst::cmp_reg(R::X4, R::X17));
    a.emit_bcond(A64Cond::Ne, "tail_next");
    a.emit(A64Inst::AddImm {
        rd: R::X3,
        rn: R::X3,
        imm12: 1,
    });
    a.emit_b("tail_vfy");

    a.label("tail_next");
    a.emit(A64Inst::AddImm {
        rd: R::X2,
        rn: R::X2,
        imm12: 1,
    });
    a.emit_b("tail_loop");

    // 8. Return paths
    a.label("found");
    a.emit(A64Inst::ret_lr());

    a.label("not_found");
    a.emit(A64Inst::Movn {
        rd: R::X0,
        imm16: 1,
        hw: 0,
    });
    a.emit(A64Inst::ret_lr());

    a.label("bad_len");
    a.emit(A64Inst::Movn {
        rd: R::X0,
        imm16: 0,
        hw: 0,
    });
    a.emit(A64Inst::ret_lr());

    a.label("bad_op");
    a.emit(A64Inst::Movn {
        rd: R::X0,
        imm16: 43,
        hw: 0,
    });
    a.emit(A64Inst::ret_lr());

    let insts = a.resolve()?;
    let static_inst_count = insts.len() as u64;
    finalize_superopt_a64_kernel(
        SuperoptAarch64Kernel::LiteralFindA64,
        insts,
        LITERAL_FIND_A64_STACK_BYTES,
        Aarch64StepBound::DynamicLoop { static_inst_count },
    )
}

// ============================================================================
// Mandatory Superopt AArch64 Translation Validation (`verify_superopt_a64_tv`)
// ============================================================================

fn run_decoded_superopt_checked(
    decoded: &[A64Inst],
    ctx: &[u8],
    io: &[u8],
    arg2: u64,
    arg3: u64,
    frame_bytes: u32,
    fuel: u64,
) -> Result<(i64, Vec<u8>), Aarch64LowerError> {
    const CTX_BASE: u64 = 0x0010_0000;
    const IO_BASE: u64 = 0x0100_0000;
    const SP_INIT: u64 = 0x7FFF_0000_0000_0000;
    const RET_ADDR: u64 = 0xDEAD_BEEF_0000_0000;

    let mut st = A64EvalState::aapcs64_entry(&[CTX_BASE, IO_BASE, arg2, arg3], SP_INIT, RET_ADDR);
    for off in 1..=u64::from(frame_bytes) {
        st.mem.insert(SP_INIT - off, 0xA5);
    }
    // Poison unused caller-saved registers x4..=x17 with non-zero canaries to catch uninitialized reads.
    for r in 4usize..18usize {
        st.regs[r] = 0xDEAD_C0DE_0000_0000u64 | ((r as u64) << 8) | 0x5A;
    }
    for r in 18usize..=29usize {
        st.regs[r] = 0xA5A5_0000_0000_0000u64 | ((r as u64) << 16) | 0xCAFE;
    }
    st.write_bytes(CTX_BASE, ctx);
    st.write_bytes(IO_BASE, io);

    let end = eval_a64_insts(decoded, st, fuel).map_err(|e| {
        Aarch64LowerError::TranslationValidationFailed {
            detail: format!("superopt decoded A64 eval failed: {e}"),
        }
    })?;
    if !end.halted || end.sp != SP_INIT || end.regs[30] != RET_ADDR {
        return Err(Aarch64LowerError::TranslationValidationFailed {
            detail: "superopt decoded A64 failed halt/SP/LR preservation".to_string(),
        });
    }
    for r in 18usize..=29usize {
        let expected = 0xA5A5_0000_0000_0000u64 | ((r as u64) << 16) | 0xCAFE;
        if end.regs[r] != expected {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!("superopt decoded A64 clobbered callee-saved x{r}"),
            });
        }
    }
    let mut out_io = vec![0u8; io.len()];
    for (i, slot) in out_io.iter_mut().enumerate() {
        *slot = *end.mem.get(&(IO_BASE + i as u64)).unwrap_or(&0);
    }
    Ok((end.regs[0] as i64, out_io))
}

/// Mandatory behavioral Translation Validation for any flagship AArch64 superopt kernel over its
/// **decoded** machine-word stream against its pure Rust reference specification.
pub fn verify_superopt_a64_tv(
    kind: SuperoptAarch64Kernel,
    emitted_machine_bytes: &[u8],
    expected_frame_bytes: u32,
) -> Result<A64TvWitness, Aarch64LowerError> {
    let decoded = decode_stream(emitted_machine_bytes).map_err(|e| {
        Aarch64LowerError::LapRoundtripMismatch {
            detail: format!("superopt TV decode_stream failed: {e}"),
        }
    })?;
    verify_a64_static_cfg_and_sp(&decoded, expected_frame_bytes)?;

    let mut cases_passed: usize = 0;
    match kind {
        SuperoptAarch64Kernel::Adler32A64 => {
            let cases: [(i64, Vec<u8>); 7] = [
                (1, vec![]),
                (1, vec![0x42]),
                (1, b"1234567".to_vec()),
                (1, b"12345678".to_vec()),
                (1, b"123456789".to_vec()),
                (0x1234_5678, vec![0xFFu8; 64]),
                (0, (0u8..33u8).collect()),
            ];
            for (init, data) in cases {
                let len = data.len() as i64;
                let expected = ref_adler32_a64(init, len, &data);
                let (got, _) = run_decoded_superopt_checked(
                    &decoded,
                    &[],
                    &data,
                    init as u64,
                    len as u64,
                    expected_frame_bytes,
                    50_000,
                )?;
                if got != expected {
                    return Err(Aarch64LowerError::TranslationValidationFailed {
                        detail: format!(
                            "adler32_a64 TV mismatch (init={init}, len={len}): ref={expected}, a64={got}"
                        ),
                    });
                }
                cases_passed += 1;
            }
            for bad_len in [(ADLER32_MAX_LEN as i64) + 1, i64::MIN, -1] {
                let expected = ref_adler32_a64(1, bad_len, &[]);
                let (got, _) = run_decoded_superopt_checked(
                    &decoded,
                    &[],
                    &[],
                    1,
                    bad_len as u64,
                    expected_frame_bytes,
                    50_000,
                )?;
                if got != expected {
                    return Err(Aarch64LowerError::TranslationValidationFailed {
                        detail: format!(
                            "adler32_a64 bad_len={bad_len} TV mismatch: ref={expected}, a64={got}"
                        ),
                    });
                }
                cases_passed += 1;
            }
        }
        SuperoptAarch64Kernel::Blake3CompressA64 => {
            let mut ctx = vec![0u8; 48];
            for (i, w) in BLAKE3_IV.iter().enumerate() {
                ctx[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
            }
            ctx[32..40].copy_from_slice(&7u64.to_le_bytes());
            ctx[40..44].copy_from_slice(&64u32.to_le_bytes());
            ctx[44..48].copy_from_slice(&11u32.to_le_bytes());
            let mut io = vec![0u8; 128];
            for (i, b) in io.iter_mut().take(64).enumerate() {
                *b = (i as u8).wrapping_mul(37).wrapping_add(5);
            }
            for op in [1i64, 2, 0, 3, -1] {
                let (exp_rc, exp_io) = ref_blake3_compress_a64(&ctx, &io, op);
                let (got_rc, got_io) = run_decoded_superopt_checked(
                    &decoded,
                    &ctx,
                    &io,
                    op as u64,
                    64,
                    expected_frame_bytes,
                    50_000,
                )?;
                if got_rc != exp_rc || got_io != exp_io {
                    return Err(Aarch64LowerError::TranslationValidationFailed {
                        detail: format!(
                            "blake3_compress_a64 TV mismatch (op={op}): ref_rc={exp_rc}, a64_rc={got_rc}"
                        ),
                    });
                }
                cases_passed += 1;
            }
        }
        SuperoptAarch64Kernel::LevenshteinA64 => {
            let pairs: [(&[u8], &[u8]); 6] = [
                (b"", b""),
                (b"", b"hello"),
                (b"a", b"bcdaef"),
                (b"z", b"bcdaef"),
                (b"kitten", b"sitting"),
                (
                    b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdefX",
                    b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdefYZ123",
                ),
            ];
            for (x, y) in pairs {
                let m = x.len() as i64;
                let n = y.len() as i64;
                let mut io = Vec::with_capacity(x.len() + y.len());
                io.extend_from_slice(x);
                let y_off = io.len() as u64;
                io.extend_from_slice(y);
                let mut ctx = vec![0u8; 16 + 4096];
                ctx[0..8].copy_from_slice(&0u64.to_le_bytes());
                ctx[8..16].copy_from_slice(&y_off.to_le_bytes());
                let expected = ref_levenshtein_a64(m, n, x, y);
                let (got, _) = run_decoded_superopt_checked(
                    &decoded,
                    &ctx,
                    &io,
                    m as u64,
                    n as u64,
                    expected_frame_bytes,
                    250_000,
                )?;
                if got != expected {
                    return Err(Aarch64LowerError::TranslationValidationFailed {
                        detail: format!(
                            "levenshtein_a64 TV mismatch (m={m}, n={n}): ref={expected}, a64={got}"
                        ),
                    });
                }
                cases_passed += 1;
            }
            for (bad_m, bad_n) in [(5i64, 3i64), (0, i64::MIN), (0, -1)] {
                let expected = ref_levenshtein_a64(bad_m, bad_n, &[], &[]);
                let (got, _) = run_decoded_superopt_checked(
                    &decoded,
                    &[0u8; 32],
                    &[],
                    bad_m as u64,
                    bad_n as u64,
                    expected_frame_bytes,
                    50_000,
                )?;
                if got != expected {
                    return Err(Aarch64LowerError::TranslationValidationFailed {
                        detail: format!(
                            "levenshtein_a64 bad_args ({bad_m},{bad_n}) TV mismatch: ref={expected}, a64={got}"
                        ),
                    });
                }
                cases_passed += 1;
            }
        }
        SuperoptAarch64Kernel::LiteralFindA64 => {
            let cases: [(i64, &[u8], &[u8]); 8] = [
                (1, b"a", b"abc"),
                (1, b"z", b"abc"),
                (1, b"needle", b"xx_needle_yy"),
                (1, b"012345678", b"abcdefgh0123456789xyz"),
                (1, b"too_long_needle", b"short"),
                (1, b"", b"abc"),
                (0, b"a", b"abc"),
                (2, b"a", b"abc"),
            ];
            for (op, needle, hay) in cases {
                let mut ctx = vec![0u8; 8 + needle.len()];
                ctx[0..8].copy_from_slice(&(needle.len() as u64).to_le_bytes());
                ctx[8..].copy_from_slice(needle);
                let expected = ref_literal_find_a64(&ctx, hay, op, hay.len() as i64);
                let (got, _) = run_decoded_superopt_checked(
                    &decoded,
                    &ctx,
                    hay,
                    op as u64,
                    hay.len() as u64,
                    expected_frame_bytes,
                    50_000,
                )?;
                if got != expected {
                    return Err(Aarch64LowerError::TranslationValidationFailed {
                        detail: format!(
                            "literal_find_a64 TV mismatch (op={op}, nlen={}, hlen={}): ref={expected}, a64={got}",
                            needle.len(),
                            hay.len()
                        ),
                    });
                }
                cases_passed += 1;
            }
            // High-bit invalid length admission check
            let mut ctx = vec![0u8; 16];
            ctx[0..8].copy_from_slice(&1u64.to_le_bytes());
            ctx[8] = b'a';
            let expected = ref_literal_find_a64(&ctx, &[], 1, i64::MIN);
            let (got, _) = run_decoded_superopt_checked(
                &decoded,
                &ctx,
                &[],
                1,
                i64::MIN as u64,
                expected_frame_bytes,
                50_000,
            )?;
            if got != expected {
                return Err(Aarch64LowerError::TranslationValidationFailed {
                    detail: format!(
                        "literal_find_a64 high-bit len TV mismatch: ref={expected}, a64={got}"
                    ),
                });
            }
            cases_passed += 1;
        }
    }

    A64TvWitness::build_bound(
        kind.as_str().to_string(),
        A64TvMode::StaticDecodedAndReference,
        emitted_machine_bytes,
        None,
        expected_frame_bytes,
        cases_passed,
        false,
    )
}

fn finalize_superopt_a64_kernel(
    kind: SuperoptAarch64Kernel,
    insts: Vec<A64Inst>,
    stack_bytes: u32,
    step_bound: Aarch64StepBound,
) -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    let mut kernel =
        finalize_aarch64_kernel(kind.as_str().to_string(), insts, stack_bytes, step_bound)?;
    let tv_witness = verify_superopt_a64_tv(kind, &kernel.bytes, kernel.static_stack_bound_bytes)?;
    tv_witness.verify_bytes(&kernel.bytes)?;
    kernel.tv_witness = tv_witness;
    Ok(kernel)
}

// ============================================================================
// Pure Rust Reference Specifications for All 4 Flagship Kernels
// ============================================================================

/// Pure Rust reference for `adler32_a64`.
pub fn ref_adler32_a64(init: i64, len: i64, data: &[u8]) -> i64 {
    adler32_reference_checked(init, len, data)
}

/// Pure Rust reference for `blake3_compress_a64`.
/// Returns `(ret_code, io_out_64_bytes)` given `ctx[0..48)` and `io[0..128)`.
pub fn ref_blake3_compress_a64(ctx: &[u8], io: &[u8], op: i64) -> (i64, Vec<u8>) {
    let mut out_io = io.to_vec();
    if op != 1 && op != 2 {
        return (-44, out_io);
    }
    let mut cv = [0u32; 8];
    for (i, slot) in cv.iter_mut().enumerate() {
        *slot = u32::from_le_bytes([ctx[4 * i], ctx[4 * i + 1], ctx[4 * i + 2], ctx[4 * i + 3]]);
    }
    let counter = u64::from_le_bytes([
        ctx[32], ctx[33], ctx[34], ctx[35], ctx[36], ctx[37], ctx[38], ctx[39],
    ]);
    let block_len = u32::from_le_bytes([ctx[40], ctx[41], ctx[42], ctx[43]]);
    let flags = u32::from_le_bytes([ctx[44], ctx[45], ctx[46], ctx[47]]);
    let mut block = [0u32; 16];
    for (i, slot) in block.iter_mut().enumerate() {
        *slot = u32::from_le_bytes([io[4 * i], io[4 * i + 1], io[4 * i + 2], io[4 * i + 3]]);
    }
    let out_words = blake3_compress_reference(&cv, &block, counter, block_len, flags);
    let words_to_write = if op == 1 { 16 } else { 8 };
    for (i, w) in out_words.iter().take(words_to_write).enumerate() {
        let base = 64 + 4 * i;
        out_io[base..base + 4].copy_from_slice(&w.to_le_bytes());
    }
    (if op == 1 { 64 } else { 32 }, out_io)
}

/// Pure Rust reference for `levenshtein_a64`.
pub fn ref_levenshtein_a64(m: i64, n: i64, x: &[u8], y: &[u8]) -> i64 {
    let mu = m as u64;
    let nu = n as u64;
    if nu > LEVENSHTEIN_MAX_LEN || mu > nu {
        return -1;
    }
    reference_levenshtein(&x[..mu as usize], &y[..nu as usize]) as i64
}

/// Pure Rust reference for `literal_find_a64`.
pub fn ref_literal_find_a64(ctx: &[u8], io: &[u8], op: i64, len: i64) -> i64 {
    if op != 1 {
        return -44;
    }
    let lenu = len as u64;
    if lenu > LITERAL_FIND_A64_MAX_LEN {
        return -1;
    }
    if ctx.len() < 8 {
        return -1;
    }
    let needle_len = u64::from_le_bytes([
        ctx[0], ctx[1], ctx[2], ctx[3], ctx[4], ctx[5], ctx[6], ctx[7],
    ]);
    if needle_len == 0 || needle_len > LITERAL_FIND_A64_MAX_NEEDLE_LEN {
        return -1;
    }
    if needle_len > lenu {
        return -2;
    }
    let nlen = needle_len as usize;
    let hlen = lenu as usize;
    let needle = &ctx[8..8 + nlen];
    let hay = &io[..hlen];
    for pos in 0..=(hlen - nlen) {
        if &hay[pos..pos + nlen] == needle {
            return pos as i64;
        }
    }
    -2
}

// ============================================================================
// Deterministic Architectural Model Runner (`Aarch64FormalModelSim`)
// ============================================================================

/// Result of executing a lowered AArch64 kernel under the deterministic architectural
/// evaluator (`eval_a64_insts`), including callee-saved register preservation verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct A64ModelRunResult {
    pub ret_val: i64,
    pub steps: u64,
    pub callee_saved_preserved: bool,
    pub sp_preserved: bool,
    pub out_io: Vec<u8>,
    pub provenance: Aarch64ExecutionProvenance,
}

/// Execute any 4-arg AAPCS64 kernel `(x0=ctx, x1=io, x2=arg2, x3=arg3)` under the
/// deterministic architectural evaluator [`eval_a64_insts`], poisoning `x18..=x29` with
/// distinct non-zero canaries and asserting exact preservation on return.
pub fn run_a64_kernel_formal_model(
    kernel: &Aarch64LoweredKernel,
    ctx: &[u8],
    io: &[u8],
    arg2: u64,
    arg3: u64,
    fuel: u64,
) -> Result<A64ModelRunResult, A64EvalError> {
    const CTX_BASE: u64 = 0x0010_0000;
    const IO_BASE: u64 = 0x0100_0000;
    const SP_INIT: u64 = 0x0008_0000;
    const RET_ADDR: u64 = 0xDEAD_BEEF_0000_0000;

    let mut st = A64EvalState::aapcs64_entry(&[CTX_BASE, IO_BASE, arg2, arg3], SP_INIT, RET_ADDR);
    // Poison x18..=x29 with distinct canaries to verify AAPCS64 callee-saved preservation
    for r in 18usize..=29usize {
        st.regs[r] = 0xA5A5_0000_0000_0000u64 | ((r as u64) << 16) | 0xCAFE;
    }
    st.write_bytes(CTX_BASE, ctx);
    st.write_bytes(IO_BASE, io);

    let end = eval_a64_insts(&kernel.insts, st, fuel)?;

    let mut callee_saved_preserved = end.regs[30] == RET_ADDR;
    for r in 18usize..=29usize {
        let expected = 0xA5A5_0000_0000_0000u64 | ((r as u64) << 16) | 0xCAFE;
        if end.regs[r] != expected {
            callee_saved_preserved = false;
        }
    }
    let sp_preserved = end.sp == SP_INIT;

    let mut out_io = vec![0u8; io.len()];
    for (i, slot) in out_io.iter_mut().enumerate() {
        *slot = *end.mem.get(&(IO_BASE + i as u64)).unwrap_or(&0);
    }

    Ok(A64ModelRunResult {
        ret_val: end.regs[0] as i64,
        steps: end.steps,
        callee_saved_preserved,
        sp_preserved,
        out_io,
        provenance: Aarch64ExecutionProvenance::Aarch64FormalModelSim,
    })
}

// ============================================================================
// Pure-Rust Static AArch64 ELF64 Batch Harness Builder (ZERO Cross-Compiler!)
// ============================================================================

/// Fixed virtual addresses inside the self-contained static AArch64 ELF64 batch harness.
const ELF_RX_VADDR: u64 = 0x0040_0000;
const ELF_START_OFF: usize = 0x0100;
const ELF_KERNEL_OFF: usize = 0x1000;
const ELF_RW_VADDR: u64 = 0x0050_0000;
const ELF_RW_MEMSZ: u64 = 0x0040_0000; // 4 MiB zero-initialized RW BSS
const HARNESS_HDR_ADDR: u64 = ELF_RW_VADDR; // 48 B request header
const HARNESS_SAVED_SP_ADDR: u64 = ELF_RW_VADDR + 0x40;
const HARNESS_OUT_ADDR: u64 = ELF_RW_VADDR + 0x80; // 16 B response header
const HARNESS_CTX_ADDR: u64 = ELF_RW_VADDR + 0x1000; // 1 MiB ctx buffer
const HARNESS_IO_ADDR: u64 = ELF_RW_VADDR + 0x0010_1000; // 1 MiB io buffer

/// Linux AArch64 syscall numbers.
const LINUX_A64_SYS_READ: u16 = 63;
const LINUX_A64_SYS_WRITE: u16 = 64;
const LINUX_A64_SYS_EXIT: u16 = 93;

/// Canary value for callee-saved register `r` (`19..=29`) in the live `qemu-aarch64` harness.
const fn harness_canary(r: u8) -> u64 {
    0xC0DE_0000_0000_0000u64 | ((r as u64) << 24) | 0x5A5A
}

/// Emit a pure-Rust static Linux AArch64 (`EM_AARCH64 = 183`) ELF64 binary wrapping `kernel`
/// inside a typed-LAP `_start` batch driver.
///
/// Protocol on `stdin` (repeated until EOF):
/// - Request header (48 bytes = `6 × u64 LE`):
///   `[ctx_len, io_len, arg2, arg3, dump_io_off, dump_io_len]`
/// - `ctx_len` bytes written to `CTX_BUF`
/// - `io_len` bytes written to `IO_BUF`
///
/// Protocol on `stdout` per request:
/// - Response header (16 bytes = `2 × u64 LE`):
///   `[ret_val_i64, abi_violation_mask]` (`abi_violation_mask == 0` iff `x19..=x29` and `sp`
///   are 100% preserved across `BL kernel`)
/// - `dump_io_len` bytes read from `IO_BUF + dump_io_off`
///
/// Every instruction in `_start` AND `kernel` is encoded exclusively via [`encode`].
pub fn build_aarch64_static_elf_harness(
    kernel: &Aarch64LoweredKernel,
) -> Result<Vec<u8>, Aarch64LowerError> {
    use A64Reg as R;

    let mut a = TypedA64Asm::with_capacity(220);

    // ------------------------------------------------------------------------
    // _start: main batch loop (lives at ELF_RX_VADDR + 0x0100)
    // ------------------------------------------------------------------------
    a.label("main_loop");
    // Read 48-byte request header from stdin (fd 0); clean exit(0) on immediate EOF
    a.emit_mov_imm64(R::X0, HARNESS_HDR_ADDR);
    a.emit(A64Inst::Movz {
        rd: R::X1,
        imm16: 48,
        hw: 0,
    });
    a.emit_bl("read_exact_or_eof");
    a.emit_cbz(R::X0, "clean_exit");

    // Read ctx_len bytes into HARNESS_CTX_ADDR
    a.emit_mov_imm64(R::X10, HARNESS_HDR_ADDR);
    a.emit(A64Inst::LdrU64 {
        rt: R::X1,
        rn: R::X10,
        byte_offset: 0,
    });
    a.emit_cbz(R::X1, "skip_ctx");
    a.emit_mov_imm64(R::X0, HARNESS_CTX_ADDR);
    a.emit_bl("read_exact_or_eof");
    a.label("skip_ctx");

    // Read io_len bytes into HARNESS_IO_ADDR
    a.emit_mov_imm64(R::X10, HARNESS_HDR_ADDR);
    a.emit(A64Inst::LdrU64 {
        rt: R::X1,
        rn: R::X10,
        byte_offset: 8,
    });
    a.emit_cbz(R::X1, "skip_io");
    a.emit_mov_imm64(R::X0, HARNESS_IO_ADDR);
    a.emit_bl("read_exact_or_eof");
    a.label("skip_io");

    // Save current SP to HARNESS_SAVED_SP_ADDR
    a.emit_mov_imm64(R::X10, HARNESS_SAVED_SP_ADDR);
    a.emit(A64Inst::AddImm {
        rd: R::X11,
        rn: R::SP,
        imm12: 0,
    });
    a.emit(A64Inst::StrU64 {
        rt: R::X11,
        rn: R::X10,
        byte_offset: 0,
    });

    // Poison callee-saved registers x19..=x29 with deterministic canaries
    let saved_regs = [
        R::X19,
        R::X20,
        R::X21,
        R::X22,
        R::X23,
        R::X24,
        R::X25,
        R::X26,
        R::X27,
        R::X28,
        R::X29,
    ];
    for &r in &saved_regs {
        a.emit_mov_imm64(r, harness_canary(r.enc()));
    }

    // Load AAPCS64 arguments (x0=ctx, x1=io, x2=arg2, x3=arg3) and BL to kernel at +0x1000
    a.emit_mov_imm64(R::X10, HARNESS_HDR_ADDR);
    a.emit(A64Inst::LdrU64 {
        rt: R::X2,
        rn: R::X10,
        byte_offset: 16,
    });
    a.emit(A64Inst::LdrU64 {
        rt: R::X3,
        rn: R::X10,
        byte_offset: 24,
    });
    a.emit_mov_imm64(R::X0, HARNESS_CTX_ADDR);
    a.emit_mov_imm64(R::X1, HARNESS_IO_ADDR);

    // Emit placeholder BL to fixed kernel offset (patched cleanly below)
    let bl_kernel_inst_idx = a.insts.len();
    a.emit(A64Inst::Nop);

    // Store return value x0 into HARNESS_OUT_ADDR[0..8]
    a.emit_mov_imm64(R::X10, HARNESS_OUT_ADDR);
    a.emit(A64Inst::StrU64 {
        rt: R::X0,
        rn: R::X10,
        byte_offset: 0,
    });

    // Verify SP and x19..=x29 are 100% unchanged; accumulate violation bitmask in X12
    a.emit(A64Inst::Movz {
        rd: R::X12,
        imm16: 0,
        hw: 0,
    });
    a.emit_mov_imm64(R::X13, HARNESS_SAVED_SP_ADDR);
    a.emit(A64Inst::LdrU64 {
        rt: R::X13,
        rn: R::X13,
        byte_offset: 0,
    });
    a.emit(A64Inst::AddImm {
        rd: R::X14,
        rn: R::SP,
        imm12: 0,
    });
    a.emit(A64Inst::cmp_reg(R::X13, R::X14));
    let cset_sp = A64Inst::cset(R::X14, A64Cond::Ne).map_err(Aarch64LowerError::EncodeFailed)?;
    a.emit(cset_sp);
    a.emit(A64Inst::OrrReg {
        rd: R::X12,
        rn: R::X12,
        rm: R::X14,
    });

    for (bit_idx, &r) in saved_regs.iter().enumerate() {
        a.emit_mov_imm64(R::X13, harness_canary(r.enc()));
        a.emit(A64Inst::cmp_reg(r, R::X13));
        let cset_ne =
            A64Inst::cset(R::X14, A64Cond::Ne).map_err(Aarch64LowerError::EncodeFailed)?;
        a.emit(cset_ne);
        a.emit(A64Inst::LslImm {
            rd: R::X14,
            rn: R::X14,
            shamt: (bit_idx + 1) as u8,
        });
        a.emit(A64Inst::OrrReg {
            rd: R::X12,
            rn: R::X12,
            rm: R::X14,
        });
    }
    a.emit(A64Inst::StrU64 {
        rt: R::X12,
        rn: R::X10,
        byte_offset: 8,
    });

    // Write 16-byte response header to stdout (fd 1)
    a.emit_mov_imm64(R::X0, HARNESS_OUT_ADDR);
    a.emit(A64Inst::Movz {
        rd: R::X1,
        imm16: 16,
        hw: 0,
    });
    a.emit_bl("write_all");

    // Optionally write io[dump_off .. dump_off + dump_len] to stdout
    a.emit_mov_imm64(R::X10, HARNESS_HDR_ADDR);
    a.emit(A64Inst::LdrU64 {
        rt: R::X1,
        rn: R::X10,
        byte_offset: 40,
    }); // dump_len
    a.emit_cbz(R::X1, "main_loop");
    a.emit(A64Inst::LdrU64 {
        rt: R::X11,
        rn: R::X10,
        byte_offset: 32,
    }); // dump_off
    a.emit_mov_imm64(R::X0, HARNESS_IO_ADDR);
    a.emit(A64Inst::AddReg {
        rd: R::X0,
        rn: R::X0,
        rm: R::X11,
    });
    a.emit_bl("write_all");
    a.emit_b("main_loop");

    // clean_exit: SYS_exit(0)
    a.label("clean_exit");
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 0,
        hw: 0,
    });
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: LINUX_A64_SYS_EXIT,
        hw: 0,
    });
    a.emit(A64Inst::Svc { imm16: 0 });

    // read_exact_or_eof(buf=x0, len=x1) -> x0 = 1 if read full len, 0 on clean EOF at byte 0
    // Uses x9=ptr, x10=rem, x11=total_read
    a.label("read_exact_or_eof");
    a.emit(A64Inst::mov_reg(R::X9, R::X0));
    a.emit(A64Inst::mov_reg(R::X10, R::X1));
    a.emit(A64Inst::Movz {
        rd: R::X11,
        imm16: 0,
        hw: 0,
    });
    a.label("read_loop");
    a.emit_cbz(R::X10, "read_ok");
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 0,
        hw: 0,
    }); // fd = stdin
    a.emit(A64Inst::mov_reg(R::X1, R::X9));
    a.emit(A64Inst::mov_reg(R::X2, R::X10));
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: LINUX_A64_SYS_READ,
        hw: 0,
    });
    a.emit(A64Inst::Svc { imm16: 0 });
    a.emit(A64Inst::cmp_imm(R::X0, 0));
    a.emit_bcond(A64Cond::Le, "read_eof");
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X9,
        rm: R::X0,
    });
    a.emit(A64Inst::SubReg {
        rd: R::X10,
        rn: R::X10,
        rm: R::X0,
    });
    a.emit(A64Inst::AddReg {
        rd: R::X11,
        rn: R::X11,
        rm: R::X0,
    });
    a.emit_b("read_loop");
    a.label("read_eof");
    a.emit_cbz(R::X11, "read_clean_eof");
    // Unexpected truncated stdin -> exit(2)
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 2,
        hw: 0,
    });
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: LINUX_A64_SYS_EXIT,
        hw: 0,
    });
    a.emit(A64Inst::Svc { imm16: 0 });
    a.label("read_clean_eof");
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 0,
        hw: 0,
    });
    a.emit(A64Inst::ret_lr());
    a.label("read_ok");
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 1,
        hw: 0,
    });
    a.emit(A64Inst::ret_lr());

    // write_all(buf=x0, len=x1)
    a.label("write_all");
    a.emit(A64Inst::mov_reg(R::X9, R::X0));
    a.emit(A64Inst::mov_reg(R::X10, R::X1));
    a.label("write_loop");
    a.emit_cbz(R::X10, "write_done");
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 1,
        hw: 0,
    }); // fd = stdout
    a.emit(A64Inst::mov_reg(R::X1, R::X9));
    a.emit(A64Inst::mov_reg(R::X2, R::X10));
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: LINUX_A64_SYS_WRITE,
        hw: 0,
    });
    a.emit(A64Inst::Svc { imm16: 0 });
    a.emit(A64Inst::cmp_imm(R::X0, 0));
    a.emit_bcond(A64Cond::Le, "write_err");
    a.emit(A64Inst::AddReg {
        rd: R::X9,
        rn: R::X9,
        rm: R::X0,
    });
    a.emit(A64Inst::SubReg {
        rd: R::X10,
        rn: R::X10,
        rm: R::X0,
    });
    a.emit_b("write_loop");
    a.label("write_err");
    a.emit(A64Inst::Movz {
        rd: R::X0,
        imm16: 3,
        hw: 0,
    });
    a.emit(A64Inst::Movz {
        rd: R::X8,
        imm16: LINUX_A64_SYS_EXIT,
        hw: 0,
    });
    a.emit(A64Inst::Svc { imm16: 0 });
    a.label("write_done");
    a.emit(A64Inst::ret_lr());

    let mut start_insts = a.resolve()?;

    // Patch BL from _start[bl_kernel_inst_idx] to ELF_KERNEL_OFF
    let bl_pc = ELF_START_OFF + bl_kernel_inst_idx * 4;
    let bl_delta = i32::try_from((ELF_KERNEL_OFF as i64) - (bl_pc as i64)).map_err(|_| {
        Aarch64LowerError::BranchOffsetOverflow {
            label: "kernel_entry".to_string(),
        }
    })?;
    start_insts[bl_kernel_inst_idx] = A64Inst::Bl {
        byte_offset: bl_delta,
    };

    let mut start_bytes = Vec::with_capacity(start_insts.len() * 4);
    for inst in &start_insts {
        let w = encode(inst).map_err(Aarch64LowerError::EncodeFailed)?;
        start_bytes.extend_from_slice(&w);
    }
    if ELF_START_OFF + start_bytes.len() > ELF_KERNEL_OFF {
        return Err(Aarch64LowerError::FrameTooLarge {
            bytes: ELF_START_OFF + start_bytes.len(),
            max: ELF_KERNEL_OFF,
        });
    }

    let rx_filesz = ((ELF_KERNEL_OFF + kernel.bytes.len()) + 4095) & !4095;
    let mut elf = vec![0u8; rx_filesz];

    // ELF64 Header (64 B): ET_EXEC, EM_AARCH64 = 183, e_entry = ELF_RX_VADDR + ELF_START_OFF
    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&(ELF_RX_VADDR + ELF_START_OFF as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

    // PHDR[0]: PT_LOAD (PF_R | PF_X) covering header + _start + kernel
    let ph0 = 64usize;
    elf[ph0..ph0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[ph0 + 4..ph0 + 8].copy_from_slice(&(4u32 | 1u32).to_le_bytes()); // PF_R | PF_X
    elf[ph0 + 8..ph0 + 16].copy_from_slice(&0u64.to_le_bytes()); // p_offset
    elf[ph0 + 16..ph0 + 24].copy_from_slice(&ELF_RX_VADDR.to_le_bytes());
    elf[ph0 + 24..ph0 + 32].copy_from_slice(&ELF_RX_VADDR.to_le_bytes());
    elf[ph0 + 32..ph0 + 40].copy_from_slice(&(rx_filesz as u64).to_le_bytes());
    elf[ph0 + 40..ph0 + 48].copy_from_slice(&(rx_filesz as u64).to_le_bytes());
    elf[ph0 + 48..ph0 + 56].copy_from_slice(&0x10000u64.to_le_bytes());

    // PHDR[1]: PT_LOAD (PF_R | PF_W) 4 MiB BSS RW scratch (filesz = 0, strict W^X)
    let ph1 = ph0 + 56;
    elf[ph1..ph1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[ph1 + 4..ph1 + 8].copy_from_slice(&(4u32 | 2u32).to_le_bytes()); // PF_R | PF_W
    elf[ph1 + 8..ph1 + 16].copy_from_slice(&0u64.to_le_bytes()); // p_offset
    elf[ph1 + 16..ph1 + 24].copy_from_slice(&ELF_RW_VADDR.to_le_bytes());
    elf[ph1 + 24..ph1 + 32].copy_from_slice(&ELF_RW_VADDR.to_le_bytes());
    elf[ph1 + 32..ph1 + 40].copy_from_slice(&0u64.to_le_bytes()); // p_filesz = 0 (pure BSS)
    elf[ph1 + 40..ph1 + 48].copy_from_slice(&ELF_RW_MEMSZ.to_le_bytes());
    elf[ph1 + 48..ph1 + 56].copy_from_slice(&0x10000u64.to_le_bytes());

    // Copy _start and kernel machine bytes
    elf[ELF_START_OFF..ELF_START_OFF + start_bytes.len()].copy_from_slice(&start_bytes);
    elf[ELF_KERNEL_OFF..ELF_KERNEL_OFF + kernel.bytes.len()].copy_from_slice(&kernel.bytes);

    Ok(elf)
}

/// Probe `qemu-aarch64` without hardcoding any store path: checks `NOBLE_QEMU_AARCH64` env var
/// first, then searches `PATH` for `qemu-aarch64`.
pub fn probe_qemu_aarch64() -> Option<PathBuf> {
    if let Ok(raw) = std::env::var("NOBLE_QEMU_AARCH64") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join("qemu-aarch64");
        if is_regular_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

fn is_regular_file(p: &Path) -> bool {
    std::fs::metadata(p).map(|m| m.is_file()).unwrap_or(false)
}
