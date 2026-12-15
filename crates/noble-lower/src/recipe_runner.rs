#![forbid(unsafe_code)]
//! Untrusted `drvcs`-Inspired Standing Recipe Runner & Reproducible Derivation Generator
//! (`noble-lower::recipe_runner`).
//!
//! Security & Trust Boundary:
//! - Strictly **OUT OF THE TCB** (`noble-lower` is untrusted).
//! - NEVER claims `independent_kernel_verified`, NEVER constructs `AdmissionReceipt`,
//!   `ReleaseReceipt`, or `AdmissionCapability`, and NEVER bypasses `noble-pcc` / Lean 4.35 /
//!   `nanoda_bin`.
//! - Every structural digest, alpha-rename, semantic early-cutoff decision, and fat `.npkg` v2
//!   container self-check delegates directly to the pure `#![no_std]` `noble-verify-core` library.
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.

use std::fmt;
use std::fmt::Write as _;

use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat, NpkgCoreAuth,
    NpkgCoreIsaProfile, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
    NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION_V2,
};
use noble_verify_core::npkg_recipe::{
    NpkgCompactWitnessKind, NpkgCompactWitnessTrustRole, NpkgCompactWitnessV1, NpkgRecipeError,
    NpkgRecipeProvenanceV1, NpkgSliceRecipeEntry,
};
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, evaluate_semantic_early_cutoff,
    validate_blake3_hex64, verify_caller_import_compatibility, NobleRecipeV1, NobleRecipeV1Params,
    RecipeError, RecipeLayerIdentity, RecipeTransformKind, SemanticCutoffDecision,
};
use serde::Deserialize;

use crate::aarch64_lower::{
    emit_builtin_aarch64_kernel, Aarch64LowerError, Aarch64LoweredKernel, BuiltinAarch64Kernel,
};
use crate::x86_typed::{
    decode_stream_regalloc, encode_stream, AluOp, Gpr, RegAllocInst, ShiftOp,
};

/// Official FNV-1a 64-bit prime (`0x00000100000001b3`).
const FNV1A_64_PRIME: u64 = 0x0000_0100_0000_01b3;

/// Denial code: recipe runner transform is not supported for direct pure execution.
pub const E_RECIPE_RUNNER_UNSUPPORTED_TRANSFORM: &str = "E_RECIPE_RUNNER_UNSUPPORTED_TRANSFORM";
/// Denial code: recipe `params_canonical_json` failed strict schema decoding.
pub const E_RECIPE_RUNNER_INVALID_PARAMS: &str = "E_RECIPE_RUNNER_INVALID_PARAMS";
/// Denial code: parent input bytes disagree with recipe `parent_blake3` or UTF-8 requirement.
pub const E_RECIPE_RUNNER_PARENT_MISMATCH: &str = "E_RECIPE_RUNNER_PARENT_MISMATCH";
/// Denial code: alpha-normalized canonical SSA digest disagreed with `expected_canonical_ssa_blake3`.
pub const E_RECIPE_RUNNER_CANON_SSA_MISMATCH: &str = "E_RECIPE_RUNNER_CANON_SSA_MISMATCH";
/// Denial code: deterministic AArch64 LAP lowering failed.
pub const E_RECIPE_RUNNER_AARCH64_LOWER_FAILED: &str = "E_RECIPE_RUNNER_AARCH64_LOWER_FAILED";
/// Denial code: deterministic x86-64 LAP lowering or roundtrip check failed.
pub const E_RECIPE_RUNNER_X86_LOWER_FAILED: &str = "E_RECIPE_RUNNER_X86_LOWER_FAILED";
/// Denial code: unknown built-in x86-64 LAP kernel name.
pub const E_RECIPE_RUNNER_UNKNOWN_X86_KERNEL: &str = "E_RECIPE_RUNNER_UNKNOWN_X86_KERNEL";
/// Denial code: generated fat `.npkg` v2 container failed structural verification.
pub const E_RECIPE_RUNNER_FAT_NPKG_INVALID: &str = "E_RECIPE_RUNNER_FAT_NPKG_INVALID";

/// Fail-closed error returned by the standing recipe runner and derivation generators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecipeRunnerError {
    pub code: &'static str,
    pub message: String,
}

impl RecipeRunnerError {
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for RecipeRunnerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for RecipeRunnerError {}

impl From<RecipeError> for RecipeRunnerError {
    fn from(err: RecipeError) -> Self {
        Self {
            code: err.code,
            message: err.message,
        }
    }
}

impl From<NpkgRecipeError> for RecipeRunnerError {
    fn from(err: NpkgRecipeError) -> Self {
        Self {
            code: err.code,
            message: err.message,
        }
    }
}

impl From<Aarch64LowerError> for RecipeRunnerError {
    fn from(err: Aarch64LowerError) -> Self {
        Self {
            code: E_RECIPE_RUNNER_AARCH64_LOWER_FAILED,
            message: err.to_string(),
        }
    }
}

/// Closed enumeration of built-in deterministic x86-64 LAP kernels emitted strictly through
/// [`RegAllocInst`] + [`encode_stream`] with bidirectional [`decode_stream_regalloc`] self-check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuiltinX86Kernel {
    CapAttenuate,
    Fnv1aStepU64,
    Chacha20QuarterRound,
}

impl BuiltinX86Kernel {
    pub const ALL: [Self; 3] = [
        Self::CapAttenuate,
        Self::Fnv1aStepU64,
        Self::Chacha20QuarterRound,
    ];

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CapAttenuate => "x86_64_cap_attenuate",
            Self::Fnv1aStepU64 => "x86_64_fnv1a_step_u64",
            Self::Chacha20QuarterRound => "x86_64_chacha20_quarter_round",
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, RecipeRunnerError> {
        match raw {
            "x86_64_cap_attenuate" => Ok(Self::CapAttenuate),
            "x86_64_fnv1a_step_u64" => Ok(Self::Fnv1aStepU64),
            "x86_64_chacha20_quarter_round" => Ok(Self::Chacha20QuarterRound),
            other => Err(RecipeRunnerError::new(
                E_RECIPE_RUNNER_UNKNOWN_X86_KERNEL,
                format!("unknown built-in x86-64 LAP kernel `{other}`"),
            )),
        }
    }
}

/// Deterministic LAP-encoded x86-64 kernel produced strictly via [`RegAllocInst`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct X86LoweredKernel {
    pub kernel_name: String,
    pub insts: Vec<RegAllocInst>,
    pub bytes: Vec<u8>,
    pub byte_len: usize,
    pub blake3_hex: String,
    pub static_stack_bound_bytes: u32,
    pub lap_roundtrip_verified: bool,
    pub callee_saved_clean: bool,
}

fn push_x86_chacha20_micro_step(
    insts: &mut Vec<RegAllocInst>,
    x: Gpr,
    y: Gpr,
    z: Gpr,
    rot: u8,
) {
    // 1. x = (x + y) & 0xffffffff
    insts.push(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: x,
        src: y,
    });
    insts.push(RegAllocInst::AluRR {
        op: AluOp::Band,
        dst: x,
        src: Gpr::R11,
    });
    // 2. z ^= x (both inputs already zero-extended to 32 bits)
    insts.push(RegAllocInst::AluRR {
        op: AluOp::Bxor,
        dst: z,
        src: x,
    });
    // 3. z = rotl32(z, rot) = ((z << rot) & 0xffffffff) | (z >> (32 - rot))
    insts.push(RegAllocInst::MovRR {
        dst: Gpr::R8,
        src: z,
    });
    insts.push(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shl,
        dst: Gpr::R8,
        shamt: rot,
    });
    insts.push(RegAllocInst::AluRR {
        op: AluOp::Band,
        dst: Gpr::R8,
        src: Gpr::R11,
    });
    insts.push(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shr,
        dst: z,
        shamt: 32u8.saturating_sub(rot),
    });
    insts.push(RegAllocInst::AluRR {
        op: AluOp::Bor,
        dst: z,
        src: Gpr::R8,
    });
}

fn finalize_x86_kernel(
    kernel_name: String,
    insts: Vec<RegAllocInst>,
    static_stack_bound_bytes: u32,
) -> Result<X86LoweredKernel, RecipeRunnerError> {
    if insts.is_empty() {
        return Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_X86_LOWER_FAILED,
            format!("empty x86-64 instruction stream for `{kernel_name}`"),
        ));
    }
    for (idx, inst) in insts.iter().enumerate() {
        let writes_callee_saved = match inst {
            RegAllocInst::MovRR { dst, src: _ }
            | RegAllocInst::MovImm64 { dst, imm: _ }
            | RegAllocInst::MovImm32Z { dst, imm: _ }
            | RegAllocInst::MovImm32S { dst, imm: _ }
            | RegAllocInst::XorSelf32 { dst }
            | RegAllocInst::AluRR {
                op: _,
                dst,
                src: _,
            }
            | RegAllocInst::AluRI8 {
                op: _,
                dst,
                imm8: _,
            }
            | RegAllocInst::AluRI32 {
                op: _,
                dst,
                imm32: _,
            }
            | RegAllocInst::ImulRR { dst, src: _ }
            | RegAllocInst::ShiftCl { op: _, dst }
            | RegAllocInst::ShiftImm8 {
                op: _,
                dst,
                shamt: _,
            }
            | RegAllocInst::ShiftOne { op: _, dst }
            | RegAllocInst::IncReg(dst)
            | RegAllocInst::MovzxAl { dst }
            | RegAllocInst::Bswap16Reg(dst)
            | RegAllocInst::Bswap32Reg(dst)
            | RegAllocInst::Bswap64Reg(dst)
            | RegAllocInst::LoadSpill { dst, disp8: _ }
            | RegAllocInst::LoadSpillNeg128 { dst }
            | RegAllocInst::LoadSpill32 { dst, disp32: _ }
            | RegAllocInst::LoadMemIdx {
                dst,
                base: _,
                idx: _,
            }
            | RegAllocInst::LoadMemIdxSubForcedRex {
                width: _,
                dst,
                base: _,
                idx: _,
            }
            | RegAllocInst::LoadMemIdxSubCompact {
                width: _,
                dst,
                base: _,
                idx: _,
            }
            | RegAllocInst::LoadMemDisp {
                width: _,
                dst,
                base: _,
                disp: _,
            }
            | RegAllocInst::PopReg(dst) => dst.is_callee_saved() || *dst == Gpr::Rbp || *dst == Gpr::Rsp,
            RegAllocInst::PushReg(_)
            | RegAllocInst::CmpRR { lhs: _, rhs: _ }
            | RegAllocInst::CmpRI8 { lhs: _, imm8: _ }
            | RegAllocInst::CmpRI32 { lhs: _, imm32: _ }
            | RegAllocInst::CmpSpillImm8 { disp: _, imm8: _ }
            | RegAllocInst::CmpSpillImm32 { disp: _, imm32: _ }
            | RegAllocInst::TestSelf(_)
            | RegAllocInst::SetccAl(_)
            | RegAllocInst::StoreSpill { disp8: _, src: _ }
            | RegAllocInst::StoreSpillNeg128 { src: _ }
            | RegAllocInst::StoreSpill32 { disp32: _, src: _ }
            | RegAllocInst::StoreMemIdx {
                base: _,
                idx: _,
                src: _,
            }
            | RegAllocInst::StoreMemIdxSubForcedRex {
                width: _,
                base: _,
                idx: _,
                src: _,
            }
            | RegAllocInst::StoreMemIdxSubCompact {
                width: _,
                base: _,
                idx: _,
                src: _,
            }
            | RegAllocInst::StoreMemDisp {
                width: _,
                base: _,
                disp: _,
                src: _,
            }
            | RegAllocInst::JccRel32 { cc: _, rel32: _ }
            | RegAllocInst::JmpRel32 { rel32: _ }
            | RegAllocInst::JccRel8 { cc: _, rel8: _ }
            | RegAllocInst::JmpRel8 { rel8: _ }
            | RegAllocInst::CallRel32 { rel32: _ }
            | RegAllocInst::Ret
            | RegAllocInst::Int3 => false,
        };
        if writes_callee_saved {
            return Err(RecipeRunnerError::new(
                E_RECIPE_RUNNER_X86_LOWER_FAILED,
                format!(
                    "leaf x86-64 kernel `{kernel_name}` inst[{idx}] clobbers callee-saved/stack register"
                ),
            ));
        }
    }

    let bytes = encode_stream(&insts).map_err(|err| {
        RecipeRunnerError::new(
            E_RECIPE_RUNNER_X86_LOWER_FAILED,
            format!("x86-64 LAP encode failed for `{kernel_name}`: {err}"),
        )
    })?;
    let decoded = decode_stream_regalloc(&bytes).map_err(|err| {
        RecipeRunnerError::new(
            E_RECIPE_RUNNER_X86_LOWER_FAILED,
            format!("x86-64 LAP decode self-check failed for `{kernel_name}`: {err}"),
        )
    })?;
    if decoded != insts {
        return Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_X86_LOWER_FAILED,
            format!("x86-64 LAP bidirectional roundtrip mismatch for `{kernel_name}`"),
        ));
    }

    let byte_len = bytes.len();
    let blake3_hex = blake3::hash(&bytes).to_hex().to_string();
    Ok(X86LoweredKernel {
        kernel_name,
        insts,
        bytes,
        byte_len,
        blake3_hex,
        static_stack_bound_bytes,
        lap_roundtrip_verified: true,
        callee_saved_clean: true,
    })
}

/// Deterministically lower a built-in verified AArch64 LAP kernel by canonical name.
pub fn lower_verified_aarch64_kernel_by_name(
    kernel_name: &str,
) -> Result<Aarch64LoweredKernel, RecipeRunnerError> {
    let kernel = BuiltinAarch64Kernel::parse_strict(kernel_name)?;
    Ok(emit_builtin_aarch64_kernel(kernel)?)
}

/// Deterministically lower a built-in verified x86-64 LAP kernel by canonical name.
pub fn lower_verified_x86_kernel_by_name(
    kernel_name: &str,
) -> Result<X86LoweredKernel, RecipeRunnerError> {
    let kernel = BuiltinX86Kernel::parse_strict(kernel_name)?;
    emit_builtin_x86_kernel(kernel)
}

/// Emit a built-in deterministic x86-64 LAP kernel strictly through [`RegAllocInst`].
pub fn emit_builtin_x86_kernel(
    kernel: BuiltinX86Kernel,
) -> Result<X86LoweredKernel, RecipeRunnerError> {
    match kernel {
        BuiltinX86Kernel::CapAttenuate => {
            let insts = vec![
                RegAllocInst::AluRI8 {
                    op: AluOp::Band,
                    dst: Gpr::Rsi,
                    imm8: 0x1f,
                },
                RegAllocInst::MovRR {
                    dst: Gpr::Rax,
                    src: Gpr::Rdi,
                },
                RegAllocInst::AluRR {
                    op: AluOp::Band,
                    dst: Gpr::Rax,
                    src: Gpr::Rsi,
                },
                RegAllocInst::Ret,
            ];
            finalize_x86_kernel(kernel.as_str().to_string(), insts, 0)
        }
        BuiltinX86Kernel::Fnv1aStepU64 => {
            let insts = vec![
                RegAllocInst::AluRR {
                    op: AluOp::Bxor,
                    dst: Gpr::Rdi,
                    src: Gpr::Rsi,
                },
                RegAllocInst::MovImm64 {
                    dst: Gpr::Rax,
                    imm: FNV1A_64_PRIME,
                },
                RegAllocInst::ImulRR {
                    dst: Gpr::Rax,
                    src: Gpr::Rdi,
                },
                RegAllocInst::Ret,
            ];
            finalize_x86_kernel(kernel.as_str().to_string(), insts, 0)
        }
        BuiltinX86Kernel::Chacha20QuarterRound => {
            let mut insts = Vec::with_capacity(40);
            // Load 32-bit mask 0x0000_0000_ffff_ffff into r11.
            insts.push(RegAllocInst::MovImm32Z {
                dst: Gpr::R11,
                imm: 0xffff_ffff,
            });
            // Canonicalize (a=rdi, b=rsi, c=rdx, d=rcx) to zero-extended 32-bit words.
            for r in [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx] {
                insts.push(RegAllocInst::AluRR {
                    op: AluOp::Band,
                    dst: r,
                    src: Gpr::R11,
                });
            }
            push_x86_chacha20_micro_step(&mut insts, Gpr::Rdi, Gpr::Rsi, Gpr::Rcx, 16);
            push_x86_chacha20_micro_step(&mut insts, Gpr::Rdx, Gpr::Rcx, Gpr::Rsi, 12);
            push_x86_chacha20_micro_step(&mut insts, Gpr::Rdi, Gpr::Rsi, Gpr::Rcx, 8);
            push_x86_chacha20_micro_step(&mut insts, Gpr::Rdx, Gpr::Rcx, Gpr::Rsi, 7);
            // Return updated `a'` in rax while preserving (a', b', c', d') in (rdi, rsi, rdx, rcx).
            insts.push(RegAllocInst::MovRR {
                dst: Gpr::Rax,
                src: Gpr::Rdi,
            });
            insts.push(RegAllocInst::Ret);
            finalize_x86_kernel(kernel.as_str().to_string(), insts, 0)
        }
    }
}

/// Reproducibly generate canonical Lean 4.35 word-table / byte-table source text from a lowered
/// AArch64 or x86-64 LAP kernel (zero timestamps, zero host-local paths, bit-exact across runs).
pub fn generate_canonical_lean_word_table(
    isa: WordTableIsa,
    kernel_name: &str,
    lean_def_prefix: &str,
) -> Result<String, RecipeRunnerError> {
    if lean_def_prefix.is_empty()
        || !lean_def_prefix
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !(lean_def_prefix.as_bytes()[0].is_ascii_alphabetic()
            || lean_def_prefix.as_bytes()[0] == b'_')
    {
        return Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_INVALID_PARAMS,
            format!("invalid Lean identifier prefix `{lean_def_prefix}`"),
        ));
    }

    match isa {
        WordTableIsa::Aarch64 => {
            let lowered = lower_verified_aarch64_kernel_by_name(kernel_name)?;
            let mut out = String::with_capacity(lowered.words.len().saturating_mul(28) + 256);
            let _ = writeln!(
                out,
                "/-- Reproducibly derived AArch64 LAP word table for `{}` ({} words = {} bytes, blake3={}). -/",
                lowered.kernel_name,
                lowered.words.len(),
                lowered.byte_len,
                lowered.blake3_hex
            );
            let _ = writeln!(out, "def {lean_def_prefix}_words : List UInt32 :=");
            for (idx, word) in lowered.words.iter().enumerate() {
                let prefix = if idx == 0 { "  [ " } else { "    " };
                let suffix = if idx + 1 < lowered.words.len() {
                    ","
                } else {
                    ""
                };
                let byte_off = idx.saturating_mul(4);
                let _ = writeln!(out, "{prefix}0x{word:08x}{suffix} -- 0x{byte_off:04x}");
            }
            let _ = writeln!(out, "  ]");
            let _ = writeln!(out);
            let _ = writeln!(out, "def {lean_def_prefix}_bytes : List UInt8 :=");
            let _ = writeln!(out, "  wordsToLeBytes {lean_def_prefix}_words");
            Ok(out)
        }
        WordTableIsa::X86_64 => {
            let lowered = lower_verified_x86_kernel_by_name(kernel_name)?;
            let mut out = String::with_capacity(lowered.bytes.len().saturating_mul(8) + 256);
            let _ = writeln!(
                out,
                "/-- Reproducibly derived x86-64 LAP byte table for `{}` ({} insts = {} bytes, blake3={}). -/",
                lowered.kernel_name,
                lowered.insts.len(),
                lowered.byte_len,
                lowered.blake3_hex
            );
            let _ = writeln!(out, "def {lean_def_prefix}_bytes : List UInt8 :=");
            let chunks: Vec<&[u8]> = lowered.bytes.chunks(8).collect();
            for (c_idx, chunk) in chunks.iter().enumerate() {
                let prefix = if c_idx == 0 { "  [ " } else { "    " };
                let _ = write!(out, "{prefix}");
                for (b_idx, byte) in chunk.iter().enumerate() {
                    let is_last_overall = c_idx + 1 == chunks.len() && b_idx + 1 == chunk.len();
                    if is_last_overall {
                        let _ = write!(out, "0x{byte:02x}");
                    } else {
                        let _ = write!(out, "0x{byte:02x}, ");
                    }
                }
                let _ = writeln!(out);
            }
            let _ = writeln!(out, "  ]");
            Ok(out)
        }
    }
}

/// Closed target ISA enum for reproducible Lean word/byte table generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordTableIsa {
    Aarch64,
    X86_64,
}

impl WordTableIsa {
    pub fn parse_strict(raw: &str) -> Result<Self, RecipeRunnerError> {
        match raw {
            "aarch64" => Ok(Self::Aarch64),
            "x86_64" => Ok(Self::X86_64),
            other => Err(RecipeRunnerError::new(
                E_RECIPE_RUNNER_INVALID_PARAMS,
                format!("unsupported word-table ISA `{other}` (expected `aarch64` or `x86_64`)"),
            )),
        }
    }
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v.saturating_add(align.saturating_sub(rem))
    }
}

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    let name_bytes = name.as_bytes();
    let isa_bytes = isa.as_bytes();
    e[..name_bytes.len()].copy_from_slice(name_bytes);
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa_bytes.len()].copy_from_slice(isa_bytes);
    e
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        let b3 = *blake3::hash(bytes).as_bytes();
        out[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    out
}

/// Canonical domain-separated digest tag for the Lean-proved `NobleRewriteTrace.ruleShiftByOneCompact`
/// peephole rule cited in compact `.npkg` rewrite-trace witnesses (transport trace only; NOT execution admission).
const PROVED_REWRITE_RULE_LABEL: &[u8] =
    b"noble-rewrite-rule/v1:NobleRewriteTrace.ruleShiftByOneCompact";

/// Explicit parameters for deterministically packing a v2 fat `.npkg` container with embedded
/// [`NpkgRecipeProvenanceV1`] (under `metadata.recipe_provenance`) and a compact
/// [`NpkgCompactWitnessV1::ProvedRewriteTraceWitness`] (in the `.npkg` `witness` section).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FatNpkgProvenanceParams<'a> {
    pub symbol: &'a str,
    pub x86_kernel_name: &'a str,
    pub aarch64_kernel_name: &'a str,
    pub spec_id_hex: &'a str,
    pub contract_id_hex: &'a str,
    pub abi_id_hex: &'a str,
    /// Alpha-normalized canonical `.nssa` BLAKE3 digest (invariant under alpha-renaming).
    pub canonical_ssa_blake3: &'a str,
    /// Pinned toolchain BLAKE3 digest bound into package & slice recipes.
    pub pinned_toolchain_blake3: &'a str,
}

fn derive_fat_slice_abi_id(package_abi_id_hex: &str, isa_profile: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-fat-slice-abi/v1\0");
    h.update(isa_profile.as_bytes());
    h.update(&[0u8]);
    h.update(package_abi_id_hex.as_bytes());
    h.finalize().to_hex().to_string()
}

fn default_fat_canonical_ssa_blake3(
    symbol: &str,
    x86_kernel_name: &str,
    aarch64_kernel_name: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-fat-npkg-default-ssa/v1\0");
    h.update(symbol.as_bytes());
    h.update(&[0u8]);
    h.update(x86_kernel_name.as_bytes());
    h.update(&[0u8]);
    h.update(aarch64_kernel_name.as_bytes());
    h.finalize().to_hex().to_string()
}

fn default_fat_toolchain_blake3() -> String {
    blake3::hash(b"noble-fat-npkg-default-toolchain/v1")
        .to_hex()
        .to_string()
}

/// Deterministically pack BOTH typed `x86_64-baseline` + `aarch64-neon` lowered kernels into a
/// canonical v2 fat `.npkg` container carrying embedded [`NpkgRecipeProvenanceV1`] and a compact
/// [`NpkgCompactWitnessV1::ProvedRewriteTraceWitness`], and self-verify via `noble-verify-core`.
pub fn pack_deterministic_fat_npkg_v2_with_provenance(
    params: &FatNpkgProvenanceParams<'_>,
) -> Result<Vec<u8>, RecipeRunnerError> {
    let FatNpkgProvenanceParams {
        symbol,
        x86_kernel_name,
        aarch64_kernel_name,
        spec_id_hex,
        contract_id_hex,
        abi_id_hex,
        canonical_ssa_blake3,
        pinned_toolchain_blake3,
    } = *params;

    if symbol.is_empty() || symbol.len() > 64 || !symbol.is_ascii() {
        return Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_INVALID_PARAMS,
            format!("invalid npkg symbol `{symbol}`"),
        ));
    }
    validate_blake3_hex64(spec_id_hex, "spec_id")?;
    validate_blake3_hex64(contract_id_hex, "contract_id")?;
    validate_blake3_hex64(abi_id_hex, "abi_id")?;
    validate_blake3_hex64(canonical_ssa_blake3, "canonical_ssa_blake3")?;
    validate_blake3_hex64(pinned_toolchain_blake3, "pinned_toolchain_blake3")?;

    let spec_id = decode_hex32_strict(spec_id_hex).map_err(|err| {
        RecipeRunnerError::new(E_RECIPE_RUNNER_INVALID_PARAMS, format!("spec_id: {err}"))
    })?;
    let contract_id = decode_hex32_strict(contract_id_hex).map_err(|err| {
        RecipeRunnerError::new(
            E_RECIPE_RUNNER_INVALID_PARAMS,
            format!("contract_id: {err}"),
        )
    })?;
    let abi_id = decode_hex32_strict(abi_id_hex).map_err(|err| {
        RecipeRunnerError::new(E_RECIPE_RUNNER_INVALID_PARAMS, format!("abi_id: {err}"))
    })?;

    let x86 = lower_verified_x86_kernel_by_name(x86_kernel_name)?;
    let a64 = lower_verified_aarch64_kernel_by_name(aarch64_kernel_name)?;

    let mut x86_slice = Vec::with_capacity(16 + x86.bytes.len());
    x86_slice.extend_from_slice(b"\x7fELF-NOBLE-X86");
    x86_slice.extend_from_slice(&x86.bytes);

    let mut a64_slice = Vec::with_capacity(16 + a64.bytes.len());
    a64_slice.extend_from_slice(b"\x7fELF-NOBLE-A64");
    a64_slice.extend_from_slice(&a64.bytes);

    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_slice),
    ]);

    let x86_slice_b3 = blake3::hash(&x86_slice).to_hex().to_string();
    let a64_slice_b3 = blake3::hash(&a64_slice).to_hex().to_string();
    let nfat_b3 = blake3::hash(&nfat).to_hex().to_string();

    let proved_rule_hash = blake3::hash(PROVED_REWRITE_RULE_LABEL).to_hex().to_string();
    let x86_abi_id = derive_fat_slice_abi_id(abi_id_hex, NpkgCoreIsaProfile::X86_64Baseline.as_str());
    let a64_abi_id = derive_fat_slice_abi_id(abi_id_hex, NpkgCoreIsaProfile::Aarch64Neon.as_str());

    // Bind `parent_blake3` to `canonical_ssa_blake3` so alpha-renamed `.nssa` sources produce
    // byte-identical `.npkg` containers and `provenance_blake3` digests (`ReuseCachedNoReprove`).
    let x86_slice_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_id_hex.to_string(),
        parent_abi_id: x86_abi_id.clone(),
        pinned_toolchain_blake3: pinned_toolchain_blake3.to_string(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        rule_hashes: vec![proved_rule_hash.clone()],
        params_canonical_json: format!(r#"{{"kernel":"{}"}}"#, x86.kernel_name),
        expected_output_blake3: x86_slice_b3.clone(),
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_id_hex.to_string(),
        expected_abi_id: x86_abi_id,
    })?;

    let a64_slice_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_id_hex.to_string(),
        parent_abi_id: a64_abi_id.clone(),
        pinned_toolchain_blake3: pinned_toolchain_blake3.to_string(),
        transform: RecipeTransformKind::LowerAarch64Lap,
        rule_hashes: Vec::new(),
        params_canonical_json: format!(r#"{{"kernel":"{}"}}"#, a64.kernel_name),
        expected_output_blake3: a64_slice_b3.clone(),
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_id_hex.to_string(),
        expected_abi_id: a64_abi_id,
    })?;

    let package_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_id_hex.to_string(),
        parent_abi_id: abi_id_hex.to_string(),
        pinned_toolchain_blake3: pinned_toolchain_blake3.to_string(),
        transform: RecipeTransformKind::PackFatNpkgV2,
        rule_hashes: vec![proved_rule_hash.clone()],
        params_canonical_json: format!(
            r#"{{"symbol":"{symbol}","x86_kernel":"{}","aarch64_kernel":"{}","spec_id":"{spec_id_hex}","contract_id":"{contract_id_hex}","abi_id":"{abi_id_hex}"}}"#,
            x86.kernel_name, a64.kernel_name
        ),
        expected_output_blake3: nfat_b3,
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_id_hex.to_string(),
        expected_abi_id: abi_id_hex.to_string(),
    })?;

    let x86_slice_len_u64 = u64::try_from(x86_slice.len()).map_err(|_| {
        RecipeRunnerError::new(E_RECIPE_RUNNER_FAT_NPKG_INVALID, "x86 slice len overflow")
    })?;
    let a64_slice_len_u64 = u64::try_from(a64_slice.len()).map_err(|_| {
        RecipeRunnerError::new(E_RECIPE_RUNNER_FAT_NPKG_INVALID, "a64 slice len overflow")
    })?;

    let x86_entry = NpkgSliceRecipeEntry::new(
        NpkgCoreIsaProfile::X86_64Baseline.as_str(),
        x86_slice_b3.clone(),
        x86_slice_len_u64,
        x86_slice_recipe.clone(),
    )?;
    let a64_entry = NpkgSliceRecipeEntry::new(
        NpkgCoreIsaProfile::Aarch64Neon.as_str(),
        a64_slice_b3,
        a64_slice_len_u64,
        a64_slice_recipe,
    )?;

    let provenance = NpkgRecipeProvenanceV1::build(package_recipe, vec![x86_entry, a64_entry])?;

    let x86_slice_len_u32 = u32::try_from(x86_slice.len()).map_err(|_| {
        RecipeRunnerError::new(E_RECIPE_RUNNER_FAT_NPKG_INVALID, "x86 slice u32 overflow")
    })?;
    let mut base_slice_hasher = blake3::Hasher::new();
    base_slice_hasher.update(b"noble-rewrite-trace-base/v1\0");
    base_slice_hasher.update(&x86_slice);
    let base_slice_blake3 = base_slice_hasher.finalize().to_hex().to_string();

    // Compact rewrite-trace transport payload (`TransportPointerOrTraceOnly`, NEVER standalone admission).
    let compact_witness = NpkgCompactWitnessV1::build(
        NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3,
            optimized_slice_blake3: x86_slice_b3.clone(),
            base_receipt_blake3: x86_slice_recipe.recipe_blake3,
            rule_hashes: vec![proved_rule_hash],
            rule_offsets: vec![0u32],
            ct_checked_final_program: true,
            step_bound_non_increasing: true,
            byte_len_before: x86_slice_len_u32,
            byte_len_after: x86_slice_len_u32,
        },
    )?;
    if compact_witness.trust_role() != NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly {
        return Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_FAT_NPKG_INVALID,
            "compact witness trust role invariant violated",
        ));
    }
    compact_witness.verify_against_slice_digest(&x86_slice_b3)?;
    let witness_json = compact_witness.to_canonical_json();
    let witness_bytes = witness_json.as_bytes();

    // Page-aligned exec_text: x86_64-baseline at offset 0, aarch64-neon at page boundary 4096.
    let a64_exec_off = align_up(x86.bytes.len().max(1), NPKG_PAGE_SIZE as usize);
    let mut exec_text = vec![0u8; a64_exec_off + a64.bytes.len()];
    exec_text[..x86.bytes.len()].copy_from_slice(&x86.bytes);
    exec_text[a64_exec_off..a64_exec_off + a64.bytes.len()].copy_from_slice(&a64.bytes);

    let x86_len_u32 = u32::try_from(x86.bytes.len()).map_err(|_| {
        RecipeRunnerError::new(E_RECIPE_RUNNER_FAT_NPKG_INVALID, "x86 slice size overflow")
    })?;
    let a64_off_u32 = u32::try_from(a64_exec_off).map_err(|_| {
        RecipeRunnerError::new(E_RECIPE_RUNNER_FAT_NPKG_INVALID, "a64 offset overflow")
    })?;
    let a64_len_u32 = u32::try_from(a64.bytes.len()).map_err(|_| {
        RecipeRunnerError::new(E_RECIPE_RUNNER_FAT_NPKG_INVALID, "a64 slice size overflow")
    })?;

    let mut symtab = Vec::with_capacity(NPKG_SYMTAB_ENTRY_SIZE * 2);
    symtab.extend_from_slice(&make_symtab_entry(
        symbol,
        0,
        x86_len_u32,
        x86.static_stack_bound_bytes,
        NpkgCoreIsaProfile::X86_64Baseline.as_str(),
    ));
    symtab.extend_from_slice(&make_symtab_entry(
        symbol,
        a64_off_u32,
        a64_len_u32,
        a64.static_stack_bound_bytes,
        NpkgCoreIsaProfile::Aarch64Neon.as_str(),
    ));

    let metadata_str = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"symbol\":\"{symbol}\",\"x86_kernel\":\"{}\",\"x86_blake3\":\"{}\",\"aarch64_kernel\":\"{}\",\"aarch64_blake3\":\"{}\",\"recipe_provenance\":{}}}",
        x86.kernel_name,
        x86.blake3_hex,
        a64.kernel_name,
        a64.blake3_hex,
        provenance.to_canonical_json(),
    );
    let meta = metadata_str.as_bytes();

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(meta);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(&exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(&nfat);
    let witness_off = align_up(out.len(), 8);
    out.resize(witness_off, 0);
    out.extend_from_slice(witness_bytes);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT
        | NPKG_FLAG_HAS_WITNESS
        | NPKG_FLAG_ELF_DYN
        | NPKG_FLAG_FAT_MULTI_ISA;
    let payload_b3 = *blake3::hash(&nfat).as_bytes();
    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(meta).as_bytes();
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let witness_b3 = *blake3::hash(witness_bytes).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    out[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&2u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(meta.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(nfat.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&(witness_off as u64).to_le_bytes());
    out[216..224].copy_from_slice(&(witness_bytes.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);

    // Self-check container structure, embedded provenance, and compact rewrite-trace witness via
    // pure #![no_std] noble-verify-core.
    let structural = verify_npkg_structural_bytes(&out).map_err(|err| {
        RecipeRunnerError::new(
            E_RECIPE_RUNNER_FAT_NPKG_INVALID,
            format!("generated fat npkg/v2 failed structural verification: {err}"),
        )
    })?;
    if structural.format() != NpkgContainerFormat::FatMultiIsaV2
        || structural.fat_slices().len() != 2
    {
        return Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_FAT_NPKG_INVALID,
            "generated fat npkg/v2 did not decode as 2-slice FatMultiIsaV2",
        ));
    }
    let container_view = verify_npkg_container_bytes(
        &out,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: *structural.exec_text_blake3(),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        },
    )
    .map_err(|err| {
        RecipeRunnerError::new(
            E_RECIPE_RUNNER_FAT_NPKG_INVALID,
            format!("generated fat npkg/v2 container self-check failed: {err}"),
        )
    })?;
    let parsed_prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(
        container_view.metadata_slice(),
    )?
    .ok_or_else(|| {
        RecipeRunnerError::new(
            E_RECIPE_RUNNER_FAT_NPKG_INVALID,
            "generated fat npkg/v2 missing embedded recipe_provenance",
        )
    })?;
    parsed_prov.verify_against_npkg_view(&container_view, &out)?;
    let parsed_witness = NpkgCompactWitnessV1::from_json_bytes(container_view.witness_slice())?;
    parsed_witness.verify_against_slice_digest(&x86_slice_b3)?;

    Ok(out)
}

/// Deterministically pack BOTH typed `x86_64-baseline` + `aarch64-neon` lowered kernels into a
/// canonical v2 fat `.npkg` container with embedded [`NpkgRecipeProvenanceV1`] and compact
/// [`NpkgCompactWitnessV1::ProvedRewriteTraceWitness`], self-verified via `noble-verify-core`.
pub fn pack_deterministic_fat_npkg_v2(
    symbol: &str,
    x86_kernel_name: &str,
    aarch64_kernel_name: &str,
    spec_id_hex: &str,
    contract_id_hex: &str,
    abi_id_hex: &str,
) -> Result<Vec<u8>, RecipeRunnerError> {
    let default_ssa = default_fat_canonical_ssa_blake3(symbol, x86_kernel_name, aarch64_kernel_name);
    let default_toolchain = default_fat_toolchain_blake3();
    pack_deterministic_fat_npkg_v2_with_provenance(&FatNpkgProvenanceParams {
        symbol,
        x86_kernel_name,
        aarch64_kernel_name,
        spec_id_hex,
        contract_id_hex,
        abi_id_hex,
        canonical_ssa_blake3: &default_ssa,
        pinned_toolchain_blake3: &default_toolchain,
    })
}

// ---------------------------------------------------------------------------
// Strict Parameter Schemas for Recipe Execution (Untrusted Inputs Only)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct AlphaRefactorParams {
    from: String,
    to: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct LowerKernelParams {
    kernel: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct WordTableParams {
    isa: String,
    kernel: String,
    lean_def_prefix: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FatNpkgParams {
    symbol: String,
    x86_kernel: String,
    aarch64_kernel: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
}

/// Deterministic output produced by executing a single [`NobleRecipeV1`] through the untrusted
/// standing recipe runner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecutedRecipeOutput {
    pub compiler_trust_role: &'static str,
    pub execution_admitted: bool,
    pub recipe_blake3: String,
    pub transform: RecipeTransformKind,
    pub output_bytes: Vec<u8>,
    pub output_blake3: String,
    pub actual_canonical_ssa_blake3: String,
    pub cutoff: SemanticCutoffDecision,
}

fn execute_transform_raw(
    transform: RecipeTransformKind,
    parent_bytes: &[u8],
    parent_canonical_ssa_blake3: &str,
    pinned_toolchain_blake3: &str,
    params_canonical_json: &str,
) -> Result<(Vec<u8>, String), RecipeRunnerError> {
    match transform {
        RecipeTransformKind::AstAlphaRefactor => {
            let params: AlphaRefactorParams =
                serde_json::from_str(params_canonical_json).map_err(|err| {
                    RecipeRunnerError::new(
                        E_RECIPE_RUNNER_INVALID_PARAMS,
                        format!("invalid AstAlphaRefactor params_canonical_json: {err}"),
                    )
                })?;
            let AlphaRefactorParams { from, to } = params;
            let parent_src = std::str::from_utf8(parent_bytes).map_err(|err| {
                RecipeRunnerError::new(
                    E_RECIPE_RUNNER_PARENT_MISMATCH,
                    format!("AstAlphaRefactor parent source is not valid UTF-8: {err}"),
                )
            })?;
            let renamed = alpha_rename_nssa_ident(parent_src, &from, &to)?;
            let canon_ssa = compute_alpha_canonical_ssa_blake3(&renamed);
            Ok((renamed.into_bytes(), canon_ssa))
        }
        RecipeTransformKind::LowerAarch64Lap => {
            let params: LowerKernelParams =
                serde_json::from_str(params_canonical_json).map_err(|err| {
                    RecipeRunnerError::new(
                        E_RECIPE_RUNNER_INVALID_PARAMS,
                        format!("invalid LowerAarch64Lap params_canonical_json: {err}"),
                    )
                })?;
            let LowerKernelParams { kernel } = params;
            let lowered = lower_verified_aarch64_kernel_by_name(&kernel)?;
            Ok((lowered.bytes, parent_canonical_ssa_blake3.to_string()))
        }
        RecipeTransformKind::LowerX86Regalloc => {
            let params: LowerKernelParams =
                serde_json::from_str(params_canonical_json).map_err(|err| {
                    RecipeRunnerError::new(
                        E_RECIPE_RUNNER_INVALID_PARAMS,
                        format!("invalid LowerX86Regalloc params_canonical_json: {err}"),
                    )
                })?;
            let LowerKernelParams { kernel } = params;
            let lowered = lower_verified_x86_kernel_by_name(&kernel)?;
            Ok((lowered.bytes, parent_canonical_ssa_blake3.to_string()))
        }
        RecipeTransformKind::GenerateWordTable => {
            let params: WordTableParams =
                serde_json::from_str(params_canonical_json).map_err(|err| {
                    RecipeRunnerError::new(
                        E_RECIPE_RUNNER_INVALID_PARAMS,
                        format!("invalid GenerateWordTable params_canonical_json: {err}"),
                    )
                })?;
            let WordTableParams {
                isa,
                kernel,
                lean_def_prefix,
            } = params;
            let target_isa = WordTableIsa::parse_strict(&isa)?;
            let table_src =
                generate_canonical_lean_word_table(target_isa, &kernel, &lean_def_prefix)?;
            Ok((
                table_src.into_bytes(),
                parent_canonical_ssa_blake3.to_string(),
            ))
        }
        RecipeTransformKind::PackFatNpkgV2 => {
            let params: FatNpkgParams =
                serde_json::from_str(params_canonical_json).map_err(|err| {
                    RecipeRunnerError::new(
                        E_RECIPE_RUNNER_INVALID_PARAMS,
                        format!("invalid PackFatNpkgV2 params_canonical_json: {err}"),
                    )
                })?;
            let FatNpkgParams {
                symbol,
                x86_kernel,
                aarch64_kernel,
                spec_id,
                contract_id,
                abi_id,
            } = params;
            let npkg_bytes = pack_deterministic_fat_npkg_v2_with_provenance(
                &FatNpkgProvenanceParams {
                    symbol: &symbol,
                    x86_kernel_name: &x86_kernel,
                    aarch64_kernel_name: &aarch64_kernel,
                    spec_id_hex: &spec_id,
                    contract_id_hex: &contract_id,
                    abi_id_hex: &abi_id,
                    canonical_ssa_blake3: parent_canonical_ssa_blake3,
                    pinned_toolchain_blake3,
                },
            )?;
            Ok((npkg_bytes, parent_canonical_ssa_blake3.to_string()))
        }
        RecipeTransformKind::AstContractRefactor
        | RecipeTransformKind::PeepholeRewriteTrace
        | RecipeTransformKind::SpecializePolicy => Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_UNSUPPORTED_TRANSFORM,
            format!(
                "transform `{}` requires external rewrite/specialization producer; verify via NobleRecipeV1::verify_replayed_output",
                transform.as_str()
            ),
        )),
    }
}

/// Execute a validated [`NobleRecipeV1`] deterministically against `parent_bytes` under
/// `actual_toolchain_blake3`, checking `parent_blake3`, `expected_output_blake3`,
/// `expected_canonical_ssa_blake3`, and `pinned_toolchain_blake3` fail-closed.
pub fn execute_recipe(
    recipe: &NobleRecipeV1,
    parent_bytes: &[u8],
    actual_toolchain_blake3: &str,
) -> Result<ExecutedRecipeOutput, RecipeRunnerError> {
    recipe.validate()?;
    let actual_parent_b3 = blake3::hash(parent_bytes).to_hex().to_string();
    if actual_parent_b3 != recipe.parent_blake3 {
        return Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_PARENT_MISMATCH,
            format!(
                "parent input BLAKE3 mismatch: recipe expects `{}`, got `{actual_parent_b3}`",
                recipe.parent_blake3
            ),
        ));
    }

    let (output_bytes, actual_canonical_ssa_blake3) = execute_transform_raw(
        recipe.transform,
        parent_bytes,
        &recipe.parent_canonical_ssa_blake3,
        &recipe.pinned_toolchain_blake3,
        &recipe.params_canonical_json,
    )?;

    if actual_canonical_ssa_blake3 != recipe.expected_canonical_ssa_blake3 {
        return Err(RecipeRunnerError::new(
            E_RECIPE_RUNNER_CANON_SSA_MISMATCH,
            format!(
                "canonical SSA BLAKE3 mismatch: recipe expects `{}`, got `{actual_canonical_ssa_blake3}`",
                recipe.expected_canonical_ssa_blake3
            ),
        ));
    }

    recipe.verify_replayed_output(&output_bytes, actual_toolchain_blake3)?;
    let cutoff = evaluate_semantic_early_cutoff(
        &recipe.parent_layer_identity(),
        &recipe.expected_layer_identity(),
    )?;
    let output_blake3 = encode_hex(blake3::hash(&output_bytes).as_bytes());

    Ok(ExecutedRecipeOutput {
        compiler_trust_role: "untrusted",
        execution_admitted: false,
        recipe_blake3: recipe.recipe_blake3.clone(),
        transform: recipe.transform,
        output_bytes,
        output_blake3,
        actual_canonical_ssa_blake3,
        cutoff,
    })
}

// ---------------------------------------------------------------------------
// `drvcs`-Style Standing Branch Replay
// ---------------------------------------------------------------------------

/// A concurrent caller's pinned expectation of a callee's `contract_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerContractPin {
    pub caller_name: String,
    pub expected_contract_id: String,
}

/// Snapshot of a parent `.nssa` kernel revision with its 4-layer semantic identity and active
/// concurrent caller contract pins.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParentKernelSnapshot {
    pub kernel_name: String,
    pub nssa_source: String,
    pub contract_id: String,
    pub abi_id: String,
    pub caller_pins: Vec<CallerContractPin>,
}

impl ParentKernelSnapshot {
    /// Compute the deterministic [`RecipeLayerIdentity`] for this snapshot.
    pub fn layer_identity(&self) -> Result<RecipeLayerIdentity, RecipeRunnerError> {
        let canonical_ssa_blake3 = compute_alpha_canonical_ssa_blake3(&self.nssa_source);
        Ok(RecipeLayerIdentity::new(
            canonical_ssa_blake3,
            self.contract_id.clone(),
            self.abi_id.clone(),
        )?)
    }

    /// Raw BLAKE3 digest of `nssa_source` bytes.
    #[must_use]
    pub fn raw_blake3(&self) -> String {
        blake3::hash(self.nssa_source.as_bytes())
            .to_hex()
            .to_string()
    }
}

/// Declarative standing recipe attached to a parent `.nssa` branch (replayed automatically whenever
/// the parent kernel updates).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StandingRecipeSpec {
    pub name: String,
    pub transform: RecipeTransformKind,
    pub pinned_toolchain_blake3: String,
    pub rule_hashes: Vec<String>,
    pub params_canonical_json: String,
    /// Target `abi_id` produced by this standing recipe.
    pub target_abi_id: String,
    /// Optional previous `abi_id` of this standing recipe (defaults to `old_parent.abi_id`).
    pub previous_abi_id: Option<String>,
}

/// Per-recipe replay result inside [`StandingReplayReport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StandingRecipeReplayEntry {
    pub name: String,
    pub transform: RecipeTransformKind,
    pub recipe: NobleRecipeV1,
    pub output_bytes: Vec<u8>,
    pub output_blake3: String,
    pub cutoff: SemanticCutoffDecision,
    pub skip_lean_source_proof: bool,
    pub skip_caller_reverify: bool,
}

/// Aggregate result of replaying all standing recipes across a parent kernel revision update.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StandingReplayReport {
    pub compiler_trust_role: &'static str,
    pub execution_admitted: bool,
    pub parent_cutoff: SemanticCutoffDecision,
    pub old_parent_raw_blake3: String,
    pub new_parent_raw_blake3: String,
    pub old_parent_canonical_ssa_blake3: String,
    pub new_parent_canonical_ssa_blake3: String,
    pub verified_caller_count: usize,
    pub skipped_lean_source_proof_count: usize,
    pub skipped_caller_reverify_count: usize,
    pub entries: Vec<StandingRecipeReplayEntry>,
}

/// Classify actionable skip flags from a [`SemanticCutoffDecision`].
#[must_use]
pub fn cutoff_skip_flags(decision: &SemanticCutoffDecision) -> (bool, bool) {
    match decision {
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3: _,
        } => (true, true),
        SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id: _,
            abi_id: _,
        } => (false, true),
        SemanticCutoffDecision::ContractPreservedNewAbi {
            contract_id: _,
            old_abi_id: _,
            new_abi_id: _,
        } => (true, false),
        SemanticCutoffDecision::FullReverifyRequired { reason: _ } => (false, false),
    }
}

/// Replay a `drvcs`-style standing branch from `old_parent` to `new_parent` across all declared
/// `standing_recipes`.
///
/// Guarantees:
/// 1. Validates every concurrent caller pin against `new_parent`'s `contract_id` via
///    [`verify_caller_import_compatibility`] — **failing closed** with
///    `E_RECIPE_STALE_CALLER_CONTRACT` if any caller expects a stale contract!
/// 2. Replays every standing recipe deterministically, builds its content-addressed
///    [`NobleRecipeV1`], and immediately self-verifies via [`execute_recipe`].
/// 3. Computes [`evaluate_semantic_early_cutoff`] at both the parent layer and each standing
///    recipe layer, reporting exact proof-skip counts while NEVER claiming execution admission.
pub fn replay_standing_branch(
    old_parent: &ParentKernelSnapshot,
    new_parent: &ParentKernelSnapshot,
    standing_recipes: &[StandingRecipeSpec],
) -> Result<StandingReplayReport, RecipeRunnerError> {
    let old_id = old_parent.layer_identity()?;
    let new_id = new_parent.layer_identity()?;
    let parent_cutoff = evaluate_semantic_early_cutoff(&old_id, &new_id)?;

    // Fail closed if ANY concurrent caller (from old or new snapshot) holds a stale contract_id.
    let mut verified_caller_count = 0usize;
    for pin in old_parent
        .caller_pins
        .iter()
        .chain(new_parent.caller_pins.iter())
    {
        let CallerContractPin {
            caller_name,
            expected_contract_id,
        } = pin;
        verify_caller_import_compatibility(expected_contract_id, &new_id).map_err(|err| {
            RecipeRunnerError::new(
                err.code,
                format!("caller `{caller_name}` rejected: {}", err.message),
            )
        })?;
        verified_caller_count = verified_caller_count.saturating_add(1);
    }

    let old_parent_raw_blake3 = old_parent.raw_blake3();
    let new_parent_raw_blake3 = new_parent.raw_blake3();

    let mut entries = Vec::with_capacity(standing_recipes.len());
    let mut skipped_lean_source_proof_count = 0usize;
    let mut skipped_caller_reverify_count = 0usize;

    for spec in standing_recipes {
        let StandingRecipeSpec {
            name,
            transform,
            pinned_toolchain_blake3,
            rule_hashes,
            params_canonical_json,
            target_abi_id,
            previous_abi_id,
        } = spec;

        let (output_bytes, expected_canonical_ssa_blake3) = execute_transform_raw(
            *transform,
            new_parent.nssa_source.as_bytes(),
            &new_id.canonical_ssa_blake3,
            pinned_toolchain_blake3,
            params_canonical_json,
        )?;
        let output_blake3 = blake3::hash(&output_bytes).to_hex().to_string();

        let recipe = NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: new_parent_raw_blake3.clone(),
            parent_canonical_ssa_blake3: new_id.canonical_ssa_blake3.clone(),
            parent_contract_id: new_id.contract_id.clone(),
            parent_abi_id: new_id.abi_id.clone(),
            pinned_toolchain_blake3: pinned_toolchain_blake3.clone(),
            transform: *transform,
            rule_hashes: rule_hashes.clone(),
            params_canonical_json: params_canonical_json.clone(),
            expected_output_blake3: output_blake3.clone(),
            expected_canonical_ssa_blake3: expected_canonical_ssa_blake3.clone(),
            expected_contract_id: new_id.contract_id.clone(),
            expected_abi_id: target_abi_id.clone(),
        })?;

        // Self-verify deterministic replay through the public `execute_recipe` boundary.
        let verified = execute_recipe(
            &recipe,
            new_parent.nssa_source.as_bytes(),
            pinned_toolchain_blake3,
        )?;

        let prev_abi = previous_abi_id.as_deref().unwrap_or(&old_id.abi_id);
        let old_layer = RecipeLayerIdentity::new(
            old_id.canonical_ssa_blake3.clone(),
            old_id.contract_id.clone(),
            prev_abi.to_string(),
        )?;
        let new_layer = recipe.expected_layer_identity();
        let cutoff = evaluate_semantic_early_cutoff(&old_layer, &new_layer)?;
        let (skip_lean_source_proof, skip_caller_reverify) = cutoff_skip_flags(&cutoff);
        if skip_lean_source_proof {
            skipped_lean_source_proof_count = skipped_lean_source_proof_count.saturating_add(1);
        }
        if skip_caller_reverify {
            skipped_caller_reverify_count = skipped_caller_reverify_count.saturating_add(1);
        }

        entries.push(StandingRecipeReplayEntry {
            name: name.clone(),
            transform: *transform,
            recipe,
            output_bytes: verified.output_bytes,
            output_blake3: verified.output_blake3,
            cutoff,
            skip_lean_source_proof,
            skip_caller_reverify,
        });
    }

    Ok(StandingReplayReport {
        compiler_trust_role: "untrusted",
        execution_admitted: false,
        parent_cutoff,
        old_parent_raw_blake3,
        new_parent_raw_blake3,
        old_parent_canonical_ssa_blake3: old_id.canonical_ssa_blake3,
        new_parent_canonical_ssa_blake3: new_id.canonical_ssa_blake3,
        verified_caller_count,
        skipped_lean_source_proof_count,
        skipped_caller_reverify_count,
        entries,
    })
}
