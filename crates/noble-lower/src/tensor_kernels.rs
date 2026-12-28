//! Noble v3.0 Track 6 (Pillar #5): Verified Quantized AI Inference & Tensor Kernel Lowering
//! (`crates/noble-lower/src/tensor_kernels.rs`).
//!
//! Strictly untrusted (`#![forbid(unsafe_code)]`, ZERO safety lint suppressions, ZERO
//! witness deserialization, ZERO opaque raw-byte escape hatches, ZERO hardcoded nix-store paths,
//! `execution_admitted: false`, ZERO Lean source emission).
//!
//! Provides:
//! 1. **Exact reference evaluators** for `gemv_int8_q4_dot.nssa`, `rwkv_wkv_q8_step.nssa`, and
//!    `int8 x int8 -> i64` dot products matching `verification/gpu-lower/proofs/NobleTensorErrorBounds.lean`.
//! 2. **x86-64 AVX2 256-bit SIMD quantized `int8` dot-product** (`TensorAvx2Inst` + bidirectional
//!    decoder + `TypedAsmProgram` assembler + `emit_avx2_int8_dot_kernel`) using `vpmovsxbw`,
//!    `vpmaddwd`, `vpaddd`, `vpmovsxdq`, `vpaddq`, `vextracti128`, `vpsrldq`, `vmovq`, `vpxor`,
//!    `vzeroupper`, `movsbq`, plus `vpmaddubsw` and `vpmullw` in the closed instruction enum,
//!    with runtime `count >= (1 << 60)`, null-pointer, non-aliasing, and `count < 16` scalar-tail
//!    guards.
//! 3. **AArch64 NEON DotProd (`sdot v.4s, v.16b, v.16b`)** closed typed encoder + bidirectional
//!    decoder (`TensorA64Inst`, `VReg128`) + complete AAPCS64 dot-product kernel emitter
//!    (`emit_aarch64_neon_sdot_kernel`) with identical runtime guards and chunked `saddlp.2d`
//!    overflow-free widening.
//! 4. **GPU Accelerator IR (`VerificationTier::T3AccelIr`)** with explicit residual-assumption
//!    disclosure (`ResidualAssumption::GpuDriverAndPtxJit` /
//!    `ResidualAssumption::VulkanSpirvDriverCompiler`, NEVER `T1NativeBytes`):
//!    - Deterministic **PTX 8.0 (`dp4a.s32.s32` warp dot-product)** emitter & structural validator
//!    - Deterministic **binary SPIR-V 1.5 (`0x07230203`)** closed-enum module emitter & full
//!      word-level structural decoder/validator.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use noble_isa_lap::aarch64_typed::{
    decode_word as decode_a64_word, encode_word as encode_a64_word, A64Cond, A64Inst, A64Reg,
};
use noble_isa_lap::x86_typed::{
    decode_one_avx2, AluOp, Avx2TypedInst, BranchRelaxPolicy, CondCode, DispKind, Gpr, MemWidth,
    RegAllocInst, ShiftOp, SuperoptTypedInst, TypedAsmProgram, TypedX86Inst, X86EncodeError,
    X86ExtEncodeError, Xmm, Ymm,
};
use noble_ssa::identity::VerificationTier;
use serde::Serialize;

// ============================================================================
// Public Constants & Honest Trust / Residual-Assumption Types
// ============================================================================

/// Maximum packed `int4` byte pairs accepted by `gemv_int8_q4_dot.nssa` (`2048` activations).
pub const GEMV_Q4_MAX_PAIRS: u64 = 1024;

/// Maximum absolute Q16.16 scale accepted by `gemv_int8_q4_dot.nssa` (`[-16.0, +16.0]`).
pub const GEMV_Q4_MAX_SCALE: i64 = 1_048_576;

/// Fail-closed out-of-bounds return sentinel for `gemv_int8_q4_dot.nssa` (`i64::MIN`).
pub const GEMV_Q4_ERR_SENTINEL: i64 = i64::MIN;

/// Maximum channels accepted by `rwkv_wkv_q8_step.nssa`.
pub const RWKV_Q16_MAX_CHANNELS: u64 = 128;

/// Maximum Q16.16 decay (`1.0 = 65536`) accepted by `rwkv_wkv_q8_step.nssa`.
pub const RWKV_Q16_MAX_DECAY: i64 = 65_536;

/// Symmetric clamp magnitude (`2^30 = 16384.0` in Q16.16) guaranteeing zero `i64` mul overflow.
pub const RWKV_Q16_CLAMP: i64 = 1_073_741_824;

/// Exclusive upper bound on element count for AVX2/NEON/GPU `int8` dot kernels (`1 << 60`).
pub const TENSOR_DOT_MAX_COUNT_EXCLUSIVE: u64 = 1u64 << 60;

/// Inner chunk limit for 32-bit SIMD accumulators (`32768 * 32768 = 2^30 < 2^31 - 1`, zero i32 overflow).
pub const TENSOR_SIMD_CHUNK_VECS: u64 = 32_768;

/// Return code on `count >= (1 << 60)` guard failure.
pub const TENSOR_DOT_ERR_COUNT_TOO_LARGE: i64 = -1;

/// Return code on null input/output pointer guard failure.
pub const TENSOR_DOT_ERR_NULL_PTR: i64 = -2;

/// Return code on output/input memory aliasing guard failure.
pub const TENSOR_DOT_ERR_ALIASING: i64 = -3;

/// Standard SPIR-V binary magic number (`0x07230203`).
pub const SPIRV_MAGIC_NUMBER: u32 = 0x0723_0203;

/// SPIR-V 1.5 version word (`(1 << 16) | (5 << 8)`).
pub const SPIRV_VERSION_1_5: u32 = 0x0001_0500;

/// Explicit residual TCB assumptions disclosed on emitted tensor artifacts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ResidualAssumption {
    /// Native CPU bytes rely on OoO CPU microarchitecture step-bound assumptions (not cycle WCET).
    OooCpuMicroarchitecture,
    /// PTX 8.0 accelerator IR relies on the NVIDIA GPU driver and PTX->SASS JIT outside the Lean TCB.
    GpuDriverAndPtxJit,
    /// SPIR-V 1.5 accelerator IR relies on the Vulkan/GPU driver shader compiler outside the Lean TCB.
    VulkanSpirvDriverCompiler,
}

impl ResidualAssumption {
    pub const fn tag(self) -> &'static str {
        match self {
            Self::OooCpuMicroarchitecture => "ooo_cpu_microarchitecture",
            Self::GpuDriverAndPtxJit => "gpu_driver_and_ptx_jit",
            Self::VulkanSpirvDriverCompiler => "vulkan_spirv_driver_compiler",
        }
    }
}

/// Closed fail-closed error type for tensor kernel lowering, decoding, and structural validation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TensorKernelError {
    X86Encode(X86ExtEncodeError),
    X86Decode(String),
    A64Encode(String),
    A64Decode(String),
    PtxValidation(String),
    SpirvValidation(String),
    InvalidOperand(String),
    RoundtripMismatch {
        target: &'static str,
        detail: String,
    },
}

impl fmt::Display for TensorKernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::X86Encode(e) => write!(f, "E_TENSOR_X86_ENCODE: {e:?}"),
            Self::X86Decode(msg) => write!(f, "E_TENSOR_X86_DECODE: {msg}"),
            Self::A64Encode(msg) => write!(f, "E_TENSOR_A64_ENCODE: {msg}"),
            Self::A64Decode(msg) => write!(f, "E_TENSOR_A64_DECODE: {msg}"),
            Self::PtxValidation(msg) => write!(f, "E_TENSOR_PTX_INVALID: {msg}"),
            Self::SpirvValidation(msg) => write!(f, "E_TENSOR_SPIRV_INVALID: {msg}"),
            Self::InvalidOperand(msg) => write!(f, "E_TENSOR_INVALID_OPERAND: {msg}"),
            Self::RoundtripMismatch { target, detail } => {
                write!(f, "E_TENSOR_ROUNDTRIP [{target}]: {detail}")
            }
        }
    }
}

impl std::error::Error for TensorKernelError {}

impl From<X86ExtEncodeError> for TensorKernelError {
    fn from(err: X86ExtEncodeError) -> Self {
        Self::X86Encode(err)
    }
}

// ============================================================================
// Exact Reference Evaluators (Matching `NobleTensorErrorBounds.lean`)
// ============================================================================

/// Exact branchless two's-complement signed `int4` nibble unpack: `((n & 0xF) ^ 8) - 8` in `[-8, 7]`.
pub const fn unpack_int4_nibble(nibble: u8) -> i8 {
    let masked = (nibble & 0x0F) as i8;
    (masked ^ 8) - 8
}

/// Pack two signed `int4` weights (`lo`, `hi` each in `-8..=7`) into a single byte.
pub fn pack_int4_pair(lo: i8, hi: i8) -> Result<u8, TensorKernelError> {
    if !(-8..=7).contains(&lo) {
        return Err(TensorKernelError::InvalidOperand(format!(
            "low int4 weight {lo} outside [-8, 7]"
        )));
    }
    if !(-8..=7).contains(&hi) {
        return Err(TensorKernelError::InvalidOperand(format!(
            "high int4 weight {hi} outside [-8, 7]"
        )));
    }
    let lo_nib = (lo as u8) & 0x0F;
    let hi_nib = (hi as u8) & 0x0F;
    Ok(lo_nib | (hi_nib << 4))
}

/// Exact Q16.16 arithmetic right shift (`floor(x / 65536)`), matching `NobleTensorErrorBounds.q16Asr16`.
pub const fn q16_asr16(x: i64) -> i64 {
    x >> 16
}

/// Exact clamp to `[-RWKV_Q16_CLAMP, +RWKV_Q16_CLAMP]`.
pub const fn clamp_q16(x: i64) -> i64 {
    if x > RWKV_Q16_CLAMP {
        RWKV_Q16_CLAMP
    } else if x < -RWKV_Q16_CLAMP {
        -RWKV_Q16_CLAMP
    } else {
        x
    }
}

/// Exact reference model for `kernels/nssa2/gemv_int8_q4_dot.nssa`.
pub fn ref_gemv_int8_q4_dot(act: &[i8], w_q4: &[u8], n_pairs: u64, scale_q16: i64) -> i64 {
    if n_pairs > GEMV_Q4_MAX_PAIRS
        || scale_q16 < -GEMV_Q4_MAX_SCALE
        || scale_q16 > GEMV_Q4_MAX_SCALE
    {
        return GEMV_Q4_ERR_SENTINEL;
    }
    let mut acc: i64 = 0;
    for i in 0..(n_pairs as usize) {
        let wb = w_q4[i];
        let w_lo = i64::from(unpack_int4_nibble(wb));
        let w_hi = i64::from(unpack_int4_nibble(wb >> 4));
        let a0 = i64::from(act[2 * i]);
        let a1 = i64::from(act[2 * i + 1]);
        acc += a0 * w_lo + a1 * w_hi;
    }
    q16_asr16(acc * scale_q16)
}

/// Exact reference model for `kernels/nssa2/rwkv_wkv_q8_step.nssa`.
pub fn ref_rwkv_wkv_q8_step(
    state: &mut [i64],
    out: &mut [i64],
    k: &[i64],
    v: &[i64],
    r: &[i64],
    channels: u64,
    decay_q16: i64,
) -> i64 {
    if channels > RWKV_Q16_MAX_CHANNELS || !(0..=RWKV_Q16_MAX_DECAY).contains(&decay_q16) {
        return -1;
    }
    for c in 0..(channels as usize) {
        let s_c = clamp_q16(state[c]);
        let k_c = clamp_q16(k[c]);
        let v_c = clamp_q16(v[c]);
        let r_c = clamp_q16(r[c]);
        let decayed = q16_asr16(decay_q16 * s_c);
        let kv = q16_asr16(k_c * v_c);
        let next_s = clamp_q16(decayed + kv);
        let out_c = clamp_q16(q16_asr16(r_c * next_s));
        state[c] = next_s;
        out[c] = out_c;
    }
    channels as i64
}

/// Exact overflow-free `int8 x int8 -> i64` scalar dot product reference.
pub fn ref_int8_dot(a: &[i8], b: &[i8]) -> i64 {
    let n = a.len().min(b.len());
    let mut acc: i64 = 0;
    for i in 0..n {
        acc += i64::from(a[i]) * i64::from(b[i]);
    }
    acc
}

// ============================================================================
// Backend 1: x86-64 AVX2 256-bit SIMD Quantized `int8` Dot-Product
// ============================================================================

/// Closed typed x86-64 AVX2 tensor instruction enum (ZERO raw-byte escape hatch).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TensorAvx2Inst {
    /// Any `Avx2TypedInst` (includes `vpxor`, `vzeroupper`, `vmovdqu`, and all 47 `RegAllocInst` forms).
    Avx2(Avx2TypedInst),
    /// `vpmovsxbw ymm, xmmword ptr [base + idx]` (`VEX.256.66.0F38.WIG 20 /r` with SIB).
    VpmovsxbwLoadIdx { dst: Ymm, base: Gpr, idx: Gpr },
    /// `vpmovsxbw ymm, xmm` (`VEX.256.66.0F38.WIG 20 /r`).
    VpmovsxbwReg { dst: Ymm, src: Xmm },
    /// `vpmaddwd ymm, ymm, ymm` (`VEX.256.66.0F.WIG F5 /r`).
    Vpmaddwd { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vpmaddubsw ymm, ymm, ymm` (`VEX.256.66.0F38.WIG 04 /r`).
    Vpmaddubsw { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vpmullw ymm, ymm, ymm` (`VEX.256.66.0F.WIG D5 /r`).
    Vpmullw { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vpaddd ymm, ymm, ymm` (`VEX.256.66.0F.WIG FE /r`).
    Vpaddd { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vpaddq ymm, ymm, ymm` (`VEX.256.66.0F.WIG D4 /r`).
    VpaddqYmm { dst: Ymm, src1: Ymm, src2: Ymm },
    /// `vpmovsxdq ymm, xmm` (`VEX.256.66.0F38.WIG 25 /r`).
    Vpmovsxdq { dst: Ymm, src: Xmm },
    /// `vextracti128 xmm, ymm, imm8` (`VEX.256.66.0F3A.W0 39 /r ib`, `imm8 <= 1`).
    Vextracti128 { dst: Xmm, src: Ymm, imm8: u8 },
    /// `vpsrldq xmm, xmm, imm8` (`VEX.128.66.0F.WIG 73 /3 ib`).
    VpsrldqXmm { dst: Xmm, src: Xmm, imm8: u8 },
    /// `vpaddq xmm, xmm, xmm` (`VEX.128.66.0F.WIG D4 /r`).
    VpaddqXmm { dst: Xmm, src1: Xmm, src2: Xmm },
    /// `vmovq r64, xmm` (`VEX.128.66.0F.W1 7E /r`).
    VmovqGprFromXmm { dst: Gpr, src: Xmm },
    /// `movsbq [base + idx], r64` (`REX.W 0F BE /r` with SIB).
    MovsxI8LoadIdx { dst: Gpr, base: Gpr, idx: Gpr },
}

impl TensorAvx2Inst {
    pub const fn base(inst: RegAllocInst) -> Self {
        Self::Avx2(Avx2TypedInst::Superopt(SuperoptTypedInst::Base(inst)))
    }

    pub const fn superopt(inst: SuperoptTypedInst) -> Self {
        Self::Avx2(Avx2TypedInst::Superopt(inst))
    }

    pub const fn vpxor(dst: Ymm, src1: Ymm, src2: Ymm) -> Self {
        Self::superopt(SuperoptTypedInst::Vpxor { dst, src1, src2 })
    }

    pub const fn vzeroupper() -> Self {
        Self::superopt(SuperoptTypedInst::Vzeroupper)
    }
}

fn encode_vex_0f_66_reg_reg(
    out: &mut Vec<u8>,
    l_256: bool,
    opcode: u8,
    dst_enc: u8,
    src1_enc: u8,
    src2_enc: u8,
) {
    let r_inv = if dst_enc >= 8 { 0x00 } else { 0x80 };
    let vvvv = ((!src1_enc) & 0x0F) << 3;
    let l_pp = (if l_256 { 0x04 } else { 0x00 }) | 0x01; // pp = 01 (0x66)
    let modrm = 0xC0 | ((dst_enc & 7) << 3) | (src2_enc & 7);
    if src2_enc < 8 {
        // 2-byte VEX: C5 [R vvvv L pp] opcode ModRM
        out.push(0xC5);
        out.push(r_inv | vvvv | l_pp);
        out.push(opcode);
        out.push(modrm);
    } else {
        // 3-byte VEX: C4 [R X=1 B=0 mmmmm=01] [W=0 vvvv L pp] opcode ModRM
        out.push(0xC4);
        out.push(r_inv | 0x40 | 0x01);
        out.push(vvvv | l_pp);
        out.push(opcode);
        out.push(modrm);
    }
}

fn encode_vex_0f38_66_256_reg_reg(
    out: &mut Vec<u8>,
    opcode: u8,
    dst_enc: u8,
    src1_enc: u8,
    src2_enc: u8,
) {
    let r_inv = if dst_enc >= 8 { 0x00 } else { 0x80 };
    let b_inv = if src2_enc >= 8 { 0x00 } else { 0x20 };
    let vvvv = ((!src1_enc) & 0x0F) << 3;
    let modrm = 0xC0 | ((dst_enc & 7) << 3) | (src2_enc & 7);
    // 3-byte VEX: C4 [R X=1 B mmmmm=02] [W=0 vvvv L=1 pp=01] opcode ModRM
    out.push(0xC4);
    out.push(r_inv | 0x40 | b_inv | 0x02);
    out.push(vvvv | 0x05);
    out.push(opcode);
    out.push(modrm);
}

fn encode_sib_base_idx(
    out: &mut Vec<u8>,
    reg_low3: u8,
    base: Gpr,
    idx: Gpr,
) -> Result<(), X86ExtEncodeError> {
    if idx == Gpr::Rsp {
        return Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp));
    }
    let base_low3 = base.low3() & 7;
    let idx_low3 = idx.low3() & 7;
    let needs_disp8 = base_low3 == 5; // rbp / r13 requires mod=01 disp8=0
    let mod_bits = if needs_disp8 { 0x40 } else { 0x00 };
    out.push(mod_bits | ((reg_low3 & 7) << 3) | 0x04); // rm=100 -> SIB follows
    out.push((idx_low3 << 3) | base_low3); // scale=00 (x1)
    if needs_disp8 {
        out.push(0x00);
    }
    Ok(())
}

impl TypedX86Inst for TensorAvx2Inst {
    type Error = X86ExtEncodeError;

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Self::Error> {
        match *self {
            Self::Avx2(inst) => inst.encode(out),
            Self::VpmovsxbwLoadIdx { dst, base, idx } => {
                if idx == Gpr::Rsp {
                    return Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp));
                }
                let dst_enc = dst as u8;
                let r_inv = if dst_enc >= 8 { 0x00 } else { 0x80 };
                let x_inv = if idx.is_ext() { 0x00 } else { 0x40 };
                let b_inv = if base.is_ext() { 0x00 } else { 0x20 };
                // VEX.256.66.0F38.WIG 20 /r (vvvv = 1111)
                out.push(0xC4);
                out.push(r_inv | x_inv | b_inv | 0x02);
                out.push(0x7D); // W=0, vvvv=1111, L=1, pp=01
                out.push(0x20);
                encode_sib_base_idx(out, dst_enc & 7, base, idx)
            }
            Self::VpmovsxbwReg { dst, src } | Self::Vpmovsxdq { dst, src } => {
                let op = if matches!(*self, Self::VpmovsxbwReg { .. }) {
                    0x20
                } else {
                    0x25
                };
                encode_vex_0f38_66_256_reg_reg(out, op, dst as u8, 0, src as u8);
                Ok(())
            }
            Self::Vpmaddwd { dst, src1, src2 }
            | Self::Vpmullw { dst, src1, src2 }
            | Self::Vpaddd { dst, src1, src2 }
            | Self::VpaddqYmm { dst, src1, src2 } => {
                let op = match *self {
                    Self::Vpmaddwd { .. } => 0xF5,
                    Self::Vpmullw { .. } => 0xD5,
                    Self::Vpaddd { .. } => 0xFE,
                    _ => 0xD4,
                };
                encode_vex_0f_66_reg_reg(out, true, op, dst as u8, src1 as u8, src2 as u8);
                Ok(())
            }
            Self::Vpmaddubsw { dst, src1, src2 } => {
                encode_vex_0f38_66_256_reg_reg(out, 0x04, dst as u8, src1 as u8, src2 as u8);
                Ok(())
            }
            Self::Vextracti128 { dst, src, imm8 } => {
                if imm8 > 1 {
                    return Err(X86ExtEncodeError::InvalidLaneSelectImm { imm8 });
                }
                let src_enc = src as u8; // reg field
                let dst_enc = dst as u8; // rm field
                let r_inv = if src_enc >= 8 { 0x00 } else { 0x80 };
                let b_inv = if dst_enc >= 8 { 0x00 } else { 0x20 };
                // VEX.256.66.0F3A.W0 39 /r ib (ModRM.reg = src, ModRM.rm = dst)
                out.push(0xC4);
                out.push(r_inv | 0x40 | b_inv | 0x03);
                out.push(0x7D); // W=0, vvvv=1111, L=1, pp=01
                out.push(0x39);
                out.push(0xC0 | ((src_enc & 7) << 3) | (dst_enc & 7));
                out.push(imm8);
                Ok(())
            }
            Self::VpsrldqXmm { dst, src, imm8 } => {
                let dst_enc = dst as u8; // vvvv field
                let src_enc = src as u8; // rm field
                let vvvv = ((!dst_enc) & 0x0F) << 3;
                let modrm = 0xC0 | (3 << 3) | (src_enc & 7); // /3
                if src_enc < 8 {
                    // 2-byte VEX: C5 [R=1 vvvv L=0 pp=01] 73 /3 ib
                    out.push(0xC5);
                    out.push(0x80 | vvvv | 0x01);
                    out.push(0x73);
                    out.push(modrm);
                    out.push(imm8);
                } else {
                    // 3-byte VEX: C4 [R=1 X=1 B=0 mmmmm=01] [W=0 vvvv L=0 pp=01] 73 /3 ib
                    out.push(0xC4);
                    out.push(0xC1);
                    out.push(vvvv | 0x01);
                    out.push(0x73);
                    out.push(modrm);
                    out.push(imm8);
                }
                Ok(())
            }
            Self::VpaddqXmm { dst, src1, src2 } => {
                encode_vex_0f_66_reg_reg(out, false, 0xD4, dst as u8, src1 as u8, src2 as u8);
                Ok(())
            }
            Self::VmovqGprFromXmm { dst, src } => {
                let src_enc = src as u8; // reg field
                let dst_enc = dst.enc(); // rm field
                let r_inv = if src_enc >= 8 { 0x00 } else { 0x80 };
                let b_inv = if dst_enc >= 8 { 0x00 } else { 0x20 };
                // VEX.128.66.0F.W1 7E /r (ModRM.reg = src, ModRM.rm = dst)
                out.push(0xC4);
                out.push(r_inv | 0x40 | b_inv | 0x01);
                out.push(0xF9); // W=1, vvvv=1111, L=0, pp=01
                out.push(0x7E);
                out.push(0xC0 | ((src_enc & 7) << 3) | (dst_enc & 7));
                Ok(())
            }
            Self::MovsxI8LoadIdx { dst, base, idx } => {
                if idx == Gpr::Rsp {
                    return Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp));
                }
                let rex = 0x48
                    | if dst.is_ext() { 0x04 } else { 0 }
                    | if idx.is_ext() { 0x02 } else { 0 }
                    | if base.is_ext() { 0x01 } else { 0 };
                out.push(rex);
                out.push(0x0F);
                out.push(0xBE);
                encode_sib_base_idx(out, dst.low3(), base, idx)
            }
        }
    }

    fn jcc_rel8(cc: CondCode, rel8: i8) -> Self {
        Self::base(RegAllocInst::JccRel8 { cc, rel8 })
    }

    fn jcc_rel32(cc: CondCode, rel32: i32) -> Self {
        Self::base(RegAllocInst::JccRel32 { cc, rel32 })
    }

    fn jmp_rel8(rel8: i8) -> Self {
        Self::base(RegAllocInst::JmpRel8 { rel8 })
    }

    fn jmp_rel32(rel32: i32) -> Self {
        Self::base(RegAllocInst::JmpRel32 { rel32 })
    }

    fn call_rel32(rel32: i32) -> Self {
        Self::base(RegAllocInst::CallRel32 { rel32 })
    }
}

fn decode_sib_base_idx(
    bytes: &[u8],
    pos: usize,
    r_ext: u8,
    x_ext: u8,
    b_ext: u8,
) -> Option<(u8, Gpr, Gpr, usize)> {
    if pos + 2 > bytes.len() {
        return None;
    }
    let modrm = bytes[pos];
    let mod_bits = modrm >> 6;
    if (modrm & 7) != 4 || (mod_bits != 0 && mod_bits != 1) {
        return None;
    }
    let sib = bytes[pos + 1];
    if (sib >> 6) != 0 {
        return None; // only scale=1
    }
    let reg_enc = r_ext | ((modrm >> 3) & 7);
    let idx_enc = x_ext | ((sib >> 3) & 7);
    let base_enc = b_ext | (sib & 7);
    let base = Gpr::from_enc(base_enc).ok()?;
    let idx = Gpr::from_enc(idx_enc).ok()?;
    if idx == Gpr::Rsp {
        return None;
    }
    let needs_disp8 = (base_enc & 7) == 5;
    if mod_bits == 0 {
        if needs_disp8 {
            return None;
        }
        Some((reg_enc, base, idx, pos + 2))
    } else {
        if !needs_disp8 || pos + 3 > bytes.len() || bytes[pos + 2] != 0 {
            return None;
        }
        Some((reg_enc, base, idx, pos + 3))
    }
}

fn decode_vex_0f_66_reg_reg(
    bytes: &[u8],
    base_len: usize,
    op: u8,
    modrm: u8,
    r_unextended: bool,
    reg_enc: u8,
    vvvv_reg: u8,
    rm_enc: u8,
    l_bit: bool,
) -> Option<(TensorAvx2Inst, usize)> {
    if l_bit && matches!(op, 0xF5 | 0xD5 | 0xFE | 0xD4) {
        let dst = Ymm::from_enc(reg_enc).ok()?;
        let src1 = Ymm::from_enc(vvvv_reg).ok()?;
        let src2 = Ymm::from_enc(rm_enc).ok()?;
        let inst = match op {
            0xF5 => TensorAvx2Inst::Vpmaddwd { dst, src1, src2 },
            0xD5 => TensorAvx2Inst::Vpmullw { dst, src1, src2 },
            0xFE => TensorAvx2Inst::Vpaddd { dst, src1, src2 },
            0xD4 => TensorAvx2Inst::VpaddqYmm { dst, src1, src2 },
            _ => return None,
        };
        return Some((inst, base_len));
    }
    if !l_bit && op == 0xD4 {
        let dst = Xmm::from_enc(reg_enc).ok()?;
        let src1 = Xmm::from_enc(vvvv_reg).ok()?;
        let src2 = Xmm::from_enc(rm_enc).ok()?;
        return Some((TensorAvx2Inst::VpaddqXmm { dst, src1, src2 }, base_len));
    }
    if !l_bit && op == 0x73 && r_unextended && ((modrm >> 3) & 7) == 3 && bytes.len() > base_len {
        let dst = Xmm::from_enc(vvvv_reg).ok()?;
        let src = Xmm::from_enc(rm_enc).ok()?;
        return Some((
            TensorAvx2Inst::VpsrldqXmm {
                dst,
                src,
                imm8: bytes[base_len],
            },
            base_len + 1,
        ));
    }
    None
}

fn try_decode_tensor_avx2_ext(bytes: &[u8]) -> Option<(TensorAvx2Inst, usize)> {
    if bytes.is_empty() {
        return None;
    }
    // 1. 2-byte VEX (0xC5)
    if bytes[0] == 0xC5 && bytes.len() >= 4 {
        let b1 = bytes[1];
        let op = bytes[2];
        let modrm = bytes[3];
        let r_ext = if (b1 & 0x80) == 0 { 8 } else { 0 };
        let vvvv_reg = (!((b1 >> 3) & 0x0F)) & 0x0F;
        let l_bit = (b1 & 0x04) != 0;
        let pp = b1 & 0x03;
        if pp == 1 && (modrm & 0xC0) == 0xC0 {
            let reg_enc = r_ext | ((modrm >> 3) & 7);
            let rm_enc = modrm & 7;
            if let Some(decoded) = decode_vex_0f_66_reg_reg(
                bytes,
                4,
                op,
                modrm,
                r_ext == 0,
                reg_enc,
                vvvv_reg,
                rm_enc,
                l_bit,
            ) {
                return Some(decoded);
            }
        }
    }

    // 2. 3-byte VEX (0xC4)
    if bytes[0] == 0xC4 && bytes.len() >= 5 {
        let b1 = bytes[1];
        let b2 = bytes[2];
        let op = bytes[3];
        let modrm = bytes[4];
        let r_ext = if (b1 & 0x80) == 0 { 8 } else { 0 };
        let x_ext = if (b1 & 0x40) == 0 { 8 } else { 0 };
        let b_ext = if (b1 & 0x20) == 0 { 8 } else { 0 };
        let mmmmm = b1 & 0x1F;
        let w_bit = (b2 & 0x80) != 0;
        let vvvv_reg = (!((b2 >> 3) & 0x0F)) & 0x0F;
        let l_bit = (b2 & 0x04) != 0;
        let pp = b2 & 0x03;

        // 0F + 66 map (mmmmm == 1, pp == 1)
        if mmmmm == 1 && pp == 1 && (modrm & 0xC0) == 0xC0 {
            let reg_enc = r_ext | ((modrm >> 3) & 7);
            let rm_enc = b_ext | (modrm & 7);
            if !w_bit && (b1 & 0x40) != 0 && b_ext == 8 {
                if let Some(decoded) = decode_vex_0f_66_reg_reg(
                    bytes,
                    5,
                    op,
                    modrm,
                    r_ext == 0,
                    reg_enc,
                    vvvv_reg,
                    rm_enc,
                    l_bit,
                ) {
                    return Some(decoded);
                }
            }
            // VEX.128.66.0F.W1 7E /r -> vmovq r64, xmm
            if w_bit && !l_bit && (b1 & 0x40) != 0 && vvvv_reg == 0 && op == 0x7E {
                let src = Xmm::from_enc(reg_enc).ok()?;
                let dst = Gpr::from_enc(rm_enc).ok()?;
                return Some((TensorAvx2Inst::VmovqGprFromXmm { dst, src }, 5));
            }
        }

        // 0F38 + 66 + L=1 + W=0 map (mmmmm == 2, b2 low bits = 0x05)
        if mmmmm == 2 && !w_bit && l_bit && pp == 1 {
            if op == 0x04 && (b1 & 0x40) != 0 && (modrm & 0xC0) == 0xC0 {
                let dst = Ymm::from_enc(r_ext | ((modrm >> 3) & 7)).ok()?;
                let src1 = Ymm::from_enc(vvvv_reg).ok()?;
                let src2 = Ymm::from_enc(b_ext | (modrm & 7)).ok()?;
                return Some((TensorAvx2Inst::Vpmaddubsw { dst, src1, src2 }, 5));
            }
            if op == 0x20 && vvvv_reg == 0 {
                if (modrm & 0xC0) == 0xC0 && (b1 & 0x40) != 0 {
                    let dst = Ymm::from_enc(r_ext | ((modrm >> 3) & 7)).ok()?;
                    let src = Xmm::from_enc(b_ext | (modrm & 7)).ok()?;
                    return Some((TensorAvx2Inst::VpmovsxbwReg { dst, src }, 5));
                }
                if let Some((reg_enc, base, idx, end)) =
                    decode_sib_base_idx(bytes, 4, r_ext, x_ext, b_ext)
                {
                    let dst = Ymm::from_enc(reg_enc).ok()?;
                    return Some((TensorAvx2Inst::VpmovsxbwLoadIdx { dst, base, idx }, end));
                }
            }
            if op == 0x25 && vvvv_reg == 0 && (b1 & 0x40) != 0 && (modrm & 0xC0) == 0xC0 {
                let dst = Ymm::from_enc(r_ext | ((modrm >> 3) & 7)).ok()?;
                let src = Xmm::from_enc(b_ext | (modrm & 7)).ok()?;
                return Some((TensorAvx2Inst::Vpmovsxdq { dst, src }, 5));
            }
        }

        // 0F3A + 66 + L=1 + W=0 map (mmmmm == 3) -> vextracti128
        if mmmmm == 3
            && !w_bit
            && l_bit
            && pp == 1
            && (b1 & 0x40) != 0
            && vvvv_reg == 0
            && op == 0x39
            && (modrm & 0xC0) == 0xC0
            && bytes.len() >= 6
        {
            let imm8 = bytes[5];
            if imm8 <= 1 {
                let src = Ymm::from_enc(r_ext | ((modrm >> 3) & 7)).ok()?;
                let dst = Xmm::from_enc(b_ext | (modrm & 7)).ok()?;
                return Some((TensorAvx2Inst::Vextracti128 { dst, src, imm8 }, 6));
            }
        }
    }

    // 3. REX.W 0F BE /r (SIB) -> movsbq [base + idx], r64
    if bytes.len() >= 5 && (bytes[0] & 0xF8) == 0x48 && bytes[1] == 0x0F && bytes[2] == 0xBE {
        let rex = bytes[0];
        let r_ext = if (rex & 0x04) != 0 { 8 } else { 0 };
        let x_ext = if (rex & 0x02) != 0 { 8 } else { 0 };
        let b_ext = if (rex & 0x01) != 0 { 8 } else { 0 };
        if let Some((reg_enc, base, idx, end)) = decode_sib_base_idx(bytes, 3, r_ext, x_ext, b_ext)
        {
            let dst = Gpr::from_enc(reg_enc).ok()?;
            return Some((TensorAvx2Inst::MovsxI8LoadIdx { dst, base, idx }, end));
        }
    }

    None
}

/// Bidirectional single-instruction decoder for [`TensorAvx2Inst`].
pub fn decode_one_tensor_avx2(bytes: &[u8]) -> Result<(TensorAvx2Inst, usize), TensorKernelError> {
    if bytes.is_empty() {
        return Err(TensorKernelError::X86Decode(
            "empty instruction stream".into(),
        ));
    }
    if let Some((inst, len)) = try_decode_tensor_avx2_ext(bytes) {
        return Ok((inst, len));
    }
    match decode_one_avx2(bytes) {
        Ok((inst, len)) => Ok((TensorAvx2Inst::Avx2(inst), len)),
        Err(e) => Err(TensorKernelError::X86Decode(format!("{e:?}"))),
    }
}

/// Decode an entire x86-64 AVX2 tensor machine-code stream and verify exact exhaustion.
pub fn decode_stream_tensor_avx2(bytes: &[u8]) -> Result<Vec<TensorAvx2Inst>, TensorKernelError> {
    let mut out = Vec::new();
    let mut off = 0usize;
    while off < bytes.len() {
        let (inst, len) = decode_one_tensor_avx2(&bytes[off..])?;
        if len == 0 {
            return Err(TensorKernelError::X86Decode(format!(
                "zero-length instruction at offset {off}"
            )));
        }
        out.push(inst);
        off += len;
    }
    Ok(out)
}

/// Emitted x86-64 AVX2 quantized `int8` dot-product kernel artifact (serialize-only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Avx2DotArtifact {
    pub symbol: String,
    pub verification_tier: VerificationTier,
    pub residual_assumptions: Vec<ResidualAssumption>,
    pub execution_admitted: bool,
    pub text_bytes: Vec<u8>,
    pub inst_count: usize,
    pub text_blake3: String,
}

/// Emit the x86-64 AVX2 256-bit SIMD quantized `int8 x int8 -> i64` dot-product kernel:
/// `int64_t noble_avx2_int8_dot_checked(const int8_t *a, const int8_t *b, uint64_t count, int64_t *out)`
///
/// Guarantees:
/// - `count >= (1 << 60)` -> returns `-1` (`TENSOR_DOT_ERR_COUNT_TOO_LARGE`) without touching `*out`.
/// - `out == NULL` or (`count > 0 && (a == NULL || b == NULL)`) -> returns `-2` (`TENSOR_DOT_ERR_NULL_PTR`).
/// - `[out, out + 8)` overlaps `[a, a + count)` or `[b, b + count)` -> returns `-3` (`TENSOR_DOT_ERR_ALIASING`).
/// - `count < 16` -> skips SIMD directly to exact `movsbq` scalar tail.
/// - `count >= 16` -> processes 16 `int8` MACs/iter via `vpmovsxbw` + `vpmaddwd` + `vpaddd` in
///   overflow-free `32768`-vector chunks widened to `i64` via `vpmovsxdq` + `vpaddq`, executes
///   `vzeroupper`, handles `count % 16` scalar tail, stores `*out = acc`, returns `0`.
/// - Uses ONLY caller-saved GPRs and YMM0..YMM5 (zero callee-saved clobbers, zero stack spills).
/// - Mandatory bidirectional decode/re-encode roundtrip check before returning.
pub fn emit_avx2_int8_dot_kernel() -> Result<Avx2DotArtifact, TensorKernelError> {
    let mut asm: TypedAsmProgram<TensorAvx2Inst> = TypedAsmProgram::new();

    let lbl_err_count = asm.new_label();
    let lbl_err_null = asm.new_label();
    let lbl_err_alias = asm.new_label();
    let lbl_zero_count = asm.new_label();
    let lbl_check_a_gt = asm.new_label();
    let lbl_check_b_alias = asm.new_label();
    let lbl_check_b_gt = asm.new_label();
    let lbl_alias_ok = asm.new_label();
    let lbl_outer_chunk = asm.new_label();
    let lbl_chunk_ready = asm.new_label();
    let lbl_inner_vec = asm.new_label();
    let lbl_scalar_tail = asm.new_label();
    let lbl_scalar_loop = asm.new_label();
    let lbl_done_store = asm.new_label();

    // 1. Null-output guard: if out (rcx) == 0 -> err_null
    asm.push(TensorAvx2Inst::base(RegAllocInst::TestSelf(Gpr::Rcx)));
    asm.jcc(CondCode::Eq, lbl_err_null);

    // 2. Length guard: if count (rdx) >= (1 << 60) -> err_count
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovImm64 {
        dst: Gpr::R8,
        imm: TENSOR_DOT_MAX_COUNT_EXCLUSIVE,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rdx,
        rhs: Gpr::R8,
    }));
    asm.jcc(CondCode::Uge, lbl_err_count);

    // 3. Zero-length fast path: if count == 0 -> *out = 0; return 0
    asm.push(TensorAvx2Inst::base(RegAllocInst::TestSelf(Gpr::Rdx)));
    asm.jcc(CondCode::Eq, lbl_zero_count);

    // 4. Null-input guards: if a == 0 || b == 0 -> err_null
    asm.push(TensorAvx2Inst::base(RegAllocInst::TestSelf(Gpr::Rdi)));
    asm.jcc(CondCode::Eq, lbl_err_null);
    asm.push(TensorAvx2Inst::base(RegAllocInst::TestSelf(Gpr::Rsi)));
    asm.jcc(CondCode::Eq, lbl_err_null);

    // 5. Non-aliasing guard: [out, out + 8) must NOT overlap [a, a + count)
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rcx,
        rhs: Gpr::Rdi,
    }));
    asm.jcc(CondCode::Ult, lbl_check_a_gt);
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: Gpr::Rcx,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::R9,
        src: Gpr::Rdi,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R9,
        rhs: Gpr::Rdx,
    }));
    asm.jcc(CondCode::Ult, lbl_err_alias);
    asm.jmp(lbl_check_b_alias);

    asm.bind_label(lbl_check_a_gt);
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: Gpr::Rdi,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::R9,
        src: Gpr::Rcx,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRI8 {
        lhs: Gpr::R9,
        imm8: 8,
    }));
    asm.jcc(CondCode::Ult, lbl_err_alias);

    // 6. Non-aliasing guard: [out, out + 8) must NOT overlap [b, b + count)
    asm.bind_label(lbl_check_b_alias);
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rcx,
        rhs: Gpr::Rsi,
    }));
    asm.jcc(CondCode::Ult, lbl_check_b_gt);
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: Gpr::Rcx,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::R9,
        src: Gpr::Rsi,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R9,
        rhs: Gpr::Rdx,
    }));
    asm.jcc(CondCode::Ult, lbl_err_alias);
    asm.jmp(lbl_alias_ok);

    asm.bind_label(lbl_check_b_gt);
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: Gpr::Rsi,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::R9,
        src: Gpr::Rcx,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRI8 {
        lhs: Gpr::R9,
        imm8: 8,
    }));
    asm.jcc(CondCode::Ult, lbl_err_alias);

    // 7. Guards passed: r8 = byte index (0), r11 = scalar i64 accumulator (0)
    asm.bind_label(lbl_alias_ok);
    asm.push(TensorAvx2Inst::base(RegAllocInst::XorSelf32 {
        dst: Gpr::R8,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::XorSelf32 {
        dst: Gpr::R11,
    }));

    // count < 16 -> scalar tail directly
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRI8 {
        lhs: Gpr::Rdx,
        imm8: 16,
    }));
    asm.jcc(CondCode::Ult, lbl_scalar_tail);

    // Initialize 64-bit SIMD vector accumulators (ymm4, ymm5) and r9 = count >> 4 (total 16B vecs)
    asm.push(TensorAvx2Inst::vpxor(Ymm::Ymm4, Ymm::Ymm4, Ymm::Ymm4));
    asm.push(TensorAvx2Inst::vpxor(Ymm::Ymm5, Ymm::Ymm5, Ymm::Ymm5));
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: Gpr::Rdx,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shr,
        dst: Gpr::R9,
        shamt: 4,
    }));

    // Outer chunk loop: process at most 32,768 vectors per i32 chunk (max |lane| <= 2^30 < 2^31-1)
    asm.bind_label(lbl_outer_chunk);
    asm.push(TensorAvx2Inst::vpxor(Ymm::Ymm0, Ymm::Ymm0, Ymm::Ymm0));
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovRR {
        dst: Gpr::R10,
        src: Gpr::R9,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRI32 {
        lhs: Gpr::R10,
        imm32: TENSOR_SIMD_CHUNK_VECS as i32,
    }));
    asm.jcc(CondCode::Ule, lbl_chunk_ready);
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovImm32Z {
        dst: Gpr::R10,
        imm: TENSOR_SIMD_CHUNK_VECS as u32,
    }));

    asm.bind_label(lbl_chunk_ready);
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::R9,
        src: Gpr::R10,
    }));

    // Hot inner AVX2 vector loop: 16 signed int8 MACs per iteration!
    asm.bind_label(lbl_inner_vec);
    asm.push(TensorAvx2Inst::VpmovsxbwLoadIdx {
        dst: Ymm::Ymm1,
        base: Gpr::Rdi,
        idx: Gpr::R8,
    });
    asm.push(TensorAvx2Inst::VpmovsxbwLoadIdx {
        dst: Ymm::Ymm2,
        base: Gpr::Rsi,
        idx: Gpr::R8,
    });
    asm.push(TensorAvx2Inst::Vpmaddwd {
        dst: Ymm::Ymm1,
        src1: Ymm::Ymm1,
        src2: Ymm::Ymm2,
    });
    asm.push(TensorAvx2Inst::Vpaddd {
        dst: Ymm::Ymm0,
        src1: Ymm::Ymm0,
        src2: Ymm::Ymm1,
    });
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::R8,
        imm8: 16,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRI8 {
        op: AluOp::Sub,
        dst: Gpr::R10,
        imm8: 1,
    }));
    asm.jcc(CondCode::Ne, lbl_inner_vec);

    // Widen 8x i32 in ymm0 -> 2x 4x i64 into ymm4 & ymm5 (zero overflow across full 2^60 range)
    asm.push(TensorAvx2Inst::Vpmovsxdq {
        dst: Ymm::Ymm3,
        src: Xmm::Xmm0,
    });
    asm.push(TensorAvx2Inst::Vextracti128 {
        dst: Xmm::Xmm0,
        src: Ymm::Ymm0,
        imm8: 1,
    });
    asm.push(TensorAvx2Inst::Vpmovsxdq {
        dst: Ymm::Ymm0,
        src: Xmm::Xmm0,
    });
    asm.push(TensorAvx2Inst::VpaddqYmm {
        dst: Ymm::Ymm4,
        src1: Ymm::Ymm4,
        src2: Ymm::Ymm3,
    });
    asm.push(TensorAvx2Inst::VpaddqYmm {
        dst: Ymm::Ymm5,
        src1: Ymm::Ymm5,
        src2: Ymm::Ymm0,
    });
    asm.push(TensorAvx2Inst::base(RegAllocInst::TestSelf(Gpr::R9)));
    asm.jcc(CondCode::Ne, lbl_outer_chunk);

    // Horizontal reduction: ymm4 + ymm5 -> r11 (i64), followed by mandatory vzeroupper
    asm.push(TensorAvx2Inst::VpaddqYmm {
        dst: Ymm::Ymm4,
        src1: Ymm::Ymm4,
        src2: Ymm::Ymm5,
    });
    asm.push(TensorAvx2Inst::Vextracti128 {
        dst: Xmm::Xmm1,
        src: Ymm::Ymm4,
        imm8: 1,
    });
    asm.push(TensorAvx2Inst::VpaddqXmm {
        dst: Xmm::Xmm0,
        src1: Xmm::Xmm4,
        src2: Xmm::Xmm1,
    });
    asm.push(TensorAvx2Inst::VpsrldqXmm {
        dst: Xmm::Xmm1,
        src: Xmm::Xmm0,
        imm8: 8,
    });
    asm.push(TensorAvx2Inst::VpaddqXmm {
        dst: Xmm::Xmm0,
        src1: Xmm::Xmm0,
        src2: Xmm::Xmm1,
    });
    asm.push(TensorAvx2Inst::VmovqGprFromXmm {
        dst: Gpr::R11,
        src: Xmm::Xmm0,
    });
    asm.push(TensorAvx2Inst::vzeroupper());

    // 8. Scalar tail for remaining `count % 16` elements (and all `count < 16` calls)
    asm.bind_label(lbl_scalar_tail);
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::Rdx,
    }));
    asm.jcc(CondCode::Uge, lbl_done_store);

    asm.bind_label(lbl_scalar_loop);
    asm.push(TensorAvx2Inst::MovsxI8LoadIdx {
        dst: Gpr::R9,
        base: Gpr::Rdi,
        idx: Gpr::R8,
    });
    asm.push(TensorAvx2Inst::MovsxI8LoadIdx {
        dst: Gpr::R10,
        base: Gpr::Rsi,
        idx: Gpr::R8,
    });
    asm.push(TensorAvx2Inst::base(RegAllocInst::ImulRR {
        dst: Gpr::R9,
        src: Gpr::R10,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::R11,
        src: Gpr::R9,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::R8,
        imm8: 1,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::Rdx,
    }));
    asm.jcc(CondCode::Ult, lbl_scalar_loop);

    // 9. Store final i64 sum to *out and return 0
    asm.bind_label(lbl_done_store);
    asm.push(TensorAvx2Inst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rcx,
        disp: DispKind::Zero,
        src: Gpr::R11,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::XorSelf32 {
        dst: Gpr::Rax,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::Ret));

    // Fast path: count == 0 -> *out = 0, return 0
    asm.bind_label(lbl_zero_count);
    asm.push(TensorAvx2Inst::base(RegAllocInst::XorSelf32 {
        dst: Gpr::R11,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rcx,
        disp: DispKind::Zero,
        src: Gpr::R11,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::XorSelf32 {
        dst: Gpr::Rax,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::Ret));

    // Guard error returns
    asm.bind_label(lbl_err_count);
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: TENSOR_DOT_ERR_COUNT_TOO_LARGE as i32,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::Ret));

    asm.bind_label(lbl_err_null);
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: TENSOR_DOT_ERR_NULL_PTR as i32,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::Ret));

    asm.bind_label(lbl_err_alias);
    asm.push(TensorAvx2Inst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: TENSOR_DOT_ERR_ALIASING as i32,
    }));
    asm.push(TensorAvx2Inst::base(RegAllocInst::Ret));

    let text_bytes = asm.encode_leaf(BranchRelaxPolicy::RelaxShort)?.bytes;

    // Mandatory bidirectional roundtrip verification: encode -> decode -> re-encode == bytes.
    let decoded = decode_stream_tensor_avx2(&text_bytes)?;
    let mut reencoded = Vec::with_capacity(text_bytes.len());
    for inst in &decoded {
        inst.encode(&mut reencoded)?;
    }
    if reencoded != text_bytes {
        return Err(TensorKernelError::RoundtripMismatch {
            target: "x86_64-avx2",
            detail: format!(
                "re-encoded {} B != original {} B",
                reencoded.len(),
                text_bytes.len()
            ),
        });
    }

    let text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
    Ok(Avx2DotArtifact {
        symbol: "noble_avx2_int8_dot_checked".to_string(),
        verification_tier: VerificationTier::T1NativeBytes,
        residual_assumptions: vec![ResidualAssumption::OooCpuMicroarchitecture],
        execution_admitted: false,
        text_bytes,
        inst_count: decoded.len(),
        text_blake3,
    })
}

// ============================================================================
// Backend 2: AArch64 NEON DotProd (`sdot v.4s, v.16b, v.16b`)
// ============================================================================

/// Closed 128-bit AArch64 NEON vector register identifier (`V0..V31`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum VReg128 {
    V0 = 0,
    V1 = 1,
    V2 = 2,
    V3 = 3,
    V4 = 4,
    V5 = 5,
    V6 = 6,
    V7 = 7,
    V8 = 8,
    V9 = 9,
    V10 = 10,
    V11 = 11,
    V12 = 12,
    V13 = 13,
    V14 = 14,
    V15 = 15,
    V16 = 16,
    V17 = 17,
    V18 = 18,
    V19 = 19,
    V20 = 20,
    V21 = 21,
    V22 = 22,
    V23 = 23,
    V24 = 24,
    V25 = 25,
    V26 = 26,
    V27 = 27,
    V28 = 28,
    V29 = 29,
    V30 = 30,
    V31 = 31,
}

impl VReg128 {
    pub const fn enc(self) -> u32 {
        self as u32
    }

    pub fn from_enc(enc: u32) -> Result<Self, TensorKernelError> {
        match enc {
            0 => Ok(Self::V0),
            1 => Ok(Self::V1),
            2 => Ok(Self::V2),
            3 => Ok(Self::V3),
            4 => Ok(Self::V4),
            5 => Ok(Self::V5),
            6 => Ok(Self::V6),
            7 => Ok(Self::V7),
            8 => Ok(Self::V8),
            9 => Ok(Self::V9),
            10 => Ok(Self::V10),
            11 => Ok(Self::V11),
            12 => Ok(Self::V12),
            13 => Ok(Self::V13),
            14 => Ok(Self::V14),
            15 => Ok(Self::V15),
            16 => Ok(Self::V16),
            17 => Ok(Self::V17),
            18 => Ok(Self::V18),
            19 => Ok(Self::V19),
            20 => Ok(Self::V20),
            21 => Ok(Self::V21),
            22 => Ok(Self::V22),
            23 => Ok(Self::V23),
            24 => Ok(Self::V24),
            25 => Ok(Self::V25),
            26 => Ok(Self::V26),
            27 => Ok(Self::V27),
            28 => Ok(Self::V28),
            29 => Ok(Self::V29),
            30 => Ok(Self::V30),
            31 => Ok(Self::V31),
            other => Err(TensorKernelError::InvalidOperand(format!(
                "invalid NEON vector register encoding {other}"
            ))),
        }
    }
}

/// Closed typed AArch64 NEON DotProd + ARMv8-A instruction enum (ZERO `Raw`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TensorA64Inst {
    /// Any base 64-bit ARMv8-A instruction from `noble_isa_lap::aarch64_typed::A64Inst`.
    A64(A64Inst),
    /// `sdot Vd.4s, Vn.16b, Vm.16b` (`0x4E80_9400 | (Vm << 16) | (Vn << 5) | Vd`).
    NeonSdot4s {
        vd: VReg128,
        vn: VReg128,
        vm: VReg128,
    },
    /// `ldr Qt, [Xn, #(imm12_scaled16 * 16)]` (`0x3DC0_0000 | (imm12 << 10) | (Xn << 5) | Vt`).
    NeonLdrQImm {
        vt: VReg128,
        base: A64Reg,
        imm12_scaled16: u16,
    },
    /// `ldr Qt, [Xn], #simm9` (`0x3CC0_0400 | ((simm9 & 0x1FF) << 12) | (Xn << 5) | Vt`).
    NeonLdrQPost {
        vt: VReg128,
        base: A64Reg,
        simm9: i16,
    },
    /// `movi Vd.4s, #0` (`0x4F00_0400 | Vd`).
    NeonMoviZero4s { vd: VReg128 },
    /// `saddlp Vd.2d, Vn.4s` (`0x4EA0_2800 | (Vn << 5) | Vd`).
    NeonSaddlp2d { vd: VReg128, vn: VReg128 },
    /// `add Vd.2d, Vn.2d, Vm.2d` (`0x4EE0_8400 | (Vm << 16) | (Vn << 5) | Vd`).
    NeonAdd2d {
        vd: VReg128,
        vn: VReg128,
        vm: VReg128,
    },
    /// `addp Dd, Vn.2d` (`0x5EF1_B800 | (Vn << 5) | Vd`).
    NeonAddpD { vd: VReg128, vn: VReg128 },
    /// `fmov Xd, Dn` (`0x9E66_0000 | (Vn << 5) | Xd`).
    NeonFmovXFromD { xd: A64Reg, vn: VReg128 },
    /// `ldrsb Xt, [Xn, Xm]` (`0x38A0_6800 | (Xm << 16) | (Xn << 5) | Xt`, 64-bit sign-extended byte load).
    LdrsbReg {
        xt: A64Reg,
        base: A64Reg,
        idx: A64Reg,
    },
}

/// Encode a single [`TensorA64Inst`] into its exact 32-bit little-endian AArch64 instruction word.
pub fn encode_tensor_a64_word(inst: TensorA64Inst) -> Result<u32, TensorKernelError> {
    match inst {
        TensorA64Inst::A64(base) => {
            encode_a64_word(&base).map_err(|e| TensorKernelError::A64Encode(format!("{e:?}")))
        }
        TensorA64Inst::NeonSdot4s { vd, vn, vm } => {
            Ok(0x4E80_9400 | (vm.enc() << 16) | (vn.enc() << 5) | vd.enc())
        }
        TensorA64Inst::NeonLdrQImm {
            vt,
            base,
            imm12_scaled16,
        } => {
            if imm12_scaled16 > 4095 {
                return Err(TensorKernelError::A64Encode(format!(
                    "NeonLdrQImm imm12_scaled16={imm12_scaled16} exceeds 4095"
                )));
            }
            Ok(0x3DC0_0000
                | (u32::from(imm12_scaled16) << 10)
                | ((u32::from(base.enc())) << 5)
                | vt.enc())
        }
        TensorA64Inst::NeonLdrQPost { vt, base, simm9 } => {
            if !(-256..=255).contains(&simm9) {
                return Err(TensorKernelError::A64Encode(format!(
                    "NeonLdrQPost simm9={simm9} outside [-256, 255]"
                )));
            }
            let imm9 = (simm9 as u32) & 0x1FF;
            Ok(0x3CC0_0400 | (imm9 << 12) | (u32::from(base.enc()) << 5) | vt.enc())
        }
        TensorA64Inst::NeonMoviZero4s { vd } => Ok(0x4F00_0400 | vd.enc()),
        TensorA64Inst::NeonSaddlp2d { vd, vn } => Ok(0x4EA0_2800 | (vn.enc() << 5) | vd.enc()),
        TensorA64Inst::NeonAdd2d { vd, vn, vm } => {
            Ok(0x4EE0_8400 | (vm.enc() << 16) | (vn.enc() << 5) | vd.enc())
        }
        TensorA64Inst::NeonAddpD { vd, vn } => Ok(0x5EF1_B800 | (vn.enc() << 5) | vd.enc()),
        TensorA64Inst::NeonFmovXFromD { xd, vn } => {
            Ok(0x9E66_0000 | (vn.enc() << 5) | u32::from(xd.enc()))
        }
        TensorA64Inst::LdrsbReg { xt, base, idx } => Ok(0x38A0_6800
            | (u32::from(idx.enc()) << 16)
            | (u32::from(base.enc()) << 5)
            | u32::from(xt.enc())),
    }
}

/// Bidirectional single-word decoder for [`TensorA64Inst`].
pub fn decode_tensor_a64_word(word: u32) -> Result<TensorA64Inst, TensorKernelError> {
    let vreg = |shift: u32| VReg128::from_enc((word >> shift) & 0x1F);
    let areg = |shift: u32| {
        A64Reg::from_enc(((word >> shift) & 0x1F) as u8)
            .map_err(|e| TensorKernelError::A64Decode(format!("{e:?}")))
    };
    // sdot Vd.4s, Vn.16b, Vm.16b
    if (word & 0xFFE0_FC00) == 0x4E80_9400 {
        return Ok(TensorA64Inst::NeonSdot4s {
            vd: vreg(0)?,
            vn: vreg(5)?,
            vm: vreg(16)?,
        });
    }
    // ldr Qt, [Xn, #imm12*16]
    if (word & 0xFFC0_0000) == 0x3DC0_0000 {
        return Ok(TensorA64Inst::NeonLdrQImm {
            vt: vreg(0)?,
            base: areg(5)?,
            imm12_scaled16: ((word >> 10) & 0xFFF) as u16,
        });
    }
    // ldr Qt, [Xn], #simm9
    if (word & 0xFFE0_0C00) == 0x3CC0_0400 {
        let raw9 = ((word >> 12) & 0x1FF) as i16;
        let simm9 = if (raw9 & 0x100) != 0 {
            raw9 | !0x1FF
        } else {
            raw9
        };
        return Ok(TensorA64Inst::NeonLdrQPost {
            vt: vreg(0)?,
            base: areg(5)?,
            simm9,
        });
    }
    // movi Vd.4s, #0
    if (word & 0xFFFF_FFE0) == 0x4F00_0400 {
        return Ok(TensorA64Inst::NeonMoviZero4s { vd: vreg(0)? });
    }
    // saddlp Vd.2d, Vn.4s
    if (word & 0xFFFF_FC00) == 0x4EA0_2800 {
        return Ok(TensorA64Inst::NeonSaddlp2d {
            vd: vreg(0)?,
            vn: vreg(5)?,
        });
    }
    // add Vd.2d, Vn.2d, Vm.2d
    if (word & 0xFFE0_FC00) == 0x4EE0_8400 {
        return Ok(TensorA64Inst::NeonAdd2d {
            vd: vreg(0)?,
            vn: vreg(5)?,
            vm: vreg(16)?,
        });
    }
    // addp Dd, Vn.2d
    if (word & 0xFFFF_FC00) == 0x5EF1_B800 {
        return Ok(TensorA64Inst::NeonAddpD {
            vd: vreg(0)?,
            vn: vreg(5)?,
        });
    }
    // fmov Xd, Dn
    if (word & 0xFFFF_FC00) == 0x9E66_0000 {
        return Ok(TensorA64Inst::NeonFmovXFromD {
            xd: areg(0)?,
            vn: vreg(5)?,
        });
    }
    // ldrsb Xt, [Xn, Xm]
    if (word & 0xFFE0_FC00) == 0x38A0_6800 {
        return Ok(TensorA64Inst::LdrsbReg {
            xt: areg(0)?,
            base: areg(5)?,
            idx: areg(16)?,
        });
    }
    decode_a64_word(word)
        .map(TensorA64Inst::A64)
        .map_err(|e| TensorKernelError::A64Decode(format!("{e:?}")))
}

/// Decode a little-endian AArch64 NEON DotProd byte stream.
pub fn decode_stream_tensor_a64(bytes: &[u8]) -> Result<Vec<TensorA64Inst>, TensorKernelError> {
    if bytes.len() % 4 != 0 {
        return Err(TensorKernelError::A64Decode(format!(
            "AArch64 byte stream length {} is not a multiple of 4",
            bytes.len()
        )));
    }
    let mut out = Vec::with_capacity(bytes.len() / 4);
    for chunk in bytes.chunks_exact(4) {
        let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        out.push(decode_tensor_a64_word(word)?);
    }
    Ok(out)
}

/// Minimal deterministic label-patching assembler for [`TensorA64Inst`].
struct TensorA64Asm {
    items: Vec<A64AsmItem>,
}

enum A64AsmItem {
    Inst(TensorA64Inst),
    Label(u32),
    B(u32),
    BCond(A64Cond, u32),
    Cbz(A64Reg, u32),
    Cbnz(A64Reg, u32),
}

impl TensorA64Asm {
    fn new() -> Self {
        Self { items: Vec::new() }
    }

    fn push(&mut self, inst: TensorA64Inst) {
        self.items.push(A64AsmItem::Inst(inst));
    }

    fn a64(&mut self, inst: A64Inst) {
        self.items.push(A64AsmItem::Inst(TensorA64Inst::A64(inst)));
    }

    fn label(&mut self, id: u32) {
        self.items.push(A64AsmItem::Label(id));
    }

    fn b(&mut self, target: u32) {
        self.items.push(A64AsmItem::B(target));
    }

    fn b_cond(&mut self, cond: A64Cond, target: u32) {
        self.items.push(A64AsmItem::BCond(cond, target));
    }

    fn cbz(&mut self, rt: A64Reg, target: u32) {
        self.items.push(A64AsmItem::Cbz(rt, target));
    }

    fn cbnz(&mut self, rt: A64Reg, target: u32) {
        self.items.push(A64AsmItem::Cbnz(rt, target));
    }

    fn assemble(self) -> Result<Vec<u8>, TensorKernelError> {
        let mut labels: BTreeMap<u32, i32> = BTreeMap::new();
        let mut pc: i32 = 0;
        for item in &self.items {
            match *item {
                A64AsmItem::Label(id) => {
                    if labels.insert(id, pc).is_some() {
                        return Err(TensorKernelError::A64Encode(format!(
                            "duplicate AArch64 label {id}"
                        )));
                    }
                }
                _ => pc += 4,
            }
        }
        let mut bytes = Vec::with_capacity(pc as usize);
        let mut cur: i32 = 0;
        let resolve_offset = |target: u32, cur_pc: i32| -> Result<i32, TensorKernelError> {
            let dst = *labels.get(&target).ok_or_else(|| {
                TensorKernelError::A64Encode(format!("undefined A64 label {target}"))
            })?;
            Ok(dst - cur_pc)
        };
        for item in self.items {
            let inst = match item {
                A64AsmItem::Label(_) => continue,
                A64AsmItem::Inst(i) => i,
                A64AsmItem::B(target) => TensorA64Inst::A64(A64Inst::B {
                    byte_offset: resolve_offset(target, cur)?,
                }),
                A64AsmItem::BCond(cond, target) => TensorA64Inst::A64(A64Inst::BCond {
                    cond,
                    byte_offset: resolve_offset(target, cur)?,
                }),
                A64AsmItem::Cbz(rt, target) => TensorA64Inst::A64(A64Inst::Cbz {
                    rt,
                    byte_offset: resolve_offset(target, cur)?,
                }),
                A64AsmItem::Cbnz(rt, target) => TensorA64Inst::A64(A64Inst::Cbnz {
                    rt,
                    byte_offset: resolve_offset(target, cur)?,
                }),
            };
            let word = encode_tensor_a64_word(inst)?;
            bytes.extend_from_slice(&word.to_le_bytes());
            cur += 4;
        }
        Ok(bytes)
    }
}

/// Emitted AArch64 NEON DotProd `int8` dot-product kernel artifact (serialize-only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NeonSdotArtifact {
    pub symbol: String,
    pub verification_tier: VerificationTier,
    pub residual_assumptions: Vec<ResidualAssumption>,
    pub execution_admitted: bool,
    pub text_bytes: Vec<u8>,
    pub inst_count: usize,
    pub text_blake3: String,
}

/// Emit the AArch64 NEON DotProd (`sdot v.4s, v.16b, v.16b`) quantized `int8 x int8 -> i64`
/// dot-product kernel:
/// `int64_t noble_neon_sdot_int8_dot_checked(const int8_t *a /*x0*/, const int8_t *b /*x1*/, uint64_t count /*x2*/, int64_t *out /*x3*/)`
///
/// Uses `sdot v0.4s, v1.16b, v2.16b` in overflow-free `32768`-vector chunks widened to `2x i64`
/// via `saddlp v3.2d, v0.4s` + `add v4.2d, v4.2d, v3.2d` + `addp d4, v4.2d` + `fmov x8, d4`,
/// with `count >= (1 << 60)`, null, non-aliasing, and `count < 16` scalar-tail (`ldrsb`) guards.
pub fn emit_aarch64_neon_sdot_kernel() -> Result<NeonSdotArtifact, TensorKernelError> {
    let mut asm = TensorA64Asm::new();

    const L_ERR_COUNT: u32 = 1;
    const L_ERR_NULL: u32 = 2;
    const L_ERR_ALIAS: u32 = 3;
    const L_ZERO_COUNT: u32 = 4;
    const L_CHECK_A_GT: u32 = 5;
    const L_CHECK_B_ALIAS: u32 = 6;
    const L_CHECK_B_GT: u32 = 7;
    const L_ALIAS_OK: u32 = 8;
    const L_OUTER_CHUNK: u32 = 9;
    const L_CHUNK_READY: u32 = 10;
    const L_INNER_VEC: u32 = 11;
    const L_SCALAR_TAIL: u32 = 12;
    const L_SCALAR_LOOP: u32 = 13;
    const L_DONE_STORE: u32 = 14;

    // 1. Null-output guard: cbz x3, L_ERR_NULL
    asm.cbz(A64Reg::X3, L_ERR_NULL);

    // 2. Length guard: x4 = 1 << 60 (movz x4, #0x1000, lsl #48); cmp x2, x4; b.hs L_ERR_COUNT
    asm.a64(A64Inst::Movz {
        rd: A64Reg::X4,
        imm16: 0x1000,
        hw: 3,
    });
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::SpZr,
        rn: A64Reg::X2,
        rm: A64Reg::X4,
    });
    asm.b_cond(A64Cond::Hs, L_ERR_COUNT);

    // 3. Zero-count fast path
    asm.cbz(A64Reg::X2, L_ZERO_COUNT);

    // 4. Null-input guards
    asm.cbz(A64Reg::X0, L_ERR_NULL);
    asm.cbz(A64Reg::X1, L_ERR_NULL);

    // 5. Non-aliasing guard: [out, out+8) vs [a, a+count)
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::SpZr,
        rn: A64Reg::X3,
        rm: A64Reg::X0,
    });
    asm.b_cond(A64Cond::Lo, L_CHECK_A_GT);
    asm.a64(A64Inst::SubReg {
        rd: A64Reg::X5,
        rn: A64Reg::X3,
        rm: A64Reg::X0,
    });
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::SpZr,
        rn: A64Reg::X5,
        rm: A64Reg::X2,
    });
    asm.b_cond(A64Cond::Lo, L_ERR_ALIAS);
    asm.b(L_CHECK_B_ALIAS);

    asm.label(L_CHECK_A_GT);
    asm.a64(A64Inst::SubReg {
        rd: A64Reg::X5,
        rn: A64Reg::X0,
        rm: A64Reg::X3,
    });
    asm.a64(A64Inst::SubsImm {
        rd: A64Reg::SpZr,
        rn: A64Reg::X5,
        imm12: 8,
    });
    asm.b_cond(A64Cond::Lo, L_ERR_ALIAS);

    // 6. Non-aliasing guard: [out, out+8) vs [b, b+count)
    asm.label(L_CHECK_B_ALIAS);
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::SpZr,
        rn: A64Reg::X3,
        rm: A64Reg::X1,
    });
    asm.b_cond(A64Cond::Lo, L_CHECK_B_GT);
    asm.a64(A64Inst::SubReg {
        rd: A64Reg::X5,
        rn: A64Reg::X3,
        rm: A64Reg::X1,
    });
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::SpZr,
        rn: A64Reg::X5,
        rm: A64Reg::X2,
    });
    asm.b_cond(A64Cond::Lo, L_ERR_ALIAS);
    asm.b(L_ALIAS_OK);

    asm.label(L_CHECK_B_GT);
    asm.a64(A64Inst::SubReg {
        rd: A64Reg::X5,
        rn: A64Reg::X1,
        rm: A64Reg::X3,
    });
    asm.a64(A64Inst::SubsImm {
        rd: A64Reg::SpZr,
        rn: A64Reg::X5,
        imm12: 8,
    });
    asm.b_cond(A64Cond::Lo, L_ERR_ALIAS);

    // 7. Guards passed: x8 = scalar i64 acc (0), x9 = remaining count
    asm.label(L_ALIAS_OK);
    asm.a64(A64Inst::Movz {
        rd: A64Reg::X8,
        imm16: 0,
        hw: 0,
    });
    asm.a64(A64Inst::AddImm {
        rd: A64Reg::X9,
        rn: A64Reg::X2,
        imm12: 0,
    });

    // count < 16 -> scalar tail
    asm.a64(A64Inst::SubsImm {
        rd: A64Reg::SpZr,
        rn: A64Reg::X9,
        imm12: 16,
    });
    asm.b_cond(A64Cond::Lo, L_SCALAR_TAIL);

    // SIMD init: v4 = 0 (2x i64 total acc), x6 = count >> 4 (total 16B vectors), x9 = count & 15
    asm.push(TensorA64Inst::NeonMoviZero4s { vd: VReg128::V4 });
    asm.a64(A64Inst::LsrImm {
        rd: A64Reg::X6,
        rn: A64Reg::X2,
        shamt: 4,
    });
    asm.a64(A64Inst::AndImm {
        rd: A64Reg::X9,
        rn: A64Reg::X2,
        imm: 15,
    });
    // x11 = chunk limit 32768
    asm.a64(A64Inst::Movz {
        rd: A64Reg::X11,
        imm16: TENSOR_SIMD_CHUNK_VECS as u16,
        hw: 0,
    });

    // Outer chunk loop
    asm.label(L_OUTER_CHUNK);
    asm.push(TensorA64Inst::NeonMoviZero4s { vd: VReg128::V0 });
    asm.a64(A64Inst::AddImm {
        rd: A64Reg::X7,
        rn: A64Reg::X6,
        imm12: 0,
    });
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::SpZr,
        rn: A64Reg::X7,
        rm: A64Reg::X11,
    });
    asm.b_cond(A64Cond::Ls, L_CHUNK_READY);
    asm.a64(A64Inst::AddImm {
        rd: A64Reg::X7,
        rn: A64Reg::X11,
        imm12: 0,
    });

    asm.label(L_CHUNK_READY);
    asm.a64(A64Inst::SubReg {
        rd: A64Reg::X6,
        rn: A64Reg::X6,
        rm: A64Reg::X7,
    });

    // Hot NEON DotProd inner loop: 16 signed int8 MACs per iteration via `sdot v0.4s, v1.16b, v2.16b`!
    asm.label(L_INNER_VEC);
    asm.push(TensorA64Inst::NeonLdrQPost {
        vt: VReg128::V1,
        base: A64Reg::X0,
        simm9: 16,
    });
    asm.push(TensorA64Inst::NeonLdrQPost {
        vt: VReg128::V2,
        base: A64Reg::X1,
        simm9: 16,
    });
    asm.push(TensorA64Inst::NeonSdot4s {
        vd: VReg128::V0,
        vn: VReg128::V1,
        vm: VReg128::V2,
    });
    asm.a64(A64Inst::SubsImm {
        rd: A64Reg::X7,
        rn: A64Reg::X7,
        imm12: 1,
    });
    asm.b_cond(A64Cond::Ne, L_INNER_VEC);

    // Widen 4x i32 (v0) -> 2x i64 (v3) via `saddlp` and accumulate into v4
    asm.push(TensorA64Inst::NeonSaddlp2d {
        vd: VReg128::V3,
        vn: VReg128::V0,
    });
    asm.push(TensorA64Inst::NeonAdd2d {
        vd: VReg128::V4,
        vn: VReg128::V4,
        vm: VReg128::V3,
    });
    asm.cbnz(A64Reg::X6, L_OUTER_CHUNK);

    // Horizontal pairwise reduce v4.2d -> d4 -> x8
    asm.push(TensorA64Inst::NeonAddpD {
        vd: VReg128::V4,
        vn: VReg128::V4,
    });
    asm.push(TensorA64Inst::NeonFmovXFromD {
        xd: A64Reg::X8,
        vn: VReg128::V4,
    });

    // 8. Scalar tail (x9 = remaining bytes 0..15; x0, x1 already point at tail start)
    asm.label(L_SCALAR_TAIL);
    asm.cbz(A64Reg::X9, L_DONE_STORE);
    asm.a64(A64Inst::Movz {
        rd: A64Reg::X5,
        imm16: 0,
        hw: 0,
    });

    asm.label(L_SCALAR_LOOP);
    asm.push(TensorA64Inst::LdrsbReg {
        xt: A64Reg::X10,
        base: A64Reg::X0,
        idx: A64Reg::X5,
    });
    asm.push(TensorA64Inst::LdrsbReg {
        xt: A64Reg::X12,
        base: A64Reg::X1,
        idx: A64Reg::X5,
    });
    asm.a64(A64Inst::Mul {
        rd: A64Reg::X10,
        rn: A64Reg::X10,
        rm: A64Reg::X12,
    });
    asm.a64(A64Inst::AddReg {
        rd: A64Reg::X8,
        rn: A64Reg::X8,
        rm: A64Reg::X10,
    });
    asm.a64(A64Inst::AddImm {
        rd: A64Reg::X5,
        rn: A64Reg::X5,
        imm12: 1,
    });
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::SpZr,
        rn: A64Reg::X5,
        rm: A64Reg::X9,
    });
    asm.b_cond(A64Cond::Lo, L_SCALAR_LOOP);

    // 9. Store *out = x8, return 0
    asm.label(L_DONE_STORE);
    asm.a64(A64Inst::StrU64 {
        rt: A64Reg::X8,
        rn: A64Reg::X3,
        byte_offset: 0,
    });
    asm.a64(A64Inst::Movz {
        rd: A64Reg::X0,
        imm16: 0,
        hw: 0,
    });
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.label(L_ZERO_COUNT);
    asm.a64(A64Inst::StrU64 {
        rt: A64Reg::SpZr,
        rn: A64Reg::X3,
        byte_offset: 0,
    });
    asm.a64(A64Inst::Movz {
        rd: A64Reg::X0,
        imm16: 0,
        hw: 0,
    });
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.label(L_ERR_COUNT);
    asm.a64(A64Inst::Movn {
        rd: A64Reg::X0,
        imm16: 0,
        hw: 0,
    }); // -1
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.label(L_ERR_NULL);
    asm.a64(A64Inst::Movn {
        rd: A64Reg::X0,
        imm16: 1,
        hw: 0,
    }); // -2
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.label(L_ERR_ALIAS);
    asm.a64(A64Inst::Movn {
        rd: A64Reg::X0,
        imm16: 2,
        hw: 0,
    }); // -3
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    let text_bytes = asm.assemble()?;
    let decoded = decode_stream_tensor_a64(&text_bytes)?;
    let mut reencoded = Vec::with_capacity(text_bytes.len());
    for &inst in &decoded {
        let word = encode_tensor_a64_word(inst)?;
        reencoded.extend_from_slice(&word.to_le_bytes());
    }
    if reencoded != text_bytes {
        return Err(TensorKernelError::RoundtripMismatch {
            target: "aarch64-neon-dotprod",
            detail: format!(
                "re-encoded {} B != original {} B",
                reencoded.len(),
                text_bytes.len()
            ),
        });
    }

    let text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
    Ok(NeonSdotArtifact {
        symbol: "noble_neon_sdot_int8_dot_checked".to_string(),
        verification_tier: VerificationTier::T1NativeBytes,
        residual_assumptions: vec![ResidualAssumption::OooCpuMicroarchitecture],
        execution_admitted: false,
        text_bytes,
        inst_count: decoded.len(),
        text_blake3,
    })
}

// ============================================================================
// Backend 3A: GPU PTX 8.0 (`dp4a.s32.s32`) Warp Dot-Product (`T3_ACCEL_IR`)
// ============================================================================

/// Closed typed PTX 8.0 statement AST (ZERO raw unvalidated blobs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PtxStmt {
    RegDecl {
        ty: &'static str,
        name: &'static str,
    },
    LdParam {
        ty: &'static str,
        dst: &'static str,
        param: &'static str,
    },
    MovReg {
        ty: &'static str,
        dst: &'static str,
        src: &'static str,
    },
    MovImm {
        ty: &'static str,
        dst: &'static str,
        imm: i64,
    },
    SetpGeU64 {
        pred: &'static str,
        lhs: &'static str,
        rhs: &'static str,
    },
    SetpGeU32 {
        pred: &'static str,
        lhs: &'static str,
        rhs: &'static str,
    },
    SetpEqU32 {
        pred: &'static str,
        lhs: &'static str,
        rhs: &'static str,
    },
    PredBra {
        pred: &'static str,
        label: &'static str,
    },
    Bra {
        label: &'static str,
    },
    Label(&'static str),
    ShrU64Imm {
        dst: &'static str,
        src: &'static str,
        shamt: u8,
    },
    MulWideU32 {
        dst: &'static str,
        a: &'static str,
        b: &'static str,
    },
    AddU64 {
        dst: &'static str,
        a: &'static str,
        b: &'static str,
    },
    AddU32Imm {
        dst: &'static str,
        src: &'static str,
        imm: u32,
    },
    LdGlobalU32 {
        dst: &'static str,
        addr: &'static str,
    },
    Dp4aS32 {
        dst: &'static str,
        a: &'static str,
        b: &'static str,
        c: &'static str,
    },
    CvtS64S32 {
        dst: &'static str,
        src: &'static str,
    },
    AddS64 {
        dst: &'static str,
        a: &'static str,
        b: &'static str,
    },
    ShflSyncDownB32 {
        dst: &'static str,
        src: &'static str,
        offset: u8,
        clamp: u8,
        mask: u32,
    },
    AddS32 {
        dst: &'static str,
        a: &'static str,
        b: &'static str,
    },
    MovB64Unpack {
        lo: &'static str,
        hi: &'static str,
        src: &'static str,
    },
    MovB64Pack {
        dst: &'static str,
        lo: &'static str,
        hi: &'static str,
    },
    StGlobalS64 {
        addr: &'static str,
        val: &'static str,
    },
    Ret,
}

impl PtxStmt {
    fn render(&self) -> String {
        match *self {
            Self::RegDecl { ty, name } => format!("    .reg .{ty} {name};"),
            Self::LdParam { ty, dst, param } => format!("    ld.param.{ty} {dst}, [{param}];"),
            Self::MovReg { ty, dst, src } => format!("    mov.{ty} {dst}, {src};"),
            Self::MovImm { ty, dst, imm } => format!("    mov.{ty} {dst}, {imm};"),
            Self::SetpGeU64 { pred, lhs, rhs } => format!("    setp.ge.u64 {pred}, {lhs}, {rhs};"),
            Self::SetpGeU32 { pred, lhs, rhs } => format!("    setp.ge.u32 {pred}, {lhs}, {rhs};"),
            Self::SetpEqU32 { pred, lhs, rhs } => format!("    setp.eq.u32 {pred}, {lhs}, {rhs};"),
            Self::PredBra { pred, label } => format!("    @{pred} bra {label};"),
            Self::Bra { label } => format!("    bra {label};"),
            Self::Label(l) => format!("{l}:"),
            Self::ShrU64Imm { dst, src, shamt } => format!("    shr.u64 {dst}, {src}, {shamt};"),
            Self::MulWideU32 { dst, a, b } => format!("    mul.wide.u32 {dst}, {a}, {b};"),
            Self::AddU64 { dst, a, b } => format!("    add.u64 {dst}, {a}, {b};"),
            Self::AddU32Imm { dst, src, imm } => format!("    add.u32 {dst}, {src}, {imm};"),
            Self::LdGlobalU32 { dst, addr } => format!("    ld.global.u32 {dst}, [{addr}];"),
            Self::Dp4aS32 { dst, a, b, c } => format!("    dp4a.s32.s32 {dst}, {a}, {b}, {c};"),
            Self::CvtS64S32 { dst, src } => format!("    cvt.s64.s32 {dst}, {src};"),
            Self::AddS64 { dst, a, b } => format!("    add.s64 {dst}, {a}, {b};"),
            Self::ShflSyncDownB32 {
                dst,
                src,
                offset,
                clamp,
                mask,
            } => format!("    shfl.sync.down.b32 {dst}, {src}, {offset}, {clamp}, 0x{mask:08x};"),
            Self::AddS32 { dst, a, b } => format!("    add.s32 {dst}, {a}, {b};"),
            Self::MovB64Unpack { lo, hi, src } => format!("    mov.b64 {{{lo}, {hi}}}, {src};"),
            Self::MovB64Pack { dst, lo, hi } => format!("    mov.b64 {dst}, {{{lo}, {hi}}};"),
            Self::StGlobalS64 { addr, val } => format!("    st.global.s64 [{addr}], {val};"),
            Self::Ret => "    ret;".to_string(),
        }
    }
}

/// Emitted PTX 8.0 warp `dp4a.s32.s32` dot-product artifact (`T3_ACCEL_IR`, serialize-only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PtxKernelArtifact {
    pub entry_name: String,
    pub ptx_version: String,
    pub sm_target: String,
    pub verification_tier: VerificationTier,
    pub residual_assumptions: Vec<ResidualAssumption>,
    pub execution_admitted: bool,
    pub ptx_source: String,
    pub ptx_blake3: String,
}

/// Emit a deterministic PTX 8.0 (`sm_80`) warp-level `dp4a.s32.s32` quantized `int8` dot-product
/// kernel (`T3_ACCEL_IR` with explicit [`ResidualAssumption::GpuDriverAndPtxJit`]).
pub fn emit_ptx80_dp4a_dot_kernel() -> Result<PtxKernelArtifact, TensorKernelError> {
    let stmts = vec![
        PtxStmt::RegDecl {
            ty: "pred",
            name: "%p<4>",
        },
        PtxStmt::RegDecl {
            ty: "u32",
            name: "%r<10>",
        },
        PtxStmt::RegDecl {
            ty: "s32",
            name: "%s<6>",
        },
        PtxStmt::RegDecl {
            ty: "u64",
            name: "%rd<10>",
        },
        PtxStmt::RegDecl {
            ty: "s64",
            name: "%acc<4>",
        },
        PtxStmt::LdParam {
            ty: "u64",
            dst: "%rd0",
            param: "param_a",
        },
        PtxStmt::LdParam {
            ty: "u64",
            dst: "%rd1",
            param: "param_b",
        },
        PtxStmt::LdParam {
            ty: "u64",
            dst: "%rd2",
            param: "param_n_bytes",
        },
        PtxStmt::LdParam {
            ty: "u64",
            dst: "%rd3",
            param: "param_out",
        },
        // Length guard: reject n_bytes >= (1 << 60)
        PtxStmt::MovImm {
            ty: "u64",
            dst: "%rd4",
            imm: TENSOR_DOT_MAX_COUNT_EXCLUSIVE as i64,
        },
        PtxStmt::SetpGeU64 {
            pred: "%p0",
            lhs: "%rd2",
            rhs: "%rd4",
        },
        PtxStmt::PredBra {
            pred: "%p0",
            label: "$L_DONE",
        },
        // n_quads = n_bytes >> 2 (each dp4a consumes 4 signed int8 elements)
        PtxStmt::ShrU64Imm {
            dst: "%rd5",
            src: "%rd2",
            shamt: 2,
        },
        PtxStmt::MovReg {
            ty: "u32",
            dst: "%r0",
            src: "%tid.x",
        },
        PtxStmt::MovImm {
            ty: "s64",
            dst: "%acc0",
            imm: 0,
        },
        PtxStmt::MovImm {
            ty: "u32",
            dst: "%r1",
            imm: 4,
        },
        PtxStmt::Label("$L_LOOP"),
        PtxStmt::CvtS64S32 {
            dst: "%acc3",
            src: "%r0",
        },
        PtxStmt::MovReg {
            ty: "u64",
            dst: "%rd6",
            src: "%acc3",
        },
        PtxStmt::SetpGeU64 {
            pred: "%p1",
            lhs: "%rd6",
            rhs: "%rd5",
        },
        PtxStmt::PredBra {
            pred: "%p1",
            label: "$L_REDUCE",
        },
        PtxStmt::MulWideU32 {
            dst: "%rd7",
            a: "%r0",
            b: "%r1",
        },
        PtxStmt::AddU64 {
            dst: "%rd8",
            a: "%rd0",
            b: "%rd7",
        },
        PtxStmt::AddU64 {
            dst: "%rd9",
            a: "%rd1",
            b: "%rd7",
        },
        PtxStmt::LdGlobalU32 {
            dst: "%r2",
            addr: "%rd8",
        },
        PtxStmt::LdGlobalU32 {
            dst: "%r3",
            addr: "%rd9",
        },
        PtxStmt::MovImm {
            ty: "s32",
            dst: "%s0",
            imm: 0,
        },
        PtxStmt::Dp4aS32 {
            dst: "%s1",
            a: "%r2",
            b: "%r3",
            c: "%s0",
        },
        PtxStmt::CvtS64S32 {
            dst: "%acc1",
            src: "%s1",
        },
        PtxStmt::AddS64 {
            dst: "%acc0",
            a: "%acc0",
            b: "%acc1",
        },
        PtxStmt::AddU32Imm {
            dst: "%r0",
            src: "%r0",
            imm: 32,
        },
        PtxStmt::Bra { label: "$L_LOOP" },
        // Full 32-lane warp butterfly reduction via shfl.sync.down.b32 on lo/hi 32-bit halves
        PtxStmt::Label("$L_REDUCE"),
        PtxStmt::MovB64Unpack {
            lo: "%r4",
            hi: "%r5",
            src: "%acc0",
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r6",
            src: "%r4",
            offset: 16,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r7",
            src: "%r5",
            offset: 16,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::MovB64Pack {
            dst: "%acc2",
            lo: "%r6",
            hi: "%r7",
        },
        PtxStmt::AddS64 {
            dst: "%acc0",
            a: "%acc0",
            b: "%acc2",
        },
        PtxStmt::MovB64Unpack {
            lo: "%r4",
            hi: "%r5",
            src: "%acc0",
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r6",
            src: "%r4",
            offset: 8,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r7",
            src: "%r5",
            offset: 8,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::MovB64Pack {
            dst: "%acc2",
            lo: "%r6",
            hi: "%r7",
        },
        PtxStmt::AddS64 {
            dst: "%acc0",
            a: "%acc0",
            b: "%acc2",
        },
        PtxStmt::MovB64Unpack {
            lo: "%r4",
            hi: "%r5",
            src: "%acc0",
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r6",
            src: "%r4",
            offset: 4,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r7",
            src: "%r5",
            offset: 4,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::MovB64Pack {
            dst: "%acc2",
            lo: "%r6",
            hi: "%r7",
        },
        PtxStmt::AddS64 {
            dst: "%acc0",
            a: "%acc0",
            b: "%acc2",
        },
        PtxStmt::MovB64Unpack {
            lo: "%r4",
            hi: "%r5",
            src: "%acc0",
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r6",
            src: "%r4",
            offset: 2,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r7",
            src: "%r5",
            offset: 2,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::MovB64Pack {
            dst: "%acc2",
            lo: "%r6",
            hi: "%r7",
        },
        PtxStmt::AddS64 {
            dst: "%acc0",
            a: "%acc0",
            b: "%acc2",
        },
        PtxStmt::MovB64Unpack {
            lo: "%r4",
            hi: "%r5",
            src: "%acc0",
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r6",
            src: "%r4",
            offset: 1,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::ShflSyncDownB32 {
            dst: "%r7",
            src: "%r5",
            offset: 1,
            clamp: 31,
            mask: 0xFFFF_FFFF,
        },
        PtxStmt::MovB64Pack {
            dst: "%acc2",
            lo: "%r6",
            hi: "%r7",
        },
        PtxStmt::AddS64 {
            dst: "%acc0",
            a: "%acc0",
            b: "%acc2",
        },
        // Lane 0 writes the warp sum to *out
        PtxStmt::MovReg {
            ty: "u32",
            dst: "%r8",
            src: "%tid.x",
        },
        PtxStmt::MovImm {
            ty: "u32",
            dst: "%r9",
            imm: 0,
        },
        PtxStmt::SetpEqU32 {
            pred: "%p2",
            lhs: "%r8",
            rhs: "%r9",
        },
        PtxStmt::PredBra {
            pred: "%p2",
            label: "$L_STORE",
        },
        PtxStmt::Bra { label: "$L_DONE" },
        PtxStmt::Label("$L_STORE"),
        PtxStmt::StGlobalS64 {
            addr: "%rd3",
            val: "%acc0",
        },
        PtxStmt::Label("$L_DONE"),
        PtxStmt::Ret,
    ];

    let mut ptx = String::new();
    ptx.push_str("// Noble v3.0 Tensor Kernel (VerificationTier::T3_ACCEL_IR)\n");
    ptx.push_str("// ResidualAssumption: gpu_driver_and_ptx_jit (outside Lean TCB)\n");
    ptx.push_str(".version 8.0\n");
    ptx.push_str(".target sm_80\n");
    ptx.push_str(".address_size 64\n\n");
    ptx.push_str(".visible .entry noble_dp4a_int8_dot(\n");
    ptx.push_str("    .param .u64 param_a,\n");
    ptx.push_str("    .param .u64 param_b,\n");
    ptx.push_str("    .param .u64 param_n_bytes,\n");
    ptx.push_str("    .param .u64 param_out\n");
    ptx.push_str(")\n{\n");
    for stmt in &stmts {
        ptx.push_str(&stmt.render());
        ptx.push('\n');
    }
    ptx.push_str("}\n");

    let artifact = PtxKernelArtifact {
        entry_name: "noble_dp4a_int8_dot".to_string(),
        ptx_version: "8.0".to_string(),
        sm_target: "sm_80".to_string(),
        verification_tier: VerificationTier::T3AccelIr,
        residual_assumptions: vec![ResidualAssumption::GpuDriverAndPtxJit],
        execution_admitted: false,
        ptx_blake3: blake3::hash(ptx.as_bytes()).to_hex().to_string(),
        ptx_source: ptx,
    };
    validate_ptx80_module(&artifact)?;
    Ok(artifact)
}

/// Structural validator for PTX 8.0 `T3_ACCEL_IR` artifacts (fail-closed).
pub fn validate_ptx80_module(artifact: &PtxKernelArtifact) -> Result<(), TensorKernelError> {
    if artifact.verification_tier != VerificationTier::T3AccelIr {
        return Err(TensorKernelError::PtxValidation(format!(
            "PTX artifact MUST declare T3_ACCEL_IR, found {:?}",
            artifact.verification_tier
        )));
    }
    if artifact.execution_admitted {
        return Err(TensorKernelError::PtxValidation(
            "untrusted PTX artifact MUST NOT set execution_admitted = true".into(),
        ));
    }
    if !artifact
        .residual_assumptions
        .contains(&ResidualAssumption::GpuDriverAndPtxJit)
    {
        return Err(TensorKernelError::PtxValidation(
            "PTX artifact missing ResidualAssumption::GpuDriverAndPtxJit disclosure".into(),
        ));
    }
    let src = &artifact.ptx_source;
    for required in [
        ".version 8.0",
        ".target sm_",
        ".address_size 64",
        ".visible .entry ",
        "dp4a.s32.s32",
        "shfl.sync.down.b32",
        "ret;",
    ] {
        if !src.contains(required) {
            return Err(TensorKernelError::PtxValidation(format!(
                "missing required PTX 8.0 directive/opcode `{required}`"
            )));
        }
    }
    let mut brace_depth: i32 = 0;
    let mut saw_open_brace = false;
    for ch in src.chars() {
        match ch {
            '{' => {
                saw_open_brace = true;
                brace_depth += 1;
            }
            '}' => {
                brace_depth -= 1;
                if brace_depth < 0 {
                    return Err(TensorKernelError::PtxValidation(
                        "unbalanced closing brace in PTX module".into(),
                    ));
                }
            }
            _ => {}
        }
    }
    if !saw_open_brace || brace_depth != 0 {
        return Err(TensorKernelError::PtxValidation(format!(
            "unbalanced braces in PTX module (final depth={brace_depth})"
        )));
    }
    // Verify every branch target label exists in the module.
    let mut defined_labels: BTreeSet<&str> = BTreeSet::new();
    let mut used_labels: Vec<&str> = Vec::new();
    for line in src.lines() {
        let trimmed = line.trim();
        if let Some(lbl) = trimmed.strip_suffix(':') {
            if lbl.starts_with('$') {
                defined_labels.insert(lbl);
            }
        } else if let Some(pos) = trimmed.find("bra ") {
            let after = trimmed[pos + 4..].trim().trim_end_matches(';');
            if after.starts_with('$') {
                used_labels.push(after);
            }
        }
    }
    for target in used_labels {
        if !defined_labels.contains(target) {
            return Err(TensorKernelError::PtxValidation(format!(
                "undefined PTX branch target `{target}`"
            )));
        }
    }
    let recomputed = blake3::hash(src.as_bytes()).to_hex().to_string();
    if artifact.ptx_blake3 != recomputed {
        return Err(TensorKernelError::PtxValidation(
            "PTX BLAKE3 digest mismatch".into(),
        ));
    }
    Ok(())
}

// ============================================================================
// Backend 3B: Binary SPIR-V 1.5 Module Emitter & Structural Validator (`T3_ACCEL_IR`)
// ============================================================================

// SPIR-V 1.5 Opcode constants (Khronos SPIR-V Unified Spec)
const SPV_OP_CAPABILITY: u16 = 17;
const SPV_OP_MEMORY_MODEL: u16 = 14;
const SPV_OP_ENTRY_POINT: u16 = 15;
const SPV_OP_EXECUTION_MODE: u16 = 16;
const SPV_OP_TYPE_VOID: u16 = 19;
const SPV_OP_TYPE_BOOL: u16 = 20;
const SPV_OP_TYPE_INT: u16 = 21;
const SPV_OP_TYPE_VECTOR: u16 = 23;
const SPV_OP_TYPE_RUNTIME_ARRAY: u16 = 29;
const SPV_OP_TYPE_STRUCT: u16 = 30;
const SPV_OP_TYPE_POINTER: u16 = 32;
const SPV_OP_TYPE_FUNCTION: u16 = 33;
const SPV_OP_CONSTANT: u16 = 43;
const SPV_OP_FUNCTION: u16 = 54;
const SPV_OP_FUNCTION_END: u16 = 56;
const SPV_OP_VARIABLE: u16 = 59;
const SPV_OP_LOAD: u16 = 61;
const SPV_OP_STORE: u16 = 62;
const SPV_OP_ACCESS_CHAIN: u16 = 65;
const SPV_OP_DECORATE: u16 = 71;
const SPV_OP_MEMBER_DECORATE: u16 = 72;
const SPV_OP_IADD: u16 = 128;
const SPV_OP_IMUL: u16 = 132;
const SPV_OP_ULESS_THAN: u16 = 176;
const SPV_OP_PHI: u16 = 245;
const SPV_OP_LOOP_MERGE: u16 = 246;
const SPV_OP_LABEL: u16 = 248;
const SPV_OP_BRANCH: u16 = 249;
const SPV_OP_BRANCH_CONDITIONAL: u16 = 250;
const SPV_OP_RETURN: u16 = 253;

/// Closed typed SPIR-V 1.5 instruction enum (ZERO raw unvalidated word blobs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpirvInst {
    OpCapability {
        capability: u32,
    },
    OpMemoryModel {
        addressing: u32,
        memory: u32,
    },
    OpEntryPoint {
        exec_model: u32,
        entry_id: u32,
        name: String,
        interface_ids: Vec<u32>,
    },
    OpExecutionMode {
        entry_id: u32,
        mode: u32,
        literals: Vec<u32>,
    },
    OpDecorate {
        target: u32,
        decoration: u32,
        literals: Vec<u32>,
    },
    OpMemberDecorate {
        struct_type: u32,
        member: u32,
        decoration: u32,
        literals: Vec<u32>,
    },
    OpTypeVoid {
        result_id: u32,
    },
    OpTypeBool {
        result_id: u32,
    },
    OpTypeInt {
        result_id: u32,
        width: u32,
        signedness: u32,
    },
    OpTypeVector {
        result_id: u32,
        component_type: u32,
        count: u32,
    },
    OpTypeRuntimeArray {
        result_id: u32,
        element_type: u32,
    },
    OpTypeStruct {
        result_id: u32,
        member_types: Vec<u32>,
    },
    OpTypePointer {
        result_id: u32,
        storage_class: u32,
        pointee_type: u32,
    },
    OpTypeFunction {
        result_id: u32,
        return_type: u32,
        param_types: Vec<u32>,
    },
    OpConstantU32 {
        result_type: u32,
        result_id: u32,
        value: u32,
    },
    OpConstantI64 {
        result_type: u32,
        result_id: u32,
        value: i64,
    },
    OpVariable {
        result_type: u32,
        result_id: u32,
        storage_class: u32,
    },
    OpFunction {
        result_type: u32,
        result_id: u32,
        control: u32,
        fn_type: u32,
    },
    OpLabel {
        result_id: u32,
    },
    OpBranch {
        target_label: u32,
    },
    OpLoopMerge {
        merge_block: u32,
        continue_target: u32,
        loop_control: u32,
    },
    OpPhi {
        result_type: u32,
        result_id: u32,
        pairs: Vec<(u32, u32)>,
    },
    OpULessThan {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpBranchConditional {
        condition: u32,
        true_label: u32,
        false_label: u32,
    },
    OpAccessChain {
        result_type: u32,
        result_id: u32,
        base: u32,
        indexes: Vec<u32>,
    },
    OpLoad {
        result_type: u32,
        result_id: u32,
        pointer: u32,
    },
    OpIMul {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpIAdd {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpStore {
        pointer: u32,
        object: u32,
    },
    OpReturn,
    OpFunctionEnd,
}

pub(crate) fn push_spv_inst(out: &mut Vec<u32>, opcode: u16, operands: &[u32]) {
    let word_count = (1 + operands.len()) as u32;
    out.push((word_count << 16) | u32::from(opcode));
    out.extend_from_slice(operands);
}

pub(crate) fn push_spv_phi(
    out: &mut Vec<u32>,
    opcode: u16,
    result_type: u32,
    result_id: u32,
    pairs: &[(u32, u32)],
) {
    let mut ops = Vec::with_capacity(2 + pairs.len() * 2);
    ops.push(result_type);
    ops.push(result_id);
    for &(val, blk) in pairs {
        ops.push(val);
        ops.push(blk);
    }
    push_spv_inst(out, opcode, &ops);
}

pub(crate) fn push_spv_access_chain(
    out: &mut Vec<u32>,
    opcode: u16,
    result_type: u32,
    result_id: u32,
    base: u32,
    indexes: &[u32],
) {
    let mut ops = Vec::with_capacity(3 + indexes.len());
    ops.push(result_type);
    ops.push(result_id);
    ops.push(base);
    ops.extend_from_slice(indexes);
    push_spv_inst(out, opcode, &ops);
}

fn encode_spv_string_words(s: &str) -> Vec<u32> {
    let mut bytes = s.as_bytes().to_vec();
    bytes.push(0); // NUL terminator
    while bytes.len() % 4 != 0 {
        bytes.push(0);
    }
    bytes
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect()
}

impl SpirvInst {
    fn encode_words(&self, out: &mut Vec<u32>) {
        match self {
            Self::OpCapability { capability } => {
                push_spv_inst(out, SPV_OP_CAPABILITY, &[*capability]);
            }
            Self::OpMemoryModel { addressing, memory } => {
                push_spv_inst(out, SPV_OP_MEMORY_MODEL, &[*addressing, *memory]);
            }
            Self::OpEntryPoint {
                exec_model,
                entry_id,
                name,
                interface_ids,
            } => {
                let mut ops = vec![*exec_model, *entry_id];
                ops.extend(encode_spv_string_words(name));
                ops.extend_from_slice(interface_ids);
                push_spv_inst(out, SPV_OP_ENTRY_POINT, &ops);
            }
            Self::OpExecutionMode {
                entry_id,
                mode,
                literals,
            } => {
                let mut ops = vec![*entry_id, *mode];
                ops.extend_from_slice(literals);
                push_spv_inst(out, SPV_OP_EXECUTION_MODE, &ops);
            }
            Self::OpDecorate {
                target,
                decoration,
                literals,
            } => {
                let mut ops = vec![*target, *decoration];
                ops.extend_from_slice(literals);
                push_spv_inst(out, SPV_OP_DECORATE, &ops);
            }
            Self::OpMemberDecorate {
                struct_type,
                member,
                decoration,
                literals,
            } => {
                let mut ops = vec![*struct_type, *member, *decoration];
                ops.extend_from_slice(literals);
                push_spv_inst(out, SPV_OP_MEMBER_DECORATE, &ops);
            }
            Self::OpTypeVoid { result_id } => push_spv_inst(out, SPV_OP_TYPE_VOID, &[*result_id]),
            Self::OpTypeBool { result_id } => push_spv_inst(out, SPV_OP_TYPE_BOOL, &[*result_id]),
            Self::OpTypeInt {
                result_id,
                width,
                signedness,
            } => push_spv_inst(out, SPV_OP_TYPE_INT, &[*result_id, *width, *signedness]),
            Self::OpTypeVector {
                result_id,
                component_type,
                count,
            } => push_spv_inst(
                out,
                SPV_OP_TYPE_VECTOR,
                &[*result_id, *component_type, *count],
            ),
            Self::OpTypeRuntimeArray {
                result_id,
                element_type,
            } => push_spv_inst(out, SPV_OP_TYPE_RUNTIME_ARRAY, &[*result_id, *element_type]),
            Self::OpTypeStruct {
                result_id,
                member_types,
            } => {
                let mut ops = vec![*result_id];
                ops.extend_from_slice(member_types);
                push_spv_inst(out, SPV_OP_TYPE_STRUCT, &ops);
            }
            Self::OpTypePointer {
                result_id,
                storage_class,
                pointee_type,
            } => push_spv_inst(
                out,
                SPV_OP_TYPE_POINTER,
                &[*result_id, *storage_class, *pointee_type],
            ),
            Self::OpTypeFunction {
                result_id,
                return_type,
                param_types,
            } => {
                let mut ops = vec![*result_id, *return_type];
                ops.extend_from_slice(param_types);
                push_spv_inst(out, SPV_OP_TYPE_FUNCTION, &ops);
            }
            Self::OpConstantU32 {
                result_type,
                result_id,
                value,
            } => push_spv_inst(out, SPV_OP_CONSTANT, &[*result_type, *result_id, *value]),
            Self::OpConstantI64 {
                result_type,
                result_id,
                value,
            } => {
                let bits = *value as u64;
                push_spv_inst(
                    out,
                    SPV_OP_CONSTANT,
                    &[*result_type, *result_id, bits as u32, (bits >> 32) as u32],
                );
            }
            Self::OpVariable {
                result_type,
                result_id,
                storage_class,
            } => push_spv_inst(
                out,
                SPV_OP_VARIABLE,
                &[*result_type, *result_id, *storage_class],
            ),
            Self::OpFunction {
                result_type,
                result_id,
                control,
                fn_type,
            } => push_spv_inst(
                out,
                SPV_OP_FUNCTION,
                &[*result_type, *result_id, *control, *fn_type],
            ),
            Self::OpLabel { result_id } => push_spv_inst(out, SPV_OP_LABEL, &[*result_id]),
            Self::OpBranch { target_label } => push_spv_inst(out, SPV_OP_BRANCH, &[*target_label]),
            Self::OpLoopMerge {
                merge_block,
                continue_target,
                loop_control,
            } => push_spv_inst(
                out,
                SPV_OP_LOOP_MERGE,
                &[*merge_block, *continue_target, *loop_control],
            ),
            Self::OpPhi {
                result_type,
                result_id,
                pairs,
            } => push_spv_phi(out, SPV_OP_PHI, *result_type, *result_id, pairs),
            Self::OpULessThan {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_inst(
                out,
                SPV_OP_ULESS_THAN,
                &[*result_type, *result_id, *lhs, *rhs],
            ),
            Self::OpBranchConditional {
                condition,
                true_label,
                false_label,
            } => push_spv_inst(
                out,
                SPV_OP_BRANCH_CONDITIONAL,
                &[*condition, *true_label, *false_label],
            ),
            Self::OpAccessChain {
                result_type,
                result_id,
                base,
                indexes,
            } => push_spv_access_chain(
                out,
                SPV_OP_ACCESS_CHAIN,
                *result_type,
                *result_id,
                *base,
                indexes,
            ),
            Self::OpLoad {
                result_type,
                result_id,
                pointer,
            } => push_spv_inst(out, SPV_OP_LOAD, &[*result_type, *result_id, *pointer]),
            Self::OpIMul {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_inst(out, SPV_OP_IMUL, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpIAdd {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_inst(out, SPV_OP_IADD, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpStore { pointer, object } => {
                push_spv_inst(out, SPV_OP_STORE, &[*pointer, *object]);
            }
            Self::OpReturn => push_spv_inst(out, SPV_OP_RETURN, &[]),
            Self::OpFunctionEnd => push_spv_inst(out, SPV_OP_FUNCTION_END, &[]),
        }
    }
}

/// Emitted binary SPIR-V 1.5 dot-product compute module (`T3_ACCEL_IR`, serialize-only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SpirvModuleArtifact {
    pub entry_name: String,
    pub spirv_version_word: u32,
    pub id_bound: u32,
    pub verification_tier: VerificationTier,
    pub residual_assumptions: Vec<ResidualAssumption>,
    pub execution_admitted: bool,
    pub binary_bytes: Vec<u8>,
    pub word_count: usize,
    pub instruction_count: usize,
    pub spirv_blake3: String,
}

/// Structural summary returned by [`validate_spirv15_binary`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SpirvValidationReport {
    pub magic: u32,
    pub version_word: u32,
    pub id_bound: u32,
    pub instruction_count: usize,
    pub defined_ids: usize,
    pub has_entry_point: bool,
    pub has_loop_merge: bool,
    pub has_dot_mac_ops: bool,
}

/// Emit a valid binary SPIR-V 1.5 compute shader module (`0x07230203` magic, header +
/// `OpEntryPoint GLCompute` + structured dot-product loop using `OpLoopMerge`, `OpPhi`,
/// `OpIMul`, `OpIAdd`, `OpStore`, `OpReturn`, `OpFunctionEnd`).
///
/// Honestly tagged [`VerificationTier::T3AccelIr`] with
/// [`ResidualAssumption::VulkanSpirvDriverCompiler`].
pub fn emit_spirv15_int8_dot_module() -> Result<SpirvModuleArtifact, TensorKernelError> {
    // Stable dense SSA ID allocation (1..42, bound = 43)
    const ID_VOID: u32 = 1;
    const ID_FN_TYPE: u32 = 2;
    const ID_MAIN: u32 = 3;
    const ID_BOOL: u32 = 4;
    const ID_U32: u32 = 5;
    const ID_I64: u32 = 6;
    const ID_VEC3_U32: u32 = 7;
    const ID_PTR_INPUT_VEC3: u32 = 8;
    const ID_VAR_GL_GID: u32 = 9;
    const ID_ARR_I64: u32 = 10;
    const ID_STRUCT_BUF: u32 = 11;
    const ID_PTR_SB_STRUCT: u32 = 12;
    const ID_PTR_SB_I64: u32 = 13;
    const ID_STRUCT_PARAMS: u32 = 14;
    const ID_PTR_SB_PARAMS: u32 = 15;
    const ID_PTR_SB_U32: u32 = 16;
    const ID_VAR_A: u32 = 17;
    const ID_VAR_B: u32 = 18;
    const ID_VAR_OUT: u32 = 19;
    const ID_VAR_PARAMS: u32 = 20;
    const ID_CONST_U32_0: u32 = 21;
    const ID_CONST_U32_1: u32 = 22;
    const ID_CONST_I64_0: u32 = 23;
    const ID_LBL_ENTRY: u32 = 24;
    const ID_PTR_LEN: u32 = 25;
    const ID_LEN: u32 = 26;
    const ID_LBL_HDR: u32 = 27;
    const ID_PHI_IDX: u32 = 28;
    const ID_PHI_ACC: u32 = 29;
    const ID_CMP: u32 = 30;
    const ID_LBL_BODY: u32 = 31;
    const ID_PTR_A_I: u32 = 32;
    const ID_VAL_A: u32 = 33;
    const ID_PTR_B_I: u32 = 34;
    const ID_VAL_B: u32 = 35;
    const ID_PROD: u32 = 36;
    const ID_ACC_NEXT: u32 = 37;
    const ID_LBL_CONT: u32 = 38;
    const ID_IDX_NEXT: u32 = 39;
    const ID_LBL_MERGE: u32 = 40;
    const ID_PTR_OUT_0: u32 = 41;
    const ID_BOUND: u32 = 42;

    // SPIR-V constants
    const CAP_SHADER: u32 = 1;
    const CAP_INT64: u32 = 11;
    const ADDR_LOGICAL: u32 = 0;
    const MEM_GLSL450: u32 = 1;
    const EXEC_GLCOMPUTE: u32 = 5;
    const MODE_LOCAL_SIZE: u32 = 17;
    const SC_INPUT: u32 = 1;
    const SC_STORAGE_BUFFER: u32 = 12;
    const DEC_BLOCK: u32 = 2;
    const DEC_ARRAY_STRIDE: u32 = 6;
    const DEC_BUILTIN: u32 = 11;
    const DEC_BINDING: u32 = 33;
    const DEC_DESC_SET: u32 = 34;
    const DEC_OFFSET: u32 = 35;
    const BUILTIN_GLOBAL_INVOCATION_ID: u32 = 28;

    let insts = vec![
        // Section 1: Capabilities
        SpirvInst::OpCapability {
            capability: CAP_SHADER,
        },
        SpirvInst::OpCapability {
            capability: CAP_INT64,
        },
        // Section 2: MemoryModel
        SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_GLSL450,
        },
        // Section 3: EntryPoint
        SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: ID_MAIN,
            name: "noble_int8_dot".to_string(),
            interface_ids: vec![ID_VAR_GL_GID, ID_VAR_A, ID_VAR_B, ID_VAR_OUT, ID_VAR_PARAMS],
        },
        // Section 4: ExecutionMode
        SpirvInst::OpExecutionMode {
            entry_id: ID_MAIN,
            mode: MODE_LOCAL_SIZE,
            literals: vec![64, 1, 1],
        },
        // Section 5: Annotations / Decorations
        SpirvInst::OpDecorate {
            target: ID_VAR_GL_GID,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_GLOBAL_INVOCATION_ID],
        },
        SpirvInst::OpDecorate {
            target: ID_ARR_I64,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![8],
        },
        SpirvInst::OpDecorate {
            target: ID_STRUCT_BUF,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        SpirvInst::OpMemberDecorate {
            struct_type: ID_STRUCT_BUF,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        SpirvInst::OpDecorate {
            target: ID_STRUCT_PARAMS,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        SpirvInst::OpMemberDecorate {
            struct_type: ID_STRUCT_PARAMS,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        SpirvInst::OpDecorate {
            target: ID_VAR_A,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        SpirvInst::OpDecorate {
            target: ID_VAR_A,
            decoration: DEC_BINDING,
            literals: vec![0],
        },
        SpirvInst::OpDecorate {
            target: ID_VAR_B,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        SpirvInst::OpDecorate {
            target: ID_VAR_B,
            decoration: DEC_BINDING,
            literals: vec![1],
        },
        SpirvInst::OpDecorate {
            target: ID_VAR_OUT,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        SpirvInst::OpDecorate {
            target: ID_VAR_OUT,
            decoration: DEC_BINDING,
            literals: vec![2],
        },
        SpirvInst::OpDecorate {
            target: ID_VAR_PARAMS,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        SpirvInst::OpDecorate {
            target: ID_VAR_PARAMS,
            decoration: DEC_BINDING,
            literals: vec![3],
        },
        // Section 6: Types, Constants, Global Variables
        SpirvInst::OpTypeVoid { result_id: ID_VOID },
        SpirvInst::OpTypeFunction {
            result_id: ID_FN_TYPE,
            return_type: ID_VOID,
            param_types: vec![],
        },
        SpirvInst::OpTypeBool { result_id: ID_BOOL },
        SpirvInst::OpTypeInt {
            result_id: ID_U32,
            width: 32,
            signedness: 0,
        },
        SpirvInst::OpTypeInt {
            result_id: ID_I64,
            width: 64,
            signedness: 1,
        },
        SpirvInst::OpTypeVector {
            result_id: ID_VEC3_U32,
            component_type: ID_U32,
            count: 3,
        },
        SpirvInst::OpTypePointer {
            result_id: ID_PTR_INPUT_VEC3,
            storage_class: SC_INPUT,
            pointee_type: ID_VEC3_U32,
        },
        SpirvInst::OpVariable {
            result_type: ID_PTR_INPUT_VEC3,
            result_id: ID_VAR_GL_GID,
            storage_class: SC_INPUT,
        },
        SpirvInst::OpTypeRuntimeArray {
            result_id: ID_ARR_I64,
            element_type: ID_I64,
        },
        SpirvInst::OpTypeStruct {
            result_id: ID_STRUCT_BUF,
            member_types: vec![ID_ARR_I64],
        },
        SpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_STRUCT,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_STRUCT_BUF,
        },
        SpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_I64,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_I64,
        },
        SpirvInst::OpTypeStruct {
            result_id: ID_STRUCT_PARAMS,
            member_types: vec![ID_U32],
        },
        SpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_PARAMS,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_STRUCT_PARAMS,
        },
        SpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_U32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_U32,
        },
        SpirvInst::OpVariable {
            result_type: ID_PTR_SB_STRUCT,
            result_id: ID_VAR_A,
            storage_class: SC_STORAGE_BUFFER,
        },
        SpirvInst::OpVariable {
            result_type: ID_PTR_SB_STRUCT,
            result_id: ID_VAR_B,
            storage_class: SC_STORAGE_BUFFER,
        },
        SpirvInst::OpVariable {
            result_type: ID_PTR_SB_STRUCT,
            result_id: ID_VAR_OUT,
            storage_class: SC_STORAGE_BUFFER,
        },
        SpirvInst::OpVariable {
            result_type: ID_PTR_SB_PARAMS,
            result_id: ID_VAR_PARAMS,
            storage_class: SC_STORAGE_BUFFER,
        },
        SpirvInst::OpConstantU32 {
            result_type: ID_U32,
            result_id: ID_CONST_U32_0,
            value: 0,
        },
        SpirvInst::OpConstantU32 {
            result_type: ID_U32,
            result_id: ID_CONST_U32_1,
            value: 1,
        },
        SpirvInst::OpConstantI64 {
            result_type: ID_I64,
            result_id: ID_CONST_I64_0,
            value: 0,
        },
        // Section 7: Function `noble_int8_dot` with structured dot-product loop
        SpirvInst::OpFunction {
            result_type: ID_VOID,
            result_id: ID_MAIN,
            control: 0,
            fn_type: ID_FN_TYPE,
        },
        SpirvInst::OpLabel {
            result_id: ID_LBL_ENTRY,
        },
        SpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_U32,
            result_id: ID_PTR_LEN,
            base: ID_VAR_PARAMS,
            indexes: vec![ID_CONST_U32_0],
        },
        SpirvInst::OpLoad {
            result_type: ID_U32,
            result_id: ID_LEN,
            pointer: ID_PTR_LEN,
        },
        SpirvInst::OpBranch {
            target_label: ID_LBL_HDR,
        },
        SpirvInst::OpLabel {
            result_id: ID_LBL_HDR,
        },
        SpirvInst::OpPhi {
            result_type: ID_U32,
            result_id: ID_PHI_IDX,
            pairs: vec![(ID_CONST_U32_0, ID_LBL_ENTRY), (ID_IDX_NEXT, ID_LBL_CONT)],
        },
        SpirvInst::OpPhi {
            result_type: ID_I64,
            result_id: ID_PHI_ACC,
            pairs: vec![(ID_CONST_I64_0, ID_LBL_ENTRY), (ID_ACC_NEXT, ID_LBL_CONT)],
        },
        SpirvInst::OpULessThan {
            result_type: ID_BOOL,
            result_id: ID_CMP,
            lhs: ID_PHI_IDX,
            rhs: ID_LEN,
        },
        SpirvInst::OpLoopMerge {
            merge_block: ID_LBL_MERGE,
            continue_target: ID_LBL_CONT,
            loop_control: 0,
        },
        SpirvInst::OpBranchConditional {
            condition: ID_CMP,
            true_label: ID_LBL_BODY,
            false_label: ID_LBL_MERGE,
        },
        SpirvInst::OpLabel {
            result_id: ID_LBL_BODY,
        },
        SpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_I64,
            result_id: ID_PTR_A_I,
            base: ID_VAR_A,
            indexes: vec![ID_CONST_U32_0, ID_PHI_IDX],
        },
        SpirvInst::OpLoad {
            result_type: ID_I64,
            result_id: ID_VAL_A,
            pointer: ID_PTR_A_I,
        },
        SpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_I64,
            result_id: ID_PTR_B_I,
            base: ID_VAR_B,
            indexes: vec![ID_CONST_U32_0, ID_PHI_IDX],
        },
        SpirvInst::OpLoad {
            result_type: ID_I64,
            result_id: ID_VAL_B,
            pointer: ID_PTR_B_I,
        },
        SpirvInst::OpIMul {
            result_type: ID_I64,
            result_id: ID_PROD,
            lhs: ID_VAL_A,
            rhs: ID_VAL_B,
        },
        SpirvInst::OpIAdd {
            result_type: ID_I64,
            result_id: ID_ACC_NEXT,
            lhs: ID_PHI_ACC,
            rhs: ID_PROD,
        },
        SpirvInst::OpBranch {
            target_label: ID_LBL_CONT,
        },
        SpirvInst::OpLabel {
            result_id: ID_LBL_CONT,
        },
        SpirvInst::OpIAdd {
            result_type: ID_U32,
            result_id: ID_IDX_NEXT,
            lhs: ID_PHI_IDX,
            rhs: ID_CONST_U32_1,
        },
        SpirvInst::OpBranch {
            target_label: ID_LBL_HDR,
        },
        SpirvInst::OpLabel {
            result_id: ID_LBL_MERGE,
        },
        SpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_I64,
            result_id: ID_PTR_OUT_0,
            base: ID_VAR_OUT,
            indexes: vec![ID_CONST_U32_0, ID_CONST_U32_0],
        },
        SpirvInst::OpStore {
            pointer: ID_PTR_OUT_0,
            object: ID_PHI_ACC,
        },
        SpirvInst::OpReturn,
        SpirvInst::OpFunctionEnd,
    ];

    let mut words = Vec::with_capacity(256);
    // 5-word SPIR-V 1.5 binary header
    words.push(SPIRV_MAGIC_NUMBER);
    words.push(SPIRV_VERSION_1_5);
    words.push(0x0000_4E42); // Generator magic ("NB" = Noble)
    words.push(ID_BOUND);
    words.push(0); // Reserved schema word (must be 0)
    for inst in &insts {
        inst.encode_words(&mut words);
    }

    let binary_bytes = spirv_words_to_le_bytes(&words);
    let report = validate_spirv15_binary(&binary_bytes)?;
    check_spirv_decoded_inst_count(report.instruction_count, insts.len())?;
    Ok(build_spirv15_module_artifact(
        "noble_int8_dot",
        ID_BOUND,
        words.len(),
        insts.len(),
        binary_bytes,
    ))
}

pub(crate) fn spirv_words_to_le_bytes(words: &[u32]) -> Vec<u8> {
    let mut binary_bytes = Vec::with_capacity(words.len() * 4);
    for w in words {
        binary_bytes.extend_from_slice(&w.to_le_bytes());
    }
    binary_bytes
}

pub(crate) fn encode_spirv15_module_bytes<T>(
    generator_magic: u32,
    id_bound: u32,
    insts: &[T],
    words_per_inst_hint: usize,
    mut encode_inst: impl FnMut(&T, &mut Vec<u32>),
) -> (usize, Vec<u8>) {
    let mut words = Vec::with_capacity(5 + insts.len() * words_per_inst_hint);
    words.push(SPIRV_MAGIC_NUMBER);
    words.push(SPIRV_VERSION_1_5);
    words.push(generator_magic);
    words.push(id_bound);
    words.push(0); // schema
    for inst in insts {
        encode_inst(inst, &mut words);
    }
    let word_count = words.len();
    (word_count, spirv_words_to_le_bytes(&words))
}

pub(crate) fn check_spirv_decoded_inst_count(
    decoded: usize,
    emitted: usize,
) -> Result<(), TensorKernelError> {
    if decoded != emitted {
        return Err(TensorKernelError::SpirvValidation(format!(
            "decoded instruction count {decoded} != emitted {emitted}"
        )));
    }
    Ok(())
}

pub(crate) fn build_spirv15_module_artifact(
    entry_name: &str,
    id_bound: u32,
    word_count: usize,
    instruction_count: usize,
    binary_bytes: Vec<u8>,
) -> SpirvModuleArtifact {
    let spirv_blake3 = blake3::hash(&binary_bytes).to_hex().to_string();
    SpirvModuleArtifact {
        entry_name: entry_name.to_string(),
        spirv_version_word: SPIRV_VERSION_1_5,
        id_bound,
        verification_tier: VerificationTier::T3AccelIr,
        residual_assumptions: vec![ResidualAssumption::VulkanSpirvDriverCompiler],
        execution_admitted: false,
        word_count,
        instruction_count,
        binary_bytes,
        spirv_blake3,
    }
}

pub(crate) fn validate_spirv_result_id(
    defined_ids: &mut BTreeSet<u32>,
    res_id: u32,
    id_bound: u32,
    pos: Option<usize>,
) -> Result<(), TensorKernelError> {
    if res_id == 0 || res_id >= id_bound {
        let msg = match pos {
            Some(p) => format!("result ID {res_id} out of bound (1..{id_bound}) at word {p}"),
            None => format!("SSA result ID {res_id} out of bound 1..{id_bound}"),
        };
        return Err(TensorKernelError::SpirvValidation(msg));
    }
    if !defined_ids.insert(res_id) {
        let msg = match pos {
            Some(p) => format!("duplicate SPIR-V SSA result ID {res_id} at word {p}"),
            None => format!("duplicate SSA result ID {res_id}"),
        };
        return Err(TensorKernelError::SpirvValidation(msg));
    }
    Ok(())
}

/// Fail-closed structural decoder and validator for binary SPIR-V 1.5 compute modules.
pub fn validate_spirv15_binary(bytes: &[u8]) -> Result<SpirvValidationReport, TensorKernelError> {
    if bytes.len() < 20 || bytes.len() % 4 != 0 {
        return Err(TensorKernelError::SpirvValidation(format!(
            "invalid SPIR-V byte length {} (must be >= 20 and multiple of 4)",
            bytes.len()
        )));
    }
    let words: Vec<u32> = bytes
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let magic = words[0];
    let version_word = words[1];
    let id_bound = words[3];
    let schema = words[4];
    if magic != SPIRV_MAGIC_NUMBER {
        return Err(TensorKernelError::SpirvValidation(format!(
            "bad SPIR-V magic 0x{magic:08x} (expected 0x{SPIRV_MAGIC_NUMBER:08x})"
        )));
    }
    if version_word != SPIRV_VERSION_1_5 {
        return Err(TensorKernelError::SpirvValidation(format!(
            "bad SPIR-V version 0x{version_word:08x} (expected 1.5 = 0x{SPIRV_VERSION_1_5:08x})"
        )));
    }
    if id_bound == 0 {
        return Err(TensorKernelError::SpirvValidation(
            "SPIR-V header bound must be > 0".into(),
        ));
    }
    if schema != 0 {
        return Err(TensorKernelError::SpirvValidation(format!(
            "SPIR-V header schema word must be 0, got {schema}"
        )));
    }

    let mut pos = 5usize;
    let mut instruction_count = 0usize;
    let mut defined_ids: BTreeSet<u32> = BTreeSet::new();
    let mut section_stage: u8 = 0; // monotonic logical layout stage
    let mut has_capability = false;
    let mut has_memory_model = false;
    let mut has_entry_point = false;
    let mut has_loop_merge = false;
    let mut has_imul = false;
    let mut has_iadd = false;
    let mut in_function = false;
    let mut saw_return = false;

    while pos < words.len() {
        let head = words[pos];
        let wc = (head >> 16) as usize;
        let opcode = (head & 0xFFFF) as u16;
        if wc == 0 || pos + wc > words.len() {
            return Err(TensorKernelError::SpirvValidation(format!(
                "invalid instruction word_count={wc} at word offset {pos} (len={})",
                words.len()
            )));
        }
        let ops = &words[pos + 1..pos + wc];
        instruction_count += 1;

        let next_stage = match opcode {
            SPV_OP_CAPABILITY => {
                has_capability = true;
                1
            }
            SPV_OP_MEMORY_MODEL => {
                has_memory_model = true;
                2
            }
            SPV_OP_ENTRY_POINT => {
                if ops.len() < 3 {
                    return Err(TensorKernelError::SpirvValidation(
                        "OpEntryPoint truncated".into(),
                    ));
                }
                if ops[1] == 0 || ops[1] >= id_bound {
                    return Err(TensorKernelError::SpirvValidation(format!(
                        "OpEntryPoint entry_id {} out of bound {id_bound}",
                        ops[1]
                    )));
                }
                has_entry_point = true;
                3
            }
            SPV_OP_EXECUTION_MODE => 4,
            SPV_OP_DECORATE | SPV_OP_MEMBER_DECORATE => 5,
            SPV_OP_TYPE_VOID
            | SPV_OP_TYPE_BOOL
            | SPV_OP_TYPE_INT
            | SPV_OP_TYPE_VECTOR
            | SPV_OP_TYPE_RUNTIME_ARRAY
            | SPV_OP_TYPE_STRUCT
            | SPV_OP_TYPE_POINTER
            | SPV_OP_TYPE_FUNCTION
            | SPV_OP_CONSTANT
            | SPV_OP_VARIABLE => 6,
            SPV_OP_FUNCTION => {
                if in_function {
                    return Err(TensorKernelError::SpirvValidation(
                        "nested OpFunction not permitted".into(),
                    ));
                }
                in_function = true;
                7
            }
            SPV_OP_FUNCTION_END => {
                if !in_function {
                    return Err(TensorKernelError::SpirvValidation(
                        "OpFunctionEnd outside function".into(),
                    ));
                }
                in_function = false;
                7
            }
            SPV_OP_LOOP_MERGE => {
                has_loop_merge = true;
                7
            }
            SPV_OP_IMUL => {
                has_imul = true;
                7
            }
            SPV_OP_IADD => {
                has_iadd = true;
                7
            }
            SPV_OP_RETURN => {
                saw_return = true;
                7
            }
            SPV_OP_LABEL
            | SPV_OP_BRANCH
            | SPV_OP_BRANCH_CONDITIONAL
            | SPV_OP_PHI
            | SPV_OP_ULESS_THAN
            | SPV_OP_ACCESS_CHAIN
            | SPV_OP_LOAD
            | SPV_OP_STORE => 7,
            other => {
                return Err(TensorKernelError::SpirvValidation(format!(
                    "unexpected SPIR-V opcode {other} at word {pos}"
                )));
            }
        };
        if next_stage < section_stage {
            return Err(TensorKernelError::SpirvValidation(format!(
                "SPIR-V logical layout order violation at word {pos}: stage {next_stage} < {section_stage}"
            )));
        }
        section_stage = next_stage;

        // Track result IDs for defining instructions and enforce 0 < id < id_bound + uniqueness.
        let maybe_result_id = match opcode {
            SPV_OP_TYPE_VOID
            | SPV_OP_TYPE_BOOL
            | SPV_OP_TYPE_INT
            | SPV_OP_TYPE_VECTOR
            | SPV_OP_TYPE_RUNTIME_ARRAY
            | SPV_OP_TYPE_STRUCT
            | SPV_OP_TYPE_POINTER
            | SPV_OP_TYPE_FUNCTION
            | SPV_OP_LABEL => ops.first().copied(),
            SPV_OP_CONSTANT | SPV_OP_VARIABLE | SPV_OP_FUNCTION | SPV_OP_PHI
            | SPV_OP_ULESS_THAN | SPV_OP_ACCESS_CHAIN | SPV_OP_LOAD | SPV_OP_IMUL | SPV_OP_IADD => {
                ops.get(1).copied()
            }
            _ => None,
        };
        if let Some(res_id) = maybe_result_id {
            validate_spirv_result_id(&mut defined_ids, res_id, id_bound, Some(pos))?;
        }

        pos += wc;
    }

    if in_function {
        return Err(TensorKernelError::SpirvValidation(
            "unterminated OpFunction (missing OpFunctionEnd)".into(),
        ));
    }
    if !has_capability || !has_memory_model || !has_entry_point || !saw_return {
        return Err(TensorKernelError::SpirvValidation(
            "SPIR-V module missing mandatory Capability/MemoryModel/EntryPoint/Return".into(),
        ));
    }
    if !has_loop_merge || !has_imul || !has_iadd {
        return Err(TensorKernelError::SpirvValidation(
            "SPIR-V dot-product module missing structured loop or IMul/IAdd ops".into(),
        ));
    }

    Ok(SpirvValidationReport {
        magic,
        version_word,
        id_bound,
        instruction_count,
        defined_ids: defined_ids.len(),
        has_entry_point,
        has_loop_merge,
        has_dot_mac_ops: has_imul && has_iadd,
    })
}
