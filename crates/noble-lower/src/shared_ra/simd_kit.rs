//! Verified-Design x86-64 AVX2 SIMD & Extended Scalar Backend Kit (`r[LOWRA-SIMD-01]`).
//!
//! Strictly untrusted (`#![forbid(unsafe_code)]`, ZERO `#[allow]`, ZERO `HashMap`,
//! ZERO `Deserialize`, `execution_admitted = false`, ZERO Lean emission):
//! - Encodes real x86-64 AVX2 256-bit VEX instructions (`vmovdqu`, `vpaddq`, `vpxor`,
//!   `vpshufb`, `vzeroupper`) plus extended scalar instructions (`bswap64`, `bswap32`,
//!   `rol64`, `imul r64, r64/mem, imm32`, 32-bit ALU) through a closed typed enum
//!   [`SimdKitInst`] with ZERO `Raw(Vec<u8>)` escape hatch and mandatory bidirectional
//!   encode/decode roundtrip verification.
//! - Provides a clean 4-lane independent `u64` loop vectorizer (`detect_vectorizable_u64_loop`,
//!   `compile_mir_avx2_vectorized`) lowering 4×u64 scalar loops into AVX2 256-bit `vpaddq`,
//!   `vpxor`, and `vpshufb` (4×u64 `bswap64`) vector loops with exact scalar epilogue tails
//!   and mandatory `vzeroupper`.

use std::collections::{BTreeMap, BTreeSet};

use noble_isa_lap::x86_typed::{
    decode_one_avx2, AluOp, Avx2TypedInst, BranchRelaxPolicy, CondCode, DispKind, Gpr, LabelId,
    MemWidth, RegAllocInst, ShiftOp, SubWidth, SuperoptTypedInst, TypedAsmProgram, TypedX86Inst,
    X86ExtEncodeError, Ymm,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;
use serde::Serialize;

use super::facts::FactEnvironment;
use super::kit::{PhysReg, RegFileSpec, TargetBackendKit, TargetIsa};
use super::kits::X86_64BackendKit;
use super::liveness::analyze_liveness;
use super::mir::{
    BlockArgEdge, BlockId, MirBinOp, MirEndian, MirFunc, MirInst, MirMemRegion, MirTerminator,
    MirUnaryOp, MirWidth, VReg,
};
use super::parallel_copy::{resolve_parallel_copies, CopyLoc, ParallelMove, ResolvedMove};
use super::regalloc::{allocate_registers, AssignedLoc, RegAllocPolicy, RegAllocResult};
use super::spill::MAX_SHARED_RA_FRAME_BYTES;
use super::superopt::{
    compute_mir_blake3, superoptimize_mir, SuperoptRewriteWitness,
};
use super::SharedRaError;

/// Closed typed x86-64 AVX2 + extended-scalar instruction enum (ZERO `Raw(Vec<u8>)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdKitInst {
    /// Any `Avx2TypedInst` (includes all `SuperoptTypedInst` and all 47 `RegAllocInst` forms:
    /// `vmovdqu`, `vpxor`, `vpshufb`, `vzeroupper`, `bswap32`, `bswap64`, `rol64`, `imul-imm32`,
    /// 32-bit ALU, and System V control flow).
    Avx2(Avx2TypedInst),
    /// 256-bit AVX2 4×u64 packed quadword addition: `vpaddq dst, src1, src2`
    /// (`VEX.256.66.0F.WIG D4 /r`, verified bit-exact against `llvm-mc 21.1.8`).
    Vpaddq { dst: Ymm, src1: Ymm, src2: Ymm },
    /// 64-bit memory-source immediate multiply: `imul dst, [base + disp], imm32`
    /// (`REX.W 0x69 modrm_mem imm32`, verified bit-exact against `llvm-mc 21.1.8`).
    ImulMemImm32 {
        dst: Gpr,
        base: Gpr,
        disp: DispKind,
        imm32: i32,
    },
}

impl SimdKitInst {
    pub const fn base(inst: RegAllocInst) -> Self {
        Self::Avx2(Avx2TypedInst::Superopt(SuperoptTypedInst::Base(inst)))
    }

    pub const fn superopt(inst: SuperoptTypedInst) -> Self {
        Self::Avx2(Avx2TypedInst::Superopt(inst))
    }

    pub const fn vmovdqu_load(dst: Ymm, base: Gpr, disp: DispKind) -> Self {
        Self::superopt(SuperoptTypedInst::VmovdquLoad { dst, base, disp })
    }

    pub const fn vmovdqu_load_idx(dst: Ymm, base: Gpr, idx: Gpr) -> Self {
        Self::superopt(SuperoptTypedInst::VmovdquLoadIdx { dst, base, idx })
    }

    pub const fn vmovdqu_store(base: Gpr, disp: DispKind, src: Ymm) -> Self {
        Self::superopt(SuperoptTypedInst::VmovdquStore { base, disp, src })
    }

    pub const fn vmovdqu_store_idx(base: Gpr, idx: Gpr, src: Ymm) -> Self {
        Self::superopt(SuperoptTypedInst::VmovdquStoreIdx { base, idx, src })
    }

    pub const fn vpxor(dst: Ymm, src1: Ymm, src2: Ymm) -> Self {
        Self::superopt(SuperoptTypedInst::Vpxor { dst, src1, src2 })
    }

    pub const fn vpshufb(dst: Ymm, src1: Ymm, src2: Ymm) -> Self {
        Self::Avx2(Avx2TypedInst::VpshufbYmm { dst, src1, src2 })
    }

    pub const fn vzeroupper() -> Self {
        Self::superopt(SuperoptTypedInst::Vzeroupper)
    }
}

fn encode_vpaddq(out: &mut Vec<u8>, dst: Ymm, src1: Ymm, src2: Ymm) {
    let dst_enc = dst as u8;
    let src1_enc = src1 as u8;
    let src2_enc = src2 as u8;
    let r_inv = if dst_enc >= 8 { 0x00 } else { 0x80 };
    let vvvv = ((!src1_enc) & 0x0F) << 3;
    let l_pp = 0x04 | 0x01; // L=1 (256-bit), pp=01 (0x66)
    let modrm = 0xC0 | ((dst_enc & 7) << 3) | (src2_enc & 7);
    if src2_enc < 8 {
        // 2-byte VEX: C5 [R vvvv L pp] D4 ModRM
        out.push(0xC5);
        out.push(r_inv | vvvv | l_pp);
        out.push(0xD4);
        out.push(modrm);
    } else {
        // 3-byte VEX: C4 [R X=1 B=0 mmmmm=01] [W=0 vvvv L pp] D4 ModRM
        out.push(0xC4);
        out.push(r_inv | 0x40 | 0x01);
        out.push(vvvv | l_pp);
        out.push(0xD4);
        out.push(modrm);
    }
}

fn encode_imul_mem_imm32(
    out: &mut Vec<u8>,
    dst: Gpr,
    base: Gpr,
    disp: DispKind,
    imm32: i32,
) -> Result<(), X86ExtEncodeError> {
    let rex = 0x48 | if dst.is_ext() { 0x04 } else { 0 } | if base.is_ext() { 0x01 } else { 0 };
    out.push(rex);
    out.push(0x69);
    let reg_field = (dst.low3() & 7) << 3;
    let rm_field = base.low3() & 7;
    let needs_sib = rm_field == 4; // rsp / r12
    let needs_disp8_for_zero = rm_field == 5; // rbp / r13 cannot use mod=00 without disp8
    match disp {
        DispKind::Zero if !needs_disp8_for_zero => {
            out.push(reg_field | rm_field);
            if needs_sib {
                out.push(0x24);
            }
        }
        DispKind::Zero => {
            out.push(0x40 | reg_field | rm_field);
            out.push(0x00);
        }
        DispKind::Disp8(d) => {
            out.push(0x40 | reg_field | rm_field);
            if needs_sib {
                out.push(0x24);
            }
            out.push(d as u8);
        }
        DispKind::Disp32(d) => {
            out.push(0x80 | reg_field | rm_field);
            if needs_sib {
                out.push(0x24);
            }
            out.extend_from_slice(&d.to_le_bytes());
        }
    }
    out.extend_from_slice(&imm32.to_le_bytes());
    Ok(())
}

impl TypedX86Inst for SimdKitInst {
    type Error = X86ExtEncodeError;

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Self::Error> {
        match *self {
            Self::Avx2(inst) => inst.encode(out),
            Self::Vpaddq { dst, src1, src2 } => {
                encode_vpaddq(out, dst, src1, src2);
                Ok(())
            }
            Self::ImulMemImm32 {
                dst,
                base,
                disp,
                imm32,
            } => encode_imul_mem_imm32(out, dst, base, disp, imm32),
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

fn try_decode_vpaddq(bytes: &[u8]) -> Option<(SimdKitInst, usize)> {
    if bytes.len() >= 4 && bytes[0] == 0xC5 && bytes[2] == 0xD4 {
        let b1 = bytes[1];
        if (b1 & 0x07) != 0x05 {
            return None;
        }
        let modrm = bytes[3];
        if (modrm & 0xC0) != 0xC0 {
            return None;
        }
        let r_ext = if (b1 & 0x80) == 0 { 8 } else { 0 };
        let src1_enc = (!((b1 >> 3) & 0x0F)) & 0x0F;
        let dst_enc = r_ext | ((modrm >> 3) & 7);
        let src2_enc = modrm & 7;
        let dst = Ymm::from_enc(dst_enc).ok()?;
        let src1 = Ymm::from_enc(src1_enc).ok()?;
        let src2 = Ymm::from_enc(src2_enc).ok()?;
        return Some((SimdKitInst::Vpaddq { dst, src1, src2 }, 4));
    }
    if bytes.len() >= 5 && bytes[0] == 0xC4 && bytes[3] == 0xD4 {
        let b1 = bytes[1];
        let b2 = bytes[2];
        if (b1 & 0x1F) != 0x01 || (b1 & 0x40) == 0 || (b2 & 0x87) != 0x05 {
            return None;
        }
        let modrm = bytes[4];
        if (modrm & 0xC0) != 0xC0 {
            return None;
        }
        let r_ext = if (b1 & 0x80) == 0 { 8 } else { 0 };
        let b_ext = if (b1 & 0x20) == 0 { 8 } else { 0 };
        let src1_enc = (!((b2 >> 3) & 0x0F)) & 0x0F;
        let dst_enc = r_ext | ((modrm >> 3) & 7);
        let src2_enc = b_ext | (modrm & 7);
        let dst = Ymm::from_enc(dst_enc).ok()?;
        let src1 = Ymm::from_enc(src1_enc).ok()?;
        let src2 = Ymm::from_enc(src2_enc).ok()?;
        return Some((SimdKitInst::Vpaddq { dst, src1, src2 }, 5));
    }
    None
}

fn try_decode_imul_mem_imm32(bytes: &[u8]) -> Option<(SimdKitInst, usize)> {
    if bytes.len() < 7 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xFA) != 0x48 || bytes[1] != 0x69 {
        return None;
    }
    let modrm = bytes[2];
    let mod_bits = modrm >> 6;
    if mod_bits == 3 {
        return None; // register-register is handled by SuperoptTypedInst::ImulRRI32
    }
    let dst_enc = (if (rex & 0x04) != 0 { 8 } else { 0 }) | ((modrm >> 3) & 7);
    let base_enc = (if (rex & 0x01) != 0 { 8 } else { 0 }) | (modrm & 7);
    let dst = Gpr::from_enc(dst_enc).ok()?;
    let base = Gpr::from_enc(base_enc).ok()?;
    let mut pos = 3usize;
    if (modrm & 7) == 4 {
        if pos >= bytes.len() || bytes[pos] != 0x24 {
            return None;
        }
        pos += 1;
    }
    let disp = match mod_bits {
        0 => {
            if (modrm & 7) == 5 {
                return None;
            }
            DispKind::Zero
        }
        1 => {
            if pos >= bytes.len() {
                return None;
            }
            let d = bytes[pos] as i8;
            pos += 1;
            if (modrm & 7) == 5 && d == 0 {
                DispKind::Zero
            } else {
                DispKind::Disp8(d)
            }
        }
        2 => {
            if pos + 4 > bytes.len() {
                return None;
            }
            let d = i32::from_le_bytes([bytes[pos], bytes[pos + 1], bytes[pos + 2], bytes[pos + 3]]);
            pos += 4;
            DispKind::Disp32(d)
        }
        _ => return None,
    };
    if pos + 4 > bytes.len() {
        return None;
    }
    let imm32 = i32::from_le_bytes([bytes[pos], bytes[pos + 1], bytes[pos + 2], bytes[pos + 3]]);
    pos += 4;
    Some((
        SimdKitInst::ImulMemImm32 {
            dst,
            base,
            disp,
            imm32,
        },
        pos,
    ))
}

/// Encode a slice of [`SimdKitInst`] into raw x86-64 machine bytes.
pub fn encode_simd_stream(insts: &[SimdKitInst]) -> Result<Vec<u8>, SharedRaError> {
    let mut out = Vec::with_capacity(insts.len() * 6);
    for inst in insts {
        inst.encode(&mut out).map_err(|e| SharedRaError::EncodeFailed {
            isa: TargetIsa::X86_64,
            detail: format!("SimdKitInst encode failed: {e}"),
        })?;
    }
    Ok(out)
}

/// Decode a single [`SimdKitInst`] from the front of `bytes`.
pub fn decode_one_simd(bytes: &[u8]) -> Result<(SimdKitInst, usize), SharedRaError> {
    if bytes.is_empty() {
        return Err(SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::X86_64,
            detail: "empty byte slice for decode_one_simd".to_string(),
        });
    }
    if let Some(res) = try_decode_vpaddq(bytes) {
        return Ok(res);
    }
    if let Some(res) = try_decode_imul_mem_imm32(bytes) {
        return Ok(res);
    }
    let (inst, len) = decode_one_avx2(bytes).map_err(|e| SharedRaError::LapRoundtripFailed {
        isa: TargetIsa::X86_64,
        detail: format!("decode_one_avx2 failed: {e}"),
    })?;
    Ok((SimdKitInst::Avx2(inst), len))
}

/// Decode a complete byte stream of [`SimdKitInst`] instructions.
pub fn decode_simd_stream(bytes: &[u8]) -> Result<Vec<SimdKitInst>, SharedRaError> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos < bytes.len() {
        let (inst, len) = decode_one_simd(&bytes[pos..])?;
        if len == 0 {
            return Err(SharedRaError::LapRoundtripFailed {
                isa: TargetIsa::X86_64,
                detail: format!("zero-length decode at offset {pos}"),
            });
        }
        out.push(inst);
        pos += len;
    }
    Ok(out)
}

/// Verify bit-exact bidirectional encode/decode roundtrip over `bytes`.
pub fn verify_simd_roundtrip(bytes: &[u8]) -> Result<usize, SharedRaError> {
    let decoded = decode_simd_stream(bytes)?;
    let reencoded = encode_simd_stream(&decoded)?;
    if reencoded != bytes {
        return Err(SharedRaError::LapRoundtripFailed {
            isa: TargetIsa::X86_64,
            detail: format!(
                "SimdKit roundtrip mismatch: reencoded {} B != original {} B",
                reencoded.len(),
                bytes.len()
            ),
        });
    }
    Ok(decoded.len())
}

// ============================================================================
// 4-Lane Independent `u64` AVX2 Loop Detection & Vectorized Lowering
// ============================================================================

/// Closed enum of 4-lane `u64` SIMD operations supported by the AVX2 loop vectorizer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum VectorLaneOp {
    /// `dst[i] = a[i].wrapping_add(b[i])` lowered to `vmovdqu` + `vpaddq` + `vmovdqu`.
    AddU64,
    /// `dst[i] = a[i] ^ b[i]` lowered to `vmovdqu` + `vpxor` + `vmovdqu`.
    XorU64,
    /// `dst[i] = a[i].swap_bytes()` lowered to `vmovdqu` + `vpshufb` + `vmovdqu`.
    Bswap64Pshufb,
}

/// Detected 4-lane independent `u64` loop pattern in a `MirFunc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DetectedVectorLoop {
    pub loop_ordinal: usize,
    pub op: VectorLaneOp,
    /// Entry argument index (`0..4`) holding destination pointer.
    pub dst_arg_idx: usize,
    /// Entry argument index (`0..4`) holding first source pointer.
    pub src_a_arg_idx: usize,
    /// Optional entry argument index (`0..4`) holding second source pointer (for binary ops).
    pub src_b_arg_idx: Option<usize>,
    /// Entry argument index (`0..4`) holding element count (`u64` lanes).
    pub count_arg_idx: usize,
}

/// Untrusted AVX2 vectorized machine-code artifact (`execution_admitted: false`, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SimdVectorizedArtifact {
    pub isa: TargetIsa,
    pub abi_name: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub fn_name: String,
    pub pre_mir_blake3: String,
    pub text_bytes: Vec<u8>,
    pub text_blake3: String,
    pub inst_count: usize,
    pub vector_lanes: u8,
    pub op: VectorLaneOp,
    pub simd_roundtrip_verified: bool,
    pub superopt_witness: SuperoptRewriteWitness,
}

/// Detect whether `func` is a single-loop 4-lane independent `u64` array kernel eligible for
/// AVX2 256-bit vectorization (`vpaddq`, `vpxor`, or `vpshufb`-based `bswap64`).
pub fn detect_vectorizable_u64_loop(func: &MirFunc) -> Option<DetectedVectorLoop> {
    if func.loops.len() != 1 || func.arity < 3 || func.arity > 4 {
        return None;
    }
    let lp = &func.loops[0];
    // Single-block body (no inner branches/early breaks) returning `count` or `0` after the loop.
    if lp.body_blocks.len() != 1 || lp.body_entry_block != lp.latch_block {
        return None;
    }
    let arg_idx_of = |v: VReg| -> Option<usize> {
        func.entry_vregs.iter().position(|&ev| ev == v)
    };
    let count_arg_idx = arg_idx_of(lp.count_vreg)?;

    // Check exit block: must contain only Nops/Const(0) and return either `count_vreg` or `0`.
    let exit_blk = &func.blocks[lp.exit_block.index()];
    let valid_exit = match exit_blk.terminator {
        MirTerminator::Return { value } => value == lp.count_vreg,
        _ => false,
    };
    if !valid_exit {
        return None;
    }
    if exit_blk
        .insts
        .iter()
        .any(|i| !matches!(i, MirInst::Nop | MirInst::Const { .. }))
    {
        return None;
    }

    // Collect single-def constants across the function to recognize `off = iter << 3` or `iter * 8`.
    let mut consts: BTreeMap<VReg, u64> = BTreeMap::new();
    let mut def_counts: BTreeMap<VReg, usize> = BTreeMap::new();
    for &v in &func.entry_vregs {
        *def_counts.entry(v).or_insert(0) += 1;
    }
    for blk in &func.blocks {
        for inst in &blk.insts {
            if let Some(d) = inst.def() {
                *def_counts.entry(d).or_insert(0) += 1;
                if let MirInst::Const { imm, .. } = inst {
                    consts.insert(d, *imm);
                }
            }
        }
    }
    let const_of = |v: VReg| -> Option<u64> {
        if def_counts.get(&v).copied().unwrap_or(0) == 1 {
            consts.get(&v).copied()
        } else {
            None
        }
    };

    // Inspect body block instructions (excluding latch `iter = iter + 1`).
    let body_blk = &func.blocks[lp.body_entry_block.index()];
    let mut byte_off_vregs: BTreeSet<VReg> = BTreeSet::new();
    let mut loads: BTreeMap<VReg, (usize, MirEndian)> = BTreeMap::new();
    let mut bin_defs: BTreeMap<VReg, (MirBinOp, VReg, VReg)> = BTreeMap::new();
    let mut unary_defs: BTreeMap<VReg, (MirUnaryOp, VReg)> = BTreeMap::new();
    let mut stores: Vec<(usize, MirEndian, VReg)> = Vec::new();

    for inst in &body_blk.insts {
        match *inst {
            MirInst::Nop | MirInst::Const { .. } => {}
            MirInst::Copy { dst, src } => {
                if byte_off_vregs.contains(&src) {
                    byte_off_vregs.insert(dst);
                }
                if let Some(&l) = loads.get(&src) {
                    loads.insert(dst, l);
                }
            }
            MirInst::BinOp { op, dst, lhs, rhs } => {
                if dst == lp.iter_vreg {
                    // Latch increment `iter = iter + 1`
                    if op == MirBinOp::Add && lhs == lp.iter_vreg && const_of(rhs) == Some(1) {
                        continue;
                    }
                    return None;
                }
                // Check `off = iter << 3` or `off = iter * 8`
                let is_stride8 = (op == MirBinOp::Shl
                    && lhs == lp.iter_vreg
                    && const_of(rhs) == Some(3))
                    || (op == MirBinOp::Mul
                        && ((lhs == lp.iter_vreg && const_of(rhs) == Some(8))
                            || (rhs == lp.iter_vreg && const_of(lhs) == Some(8))));
                if is_stride8 {
                    byte_off_vregs.insert(dst);
                } else {
                    bin_defs.insert(dst, (op, lhs, rhs));
                }
            }
            MirInst::UnaryOp { op, dst, src } => {
                unary_defs.insert(dst, (op, src));
            }
            MirInst::Load {
                region: MirMemRegion::Ram,
                width: MirWidth::U64,
                endian,
                dst,
                base,
                idx,
            } => {
                if !byte_off_vregs.contains(&idx) {
                    return None;
                }
                let base_arg = arg_idx_of(base)?;
                loads.insert(dst, (base_arg, endian));
            }
            MirInst::Store {
                region: MirMemRegion::Ram,
                width: MirWidth::U64,
                endian,
                base,
                idx,
                val,
            } => {
                if !byte_off_vregs.contains(&idx) {
                    return None;
                }
                let base_arg = arg_idx_of(base)?;
                stores.push((base_arg, endian, val));
            }
            MirInst::Load { .. }
            | MirInst::Store { .. }
            | MirInst::BoundsCheck { .. }
            | MirInst::Call { .. } => return None,
        }
    }

    if stores.len() != 1 {
        return None;
    }
    let (dst_arg_idx, store_endian, stored_val) = stores[0];

    // Pattern 1: Binary lane-wise `AddU64` or `XorU64` (little-endian loads & store).
    if store_endian == MirEndian::Little {
        if let Some(&(op, lhs, rhs)) = bin_defs.get(&stored_val) {
            if let (Some(&(a_arg, MirEndian::Little)), Some(&(b_arg, MirEndian::Little))) =
                (loads.get(&lhs), loads.get(&rhs))
            {
                let lane_op = match op {
                    MirBinOp::Add => VectorLaneOp::AddU64,
                    MirBinOp::Bxor => VectorLaneOp::XorU64,
                    _ => return None,
                };
                if dst_arg_idx != count_arg_idx && a_arg != count_arg_idx && b_arg != count_arg_idx
                {
                    return Some(DetectedVectorLoop {
                        loop_ordinal: lp.ordinal,
                        op: lane_op,
                        dst_arg_idx,
                        src_a_arg_idx: a_arg,
                        src_b_arg_idx: Some(b_arg),
                        count_arg_idx,
                    });
                }
            }
        }
    }

    // Pattern 2: 4×u64 byte-swap (`LoadBE -> StoreLE`, `LoadLE -> StoreBE`, or `UnaryOp::Bswap64`).
    if let Some(&(MirUnaryOp::Bswap64, src_v)) = unary_defs.get(&stored_val) {
        if let Some(&(a_arg, MirEndian::Little)) = loads.get(&src_v) {
            if store_endian == MirEndian::Little && dst_arg_idx != count_arg_idx {
                return Some(DetectedVectorLoop {
                    loop_ordinal: lp.ordinal,
                    op: VectorLaneOp::Bswap64Pshufb,
                    dst_arg_idx,
                    src_a_arg_idx: a_arg,
                    src_b_arg_idx: None,
                    count_arg_idx,
                });
            }
        }
    }
    if let Some(&(a_arg, load_endian)) = loads.get(&stored_val) {
        if load_endian != store_endian && dst_arg_idx != count_arg_idx {
            return Some(DetectedVectorLoop {
                loop_ordinal: lp.ordinal,
                op: VectorLaneOp::Bswap64Pshufb,
                dst_arg_idx,
                src_a_arg_idx: a_arg,
                src_b_arg_idx: None,
                count_arg_idx,
            });
        }
    }

    None
}

/// Emit System V AMD64 AVX2 256-bit vectorized code for a [`DetectedVectorLoop`]:
/// - Processes 4×u64 (32 bytes) per vector iteration using `vmovdqu`, `vpaddq`/`vpxor`/`vpshufb`.
/// - Processes remaining `0..3` lanes via an exact scalar epilogue loop.
/// - Emits mandatory `vzeroupper` before `ret` and preserves all System V callee-saved registers!
pub fn emit_vectorized_u64_loop_avx2(
    detected: &DetectedVectorLoop,
) -> Result<(Vec<u8>, usize), SharedRaError> {
    let arg_gprs = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx];
    let dst_in = arg_gprs[detected.dst_arg_idx];
    let src_a_in = arg_gprs[detected.src_a_arg_idx];
    let count_in = arg_gprs[detected.count_arg_idx];

    // Map arguments cleanly into dedicated caller-saved working registers:
    // - `r8`  = dst ptr
    // - `r9`  = src_a ptr
    // - `r10` = src_b ptr (if binary)
    // - `r11` = count (saved for return in `rax`)
    // - `rcx` = byte offset (`i * 8`)
    // - `rax` = vector byte limit (`(count & !3) * 8`) / total byte limit (`count * 8`)
    // Zero callee-saved registers modified!
    let mut asm: TypedAsmProgram<SimdKitInst> = TypedAsmProgram::new();

    // Parallel-copy-safe staging into `r8, r9, r10, r11` (disjoint from `rdi, rsi, rdx, rcx`!).
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::R8,
        src: dst_in,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: src_a_in,
    }));
    if let Some(b_idx) = detected.src_b_arg_idx {
        asm.push(SimdKitInst::base(RegAllocInst::MovRR {
            dst: Gpr::R10,
            src: arg_gprs[b_idx],
        }));
    }
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::R11,
        src: count_in,
    }));

    // For `Bswap64Pshufb`, allocate 32-byte local frame holding the 256-bit lane-reversal mask:
    // Lane 0 (bytes 0..7):  [7,6,5,4,3,2,1,0] -> 0x0001_0203_0405_0607
    // Lane 1 (bytes 8..15): [15,14,13,12,11,10,9,8] -> 0x0809_0a0b_0c0d_0e0f
    // Duplicated across low 128-bit and high 128-bit halves for AVX2 `vpshufb`.
    let uses_stack_mask = detected.op == VectorLaneOp::Bswap64Pshufb;
    if uses_stack_mask {
        asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
            op: AluOp::Sub,
            dst: Gpr::Rsp,
            imm8: 32,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::MovImm64 {
            dst: Gpr::Rax,
            imm: 0x0001_0203_0405_0607,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::MovImm64 {
            dst: Gpr::Rdx,
            imm: 0x0809_0A0B_0C0D_0E0F,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::StoreMemDisp {
            width: MemWidth::U64,
            base: Gpr::Rsp,
            disp: DispKind::Zero,
            src: Gpr::Rax,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::StoreMemDisp {
            width: MemWidth::U64,
            base: Gpr::Rsp,
            disp: DispKind::Disp8(8),
            src: Gpr::Rdx,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::StoreMemDisp {
            width: MemWidth::U64,
            base: Gpr::Rsp,
            disp: DispKind::Disp8(16),
            src: Gpr::Rax,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::StoreMemDisp {
            width: MemWidth::U64,
            base: Gpr::Rsp,
            disp: DispKind::Disp8(24),
            src: Gpr::Rdx,
        }));
        asm.push(SimdKitInst::vmovdqu_load(Ymm::Ymm3, Gpr::Rsp, DispKind::Zero));
    }

    let vec_loop_lbl = asm.new_label();
    let tail_check_lbl = asm.new_label();
    let tail_loop_lbl = asm.new_label();
    let done_lbl = asm.new_label();

    // `rcx = 0` (byte offset), `rdi = (count & !3) << 3` (vector byte limit), `rsi = count << 3` (total byte limit).
    asm.push(SimdKitInst::base(RegAllocInst::XorSelf32 { dst: Gpr::Rcx }));
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rdi,
        src: Gpr::R11,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Band,
        dst: Gpr::Rdi,
        imm8: -4,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shl,
        dst: Gpr::Rdi,
        shamt: 3,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rsi,
        src: Gpr::R11,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shl,
        dst: Gpr::Rsi,
        shamt: 3,
    }));

    // Vector 4×u64 loop: while rcx < rdi (32 bytes / iteration)
    asm.bind_label(vec_loop_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rcx,
        rhs: Gpr::Rdi,
    }));
    asm.jcc(CondCode::Uge, tail_check_lbl);

    match detected.op {
        VectorLaneOp::AddU64 => {
            asm.push(SimdKitInst::vmovdqu_load_idx(Ymm::Ymm0, Gpr::R9, Gpr::Rcx));
            asm.push(SimdKitInst::vmovdqu_load_idx(Ymm::Ymm1, Gpr::R10, Gpr::Rcx));
            asm.push(SimdKitInst::Vpaddq {
                dst: Ymm::Ymm2,
                src1: Ymm::Ymm0,
                src2: Ymm::Ymm1,
            });
            asm.push(SimdKitInst::vmovdqu_store_idx(Gpr::R8, Gpr::Rcx, Ymm::Ymm2));
        }
        VectorLaneOp::XorU64 => {
            asm.push(SimdKitInst::vmovdqu_load_idx(Ymm::Ymm0, Gpr::R9, Gpr::Rcx));
            asm.push(SimdKitInst::vmovdqu_load_idx(Ymm::Ymm1, Gpr::R10, Gpr::Rcx));
            asm.push(SimdKitInst::vpxor(Ymm::Ymm2, Ymm::Ymm0, Ymm::Ymm1));
            asm.push(SimdKitInst::vmovdqu_store_idx(Gpr::R8, Gpr::Rcx, Ymm::Ymm2));
        }
        VectorLaneOp::Bswap64Pshufb => {
            asm.push(SimdKitInst::vmovdqu_load_idx(Ymm::Ymm0, Gpr::R9, Gpr::Rcx));
            asm.push(SimdKitInst::vpshufb(Ymm::Ymm2, Ymm::Ymm0, Ymm::Ymm3));
            asm.push(SimdKitInst::vmovdqu_store_idx(Gpr::R8, Gpr::Rcx, Ymm::Ymm2));
        }
    }
    asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::Rcx,
        imm8: 32,
    }));
    asm.jmp(vec_loop_lbl);

    // Scalar tail loop: while rcx < rsi (8 bytes / iteration)
    asm.bind_label(tail_check_lbl);
    asm.bind_label(tail_loop_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rcx,
        rhs: Gpr::Rsi,
    }));
    asm.jcc(CondCode::Uge, done_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::LoadMemIdx {
        dst: Gpr::Rax,
        base: Gpr::R9,
        idx: Gpr::Rcx,
    }));
    match detected.op {
        VectorLaneOp::AddU64 => {
            asm.push(SimdKitInst::base(RegAllocInst::LoadMemIdx {
                dst: Gpr::Rdx,
                base: Gpr::R10,
                idx: Gpr::Rcx,
            }));
            asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                op: AluOp::Add,
                dst: Gpr::Rax,
                src: Gpr::Rdx,
            }));
        }
        VectorLaneOp::XorU64 => {
            asm.push(SimdKitInst::base(RegAllocInst::LoadMemIdx {
                dst: Gpr::Rdx,
                base: Gpr::R10,
                idx: Gpr::Rcx,
            }));
            asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                op: AluOp::Bxor,
                dst: Gpr::Rax,
                src: Gpr::Rdx,
            }));
        }
        VectorLaneOp::Bswap64Pshufb => {
            asm.push(SimdKitInst::base(RegAllocInst::Bswap64Reg(Gpr::Rax)));
        }
    }
    asm.push(SimdKitInst::base(RegAllocInst::StoreMemIdx {
        base: Gpr::R8,
        idx: Gpr::Rcx,
        src: Gpr::Rax,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::Rcx,
        imm8: 8,
    }));
    asm.jmp(tail_loop_lbl);

    // Epilogue: mandatory `vzeroupper`, restore local stack mask frame, return `count` in `rax`.
    asm.bind_label(done_lbl);
    asm.push(SimdKitInst::vzeroupper());
    if uses_stack_mask {
        asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
            op: AluOp::Add,
            dst: Gpr::Rsp,
            imm8: 32,
        }));
    }
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rax,
        src: Gpr::R11,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::Ret));

    let encoded = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .map_err(|e| SharedRaError::EncodeFailed {
            isa: TargetIsa::X86_64,
            detail: format!("AVX2 vectorized loop encode failed: {e}"),
        })?;
    let inst_count = verify_simd_roundtrip(&encoded.bytes)?;
    Ok((encoded.bytes, inst_count))
}

/// Superoptimize `func` and lower its 4-lane `u64` loop to AVX2 256-bit machine code.
pub fn compile_mir_avx2_vectorized(
    func: &MirFunc,
    facts_env: Option<&FactEnvironment>,
) -> Result<SimdVectorizedArtifact, SharedRaError> {
    let pre_mir_blake3 = compute_mir_blake3(func);
    let (opt_mir, witness) = superoptimize_mir(func, facts_env)?;
    let detected = detect_vectorizable_u64_loop(&opt_mir).ok_or_else(|| {
        SharedRaError::UnsupportedOp {
            op: "avx2_vectorize",
            detail: "MIR function does not match a 4-lane independent u64 vectorizable loop"
                .to_string(),
        }
    })?;
    let (text_bytes, inst_count) = emit_vectorized_u64_loop_avx2(&detected)?;
    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    Ok(SimdVectorizedArtifact {
        isa: TargetIsa::X86_64,
        abi_name: "sysv_amd64_avx2",
        trust_role: "untrusted_compiler_zero_lean_emission",
        execution_admitted: false,
        fn_name: func.name.clone(),
        pre_mir_blake3,
        text_bytes,
        text_blake3,
        inst_count,
        vector_lanes: 4,
        op: detected.op,
        simd_roundtrip_verified: true,
        superopt_witness: witness,
    })
}

// ============================================================================
// Extended Scalar Superopt Backend (`bswap`, `rol`, `imul-imm32`, `neg`)
// ============================================================================

/// Untrusted extended-scalar x86-64 artifact using `SimdKitInst` (`imul-imm32`, `rol64`,
/// `bswap32`/`bswap64`, `neg64`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExtendedScalarArtifact {
    pub isa: TargetIsa,
    pub abi_name: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub fn_name: String,
    pub text_bytes: Vec<u8>,
    pub text_blake3: String,
    pub inst_count: usize,
    pub simd_roundtrip_verified: bool,
    pub superopt_witness: SuperoptRewriteWitness,
}

const EXT_SCRATCH_A: Gpr = Gpr::Rax;
const EXT_SCRATCH_B: Gpr = Gpr::Rcx;
const EXT_SCRATCH_C: Gpr = Gpr::Rdx;

fn ext_gpr_from_phys(r: PhysReg) -> Result<Gpr, SharedRaError> {
    Gpr::from_enc(r.encoding).map_err(|e| SharedRaError::EncodeFailed {
        isa: TargetIsa::X86_64,
        detail: format!("invalid x86-64 GPR encoding {}: {e}", r.encoding),
    })
}

fn ext_emit_mov_imm(asm: &mut TypedAsmProgram<SimdKitInst>, dst: Gpr, imm: u64) {
    if imm == 0 {
        asm.push(SimdKitInst::base(RegAllocInst::XorSelf32 { dst }));
    } else if let Ok(imm32) = u32::try_from(imm) {
        asm.push(SimdKitInst::base(RegAllocInst::MovImm32Z {
            dst,
            imm: imm32,
        }));
    } else if let Ok(simm32) = i32::try_from(imm as i64) {
        asm.push(SimdKitInst::base(RegAllocInst::MovImm32S {
            dst,
            imm: simm32,
        }));
    } else {
        asm.push(SimdKitInst::base(RegAllocInst::MovImm64 { dst, imm }));
    }
}

fn ext_emit_load_loc(
    asm: &mut TypedAsmProgram<SimdKitInst>,
    dst: Gpr,
    loc: AssignedLoc,
) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            let src = ext_gpr_from_phys(p)?;
            if dst != src {
                asm.push(SimdKitInst::base(RegAllocInst::MovRR { dst, src }));
            }
            Ok(())
        }
        AssignedLoc::Spill(off) => {
            let inst = RegAllocInst::load_spill_for_offset(dst, off).map_err(|e| {
                SharedRaError::EncodeFailed {
                    isa: TargetIsa::X86_64,
                    detail: format!("load spill offset {off}: {e}"),
                }
            })?;
            asm.push(SimdKitInst::base(inst));
            Ok(())
        }
        AssignedLoc::Const(val) => {
            ext_emit_mov_imm(asm, dst, val);
            Ok(())
        }
        AssignedLoc::Dead => {
            asm.push(SimdKitInst::base(RegAllocInst::XorSelf32 { dst }));
            Ok(())
        }
    }
}

fn ext_emit_store_loc(
    asm: &mut TypedAsmProgram<SimdKitInst>,
    src: Gpr,
    loc: AssignedLoc,
) -> Result<(), SharedRaError> {
    match loc {
        AssignedLoc::Reg(p) => {
            let dst = ext_gpr_from_phys(p)?;
            if dst != src {
                asm.push(SimdKitInst::base(RegAllocInst::MovRR { dst, src }));
            }
            Ok(())
        }
        AssignedLoc::Spill(off) => {
            let inst = RegAllocInst::store_spill_for_offset(off, src).map_err(|e| {
                SharedRaError::EncodeFailed {
                    isa: TargetIsa::X86_64,
                    detail: format!("store spill offset {off}: {e}"),
                }
            })?;
            asm.push(SimdKitInst::base(inst));
            Ok(())
        }
        AssignedLoc::Const(_) | AssignedLoc::Dead => Ok(()),
    }
}

fn ext_emit_copy_move(
    asm: &mut TypedAsmProgram<SimdKitInst>,
    dst: CopyLoc,
    src: CopyLoc,
) -> Result<(), SharedRaError> {
    if dst == src {
        return Ok(());
    }
    match (dst, src) {
        (CopyLoc::Reg(d), CopyLoc::Reg(s)) => {
            let gd = ext_gpr_from_phys(d)?;
            let gs = ext_gpr_from_phys(s)?;
            if gd != gs {
                asm.push(SimdKitInst::base(RegAllocInst::MovRR { dst: gd, src: gs }));
            }
            Ok(())
        }
        (CopyLoc::Reg(d), CopyLoc::Spill(off)) => {
            ext_emit_load_loc(asm, ext_gpr_from_phys(d)?, AssignedLoc::Spill(off))
        }
        (CopyLoc::Reg(d), CopyLoc::Const(val)) => {
            ext_emit_mov_imm(asm, ext_gpr_from_phys(d)?, val);
            Ok(())
        }
        (CopyLoc::Spill(off), CopyLoc::Reg(s)) => {
            ext_emit_store_loc(asm, ext_gpr_from_phys(s)?, AssignedLoc::Spill(off))
        }
        (CopyLoc::Spill(dst_off), CopyLoc::Spill(src_off)) => {
            ext_emit_load_loc(asm, EXT_SCRATCH_C, AssignedLoc::Spill(src_off))?;
            ext_emit_store_loc(asm, EXT_SCRATCH_C, AssignedLoc::Spill(dst_off))
        }
        (CopyLoc::Spill(dst_off), CopyLoc::Const(val)) => {
            ext_emit_mov_imm(asm, EXT_SCRATCH_C, val);
            ext_emit_store_loc(asm, EXT_SCRATCH_C, AssignedLoc::Spill(dst_off))
        }
        (CopyLoc::Const(_), _) => Err(SharedRaError::ParallelCopyInvalid {
            code: "E_LOWRA_PARCOPY_CONST_DST",
            detail: "cannot emit move into constant location".to_string(),
        }),
    }
}

fn ext_emit_edge_copies(
    asm: &mut TypedAsmProgram<SimdKitInst>,
    func: &MirFunc,
    alloc: &RegAllocResult,
    edge: &BlockArgEdge,
) -> Result<(), SharedRaError> {
    let target_blk = &func.blocks[edge.target.index()];
    if target_blk.params.is_empty() {
        return Ok(());
    }
    let mut moves = Vec::with_capacity(target_blk.params.len());
    for (&param, &arg) in target_blk.params.iter().zip(edge.args.iter()) {
        let dst_loc = alloc.assignments.get(&param).copied().unwrap_or(AssignedLoc::Dead);
        let src_loc = alloc.assignments.get(&arg).copied().unwrap_or(AssignedLoc::Dead);
        let dst = match dst_loc {
            AssignedLoc::Reg(p) => CopyLoc::Reg(p),
            AssignedLoc::Spill(off) => CopyLoc::Spill(off),
            AssignedLoc::Const(_) | AssignedLoc::Dead => continue,
        };
        let src = match src_loc {
            AssignedLoc::Reg(p) => CopyLoc::Reg(p),
            AssignedLoc::Spill(off) => CopyLoc::Spill(off),
            AssignedLoc::Const(c) => CopyLoc::Const(c),
            AssignedLoc::Dead => CopyLoc::Const(0),
        };
        moves.push(ParallelMove { dst, src });
    }
    let resolved = resolve_parallel_copies(&moves, PhysReg::gpr(EXT_SCRATCH_A.enc(), EXT_SCRATCH_A.name()))?;
    for step in resolved {
        match step {
            ResolvedMove::Copy { dst, src } => ext_emit_copy_move(asm, dst, src)?,
        }
    }
    Ok(())
}

fn ext_emit_stack_adjust(
    asm: &mut TypedAsmProgram<SimdKitInst>,
    op: AluOp,
    bytes: usize,
) -> Result<(), SharedRaError> {
    if bytes == 0 {
        return Ok(());
    }
    if let Ok(imm8) = i8::try_from(bytes) {
        asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
            op,
            dst: Gpr::Rsp,
            imm8,
        }));
    } else if let Ok(imm32) = i32::try_from(bytes) {
        asm.push(SimdKitInst::base(RegAllocInst::AluRI32 {
            op,
            dst: Gpr::Rsp,
            imm32,
        }));
    } else {
        return Err(SharedRaError::FrameTooLarge {
            frame_bytes: bytes,
            max_bytes: MAX_SHARED_RA_FRAME_BYTES,
        });
    }
    Ok(())
}

/// Compile a `MirFunc` through `superoptimize_mir` + `shared_ra` + compact x86-64 extended-scalar
/// lowering using native hardware `imul r64, r64, imm32/imm8`, `rol r64, imm8/cl`, `bswap64`/`bswap32`,
/// and `neg r64` (`SimdKitInst`).
pub fn compile_mir_extended_scalar_superopt(
    func: &MirFunc,
    policy: RegAllocPolicy,
    facts_env: Option<&FactEnvironment>,
) -> Result<ExtendedScalarArtifact, SharedRaError> {
    let (opt_mir, witness) = superoptimize_mir(func, facts_env)?;
    let liveness = analyze_liveness(&opt_mir);
    let reg_file: RegFileSpec = X86_64BackendKit.reg_file();
    let alloc = allocate_registers(&opt_mir, &liveness, &reg_file, policy)?;

    let mut asm: TypedAsmProgram<SimdKitInst> = TypedAsmProgram::new();
    let emit_order = opt_mir.reachable_rpo();
    let mut block_labels: BTreeMap<BlockId, LabelId> = BTreeMap::new();
    for &bid in &emit_order {
        block_labels.insert(bid, asm.new_label());
    }
    let epilogue_label = asm.new_label();

    for &p in &alloc.frame.callee_saved_regs {
        asm.push(SimdKitInst::base(RegAllocInst::PushReg(ext_gpr_from_phys(p)?)));
    }
    if alloc.frame.uses_frame_pointer {
        asm.push(SimdKitInst::base(RegAllocInst::PushReg(Gpr::Rbp)));
        asm.push(SimdKitInst::base(RegAllocInst::MovRR {
            dst: Gpr::Rbp,
            src: Gpr::Rsp,
        }));
    }
    ext_emit_stack_adjust(&mut asm, AluOp::Sub, alloc.frame.frame_bytes)?;

    let mut entry_moves = Vec::with_capacity(opt_mir.entry_vregs.len());
    for (idx, &vreg) in opt_mir.entry_vregs.iter().enumerate() {
        let dst_loc = alloc.assignments.get(&vreg).copied().unwrap_or(AssignedLoc::Dead);
        let dst = match dst_loc {
            AssignedLoc::Reg(p) => CopyLoc::Reg(p),
            AssignedLoc::Spill(off) => CopyLoc::Spill(off),
            AssignedLoc::Const(_) | AssignedLoc::Dead => continue,
        };
        entry_moves.push(ParallelMove {
            dst,
            src: CopyLoc::Reg(reg_file.arg_regs[idx]),
        });
    }
    let resolved_entry = resolve_parallel_copies(
        &entry_moves,
        PhysReg::gpr(EXT_SCRATCH_A.enc(), EXT_SCRATCH_A.name()),
    )?;
    for step in resolved_entry {
        match step {
            ResolvedMove::Copy { dst, src } => ext_emit_copy_move(&mut asm, dst, src)?,
        }
    }

    let loc_of = |v: VReg| -> AssignedLoc {
        alloc.assignments.get(&v).copied().unwrap_or(AssignedLoc::Dead)
    };

    for (pos_idx, &bid) in emit_order.iter().enumerate() {
        let blk = &opt_mir.blocks[bid.index()];
        let next_block = emit_order.get(pos_idx + 1).copied();
        asm.bind_label(block_labels[&bid]);

        for inst in &blk.insts {
            match inst {
                MirInst::Nop => {}
                MirInst::Const { dst, imm } => match loc_of(*dst) {
                    AssignedLoc::Reg(p) => ext_emit_mov_imm(&mut asm, ext_gpr_from_phys(p)?, *imm),
                    AssignedLoc::Spill(off) => {
                        ext_emit_mov_imm(&mut asm, EXT_SCRATCH_A, *imm);
                        ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, AssignedLoc::Spill(off))?;
                    }
                    AssignedLoc::Const(_) | AssignedLoc::Dead => {}
                },
                MirInst::Copy { dst, src } => {
                    let sloc = loc_of(*src);
                    match loc_of(*dst) {
                        AssignedLoc::Reg(p) => ext_emit_load_loc(&mut asm, ext_gpr_from_phys(p)?, sloc)?,
                        AssignedLoc::Spill(off) => {
                            ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, sloc)?;
                            ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, AssignedLoc::Spill(off))?;
                        }
                        AssignedLoc::Const(_) | AssignedLoc::Dead => {}
                    }
                }
                MirInst::UnaryOp { op, dst, src } => {
                    let dloc = loc_of(*dst);
                    if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                        continue;
                    }
                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, loc_of(*src))?;
                    match op {
                        MirUnaryOp::Neg => {
                            asm.push(SimdKitInst::superopt(SuperoptTypedInst::Neg64(EXT_SCRATCH_A)));
                        }
                        MirUnaryOp::BitNot => {
                            asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
                                op: AluOp::Bxor,
                                dst: EXT_SCRATCH_A,
                                imm8: -1,
                            }));
                        }
                        MirUnaryOp::Bswap32 => {
                            asm.push(SimdKitInst::base(RegAllocInst::Bswap32Reg(EXT_SCRATCH_A)));
                        }
                        MirUnaryOp::Bswap64 => {
                            asm.push(SimdKitInst::base(RegAllocInst::Bswap64Reg(EXT_SCRATCH_A)));
                        }
                    }
                    ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                }
                MirInst::BinOp { op, dst, lhs, rhs } => {
                    let dloc = loc_of(*dst);
                    if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                        continue;
                    }
                    let lloc = loc_of(*lhs);
                    let rloc = loc_of(*rhs);
                    match op {
                        MirBinOp::Mul => {
                            // Native compact 3-operand `imul dst, src, imm8/imm32` when rhs is const!
                            match (lloc, rloc) {
                                (AssignedLoc::Reg(lp), AssignedLoc::Const(c)) => {
                                    let lreg = ext_gpr_from_phys(lp)?;
                                    if let Ok(i8v) = i8::try_from(c as i64) {
                                        asm.push(SimdKitInst::superopt(SuperoptTypedInst::ImulRRI8 {
                                            dst: EXT_SCRATCH_A,
                                            src: lreg,
                                            imm8: i8v,
                                        }));
                                    } else if let Ok(i32v) = i32::try_from(c as i64) {
                                        asm.push(SimdKitInst::superopt(SuperoptTypedInst::ImulRRI32 {
                                            dst: EXT_SCRATCH_A,
                                            src: lreg,
                                            imm32: i32v,
                                        }));
                                    } else {
                                        ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                                        ext_emit_mov_imm(&mut asm, EXT_SCRATCH_B, c);
                                        asm.push(SimdKitInst::base(RegAllocInst::ImulRR {
                                            dst: EXT_SCRATCH_A,
                                            src: EXT_SCRATCH_B,
                                        }));
                                    }
                                }
                                (_, AssignedLoc::Const(c)) => {
                                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                                    if let Ok(i8v) = i8::try_from(c as i64) {
                                        asm.push(SimdKitInst::superopt(SuperoptTypedInst::ImulRRI8 {
                                            dst: EXT_SCRATCH_A,
                                            src: EXT_SCRATCH_A,
                                            imm8: i8v,
                                        }));
                                    } else if let Ok(i32v) = i32::try_from(c as i64) {
                                        asm.push(SimdKitInst::superopt(SuperoptTypedInst::ImulRRI32 {
                                            dst: EXT_SCRATCH_A,
                                            src: EXT_SCRATCH_A,
                                            imm32: i32v,
                                        }));
                                    } else {
                                        ext_emit_mov_imm(&mut asm, EXT_SCRATCH_B, c);
                                        asm.push(SimdKitInst::base(RegAllocInst::ImulRR {
                                            dst: EXT_SCRATCH_A,
                                            src: EXT_SCRATCH_B,
                                        }));
                                    }
                                }
                                (_, AssignedLoc::Reg(rp)) => {
                                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::ImulRR {
                                        dst: EXT_SCRATCH_A,
                                        src: ext_gpr_from_phys(rp)?,
                                    }));
                                }
                                _ => {
                                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_B, rloc)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::ImulRR {
                                        dst: EXT_SCRATCH_A,
                                        src: EXT_SCRATCH_B,
                                    }));
                                }
                            }
                            ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                        }
                        MirBinOp::Rol => {
                            // Native hardware `rolq $imm8, %rax` or `rolq %cl, %rax`!
                            ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                            match rloc {
                                AssignedLoc::Const(c) => {
                                    let k = (c & 63) as u8;
                                    if k == 1 {
                                        asm.push(SimdKitInst::superopt(SuperoptTypedInst::Rol64One(
                                            EXT_SCRATCH_A,
                                        )));
                                    } else if k != 0 {
                                        asm.push(SimdKitInst::superopt(
                                            SuperoptTypedInst::Rol64Imm8 {
                                                dst: EXT_SCRATCH_A,
                                                shamt: k,
                                            },
                                        ));
                                    }
                                }
                                other => {
                                    ext_emit_load_loc(&mut asm, Gpr::Rcx, other)?;
                                    asm.push(SimdKitInst::superopt(SuperoptTypedInst::Rol64Cl(
                                        EXT_SCRATCH_A,
                                    )));
                                }
                            }
                            ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                        }
                        MirBinOp::Add
                        | MirBinOp::Sub
                        | MirBinOp::Band
                        | MirBinOp::Bor
                        | MirBinOp::Bxor => {
                            let alu = match op {
                                MirBinOp::Add => AluOp::Add,
                                MirBinOp::Sub => AluOp::Sub,
                                MirBinOp::Band => AluOp::Band,
                                MirBinOp::Bor => AluOp::Bor,
                                MirBinOp::Bxor => AluOp::Bxor,
                                _ => unreachable!(),
                            };
                            ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                            match rloc {
                                AssignedLoc::Const(c) => {
                                    if let Ok(i8v) = i8::try_from(c as i64) {
                                        asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
                                            op: alu,
                                            dst: EXT_SCRATCH_A,
                                            imm8: i8v,
                                        }));
                                    } else if let Ok(i32v) = i32::try_from(c as i64) {
                                        asm.push(SimdKitInst::base(RegAllocInst::AluRI32 {
                                            op: alu,
                                            dst: EXT_SCRATCH_A,
                                            imm32: i32v,
                                        }));
                                    } else {
                                        ext_emit_mov_imm(&mut asm, EXT_SCRATCH_B, c);
                                        asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                                            op: alu,
                                            dst: EXT_SCRATCH_A,
                                            src: EXT_SCRATCH_B,
                                        }));
                                    }
                                }
                                AssignedLoc::Reg(rp) => {
                                    asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                                        op: alu,
                                        dst: EXT_SCRATCH_A,
                                        src: ext_gpr_from_phys(rp)?,
                                    }));
                                }
                                other => {
                                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_B, other)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                                        op: alu,
                                        dst: EXT_SCRATCH_A,
                                        src: EXT_SCRATCH_B,
                                    }));
                                }
                            }
                            ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                        }
                        MirBinOp::Shl | MirBinOp::Shr => {
                            let sop = if *op == MirBinOp::Shl {
                                ShiftOp::Shl
                            } else {
                                ShiftOp::Shr
                            };
                            ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                            match rloc {
                                AssignedLoc::Const(c) => {
                                    let shamt = (c & 63) as u8;
                                    if shamt == 1 {
                                        asm.push(SimdKitInst::base(RegAllocInst::ShiftOne {
                                            op: sop,
                                            dst: EXT_SCRATCH_A,
                                        }));
                                    } else if shamt != 0 {
                                        asm.push(SimdKitInst::base(RegAllocInst::ShiftImm8 {
                                            op: sop,
                                            dst: EXT_SCRATCH_A,
                                            shamt,
                                        }));
                                    }
                                }
                                other => {
                                    ext_emit_load_loc(&mut asm, Gpr::Rcx, other)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::ShiftCl {
                                        op: sop,
                                        dst: EXT_SCRATCH_A,
                                    }));
                                }
                            }
                            ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                        }
                        MirBinOp::Eq
                        | MirBinOp::Ne
                        | MirBinOp::Ult
                        | MirBinOp::Ule
                        | MirBinOp::Slt
                        | MirBinOp::Sle => {
                            let cc = match op {
                                MirBinOp::Eq => CondCode::Eq,
                                MirBinOp::Ne => CondCode::Ne,
                                MirBinOp::Ult => CondCode::Ult,
                                MirBinOp::Ule => CondCode::Ule,
                                MirBinOp::Slt => CondCode::Slt,
                                MirBinOp::Sle => CondCode::Sle,
                                _ => unreachable!(),
                            };
                            ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                            ext_emit_load_loc(&mut asm, EXT_SCRATCH_B, rloc)?;
                            asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
                                lhs: EXT_SCRATCH_A,
                                rhs: EXT_SCRATCH_B,
                            }));
                            asm.push(SimdKitInst::base(RegAllocInst::SetccAl(cc)));
                            asm.push(SimdKitInst::base(RegAllocInst::MovzxAl {
                                dst: EXT_SCRATCH_A,
                            }));
                            ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                        }
                        MirBinOp::Udiv | MirBinOp::Urem => {
                            return Err(SharedRaError::UnsupportedOp {
                                op: if *op == MirBinOp::Udiv { "Udiv" } else { "Urem" },
                                detail: "non-power-of-two Udiv/Urem unsupported in leaf SIMD kit"
                                    .to_string(),
                            });
                        }
                    }
                }
                MirInst::Load {
                    region: MirMemRegion::Ram,
                    width,
                    endian,
                    dst,
                    base,
                    idx,
                } => {
                    let dloc = loc_of(*dst);
                    if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                        continue;
                    }
                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, loc_of(*base))?;
                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_B, loc_of(*idx))?;
                    match width {
                        MirWidth::U8 => asm.push(SimdKitInst::base(
                            RegAllocInst::LoadMemIdxSubCompact {
                                width: SubWidth::U8,
                                dst: EXT_SCRATCH_A,
                                base: EXT_SCRATCH_A,
                                idx: EXT_SCRATCH_B,
                            },
                        )),
                        MirWidth::U16 => asm.push(SimdKitInst::base(
                            RegAllocInst::LoadMemIdxSubCompact {
                                width: SubWidth::U16,
                                dst: EXT_SCRATCH_A,
                                base: EXT_SCRATCH_A,
                                idx: EXT_SCRATCH_B,
                            },
                        )),
                        MirWidth::U32 => asm.push(SimdKitInst::base(
                            RegAllocInst::LoadMemIdxSubCompact {
                                width: SubWidth::U32,
                                dst: EXT_SCRATCH_A,
                                base: EXT_SCRATCH_A,
                                idx: EXT_SCRATCH_B,
                            },
                        )),
                        MirWidth::U64 => asm.push(SimdKitInst::base(RegAllocInst::LoadMemIdx {
                            dst: EXT_SCRATCH_A,
                            base: EXT_SCRATCH_A,
                            idx: EXT_SCRATCH_B,
                        })),
                    }
                    if *endian == MirEndian::Big {
                        match width {
                            MirWidth::U8 => {}
                            MirWidth::U16 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap16Reg(EXT_SCRATCH_A)))
                            }
                            MirWidth::U32 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap32Reg(EXT_SCRATCH_A)))
                            }
                            MirWidth::U64 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap64Reg(EXT_SCRATCH_A)))
                            }
                        }
                    }
                    ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                }
                MirInst::Store {
                    region: MirMemRegion::Ram,
                    width,
                    endian,
                    base,
                    idx,
                    val,
                } => {
                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, loc_of(*base))?;
                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_B, loc_of(*idx))?;
                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_C, loc_of(*val))?;
                    if *endian == MirEndian::Big {
                        match width {
                            MirWidth::U8 => {}
                            MirWidth::U16 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap16Reg(EXT_SCRATCH_C)))
                            }
                            MirWidth::U32 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap32Reg(EXT_SCRATCH_C)))
                            }
                            MirWidth::U64 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap64Reg(EXT_SCRATCH_C)))
                            }
                        }
                    }
                    match width {
                        MirWidth::U8 => asm.push(SimdKitInst::base(
                            RegAllocInst::StoreMemIdxSubCompact {
                                width: SubWidth::U8,
                                base: EXT_SCRATCH_A,
                                idx: EXT_SCRATCH_B,
                                src: EXT_SCRATCH_C,
                            },
                        )),
                        MirWidth::U16 => asm.push(SimdKitInst::base(
                            RegAllocInst::StoreMemIdxSubCompact {
                                width: SubWidth::U16,
                                base: EXT_SCRATCH_A,
                                idx: EXT_SCRATCH_B,
                                src: EXT_SCRATCH_C,
                            },
                        )),
                        MirWidth::U32 => asm.push(SimdKitInst::base(
                            RegAllocInst::StoreMemIdxSubCompact {
                                width: SubWidth::U32,
                                base: EXT_SCRATCH_A,
                                idx: EXT_SCRATCH_B,
                                src: EXT_SCRATCH_C,
                            },
                        )),
                        MirWidth::U64 => asm.push(SimdKitInst::base(RegAllocInst::StoreMemIdx {
                            base: EXT_SCRATCH_A,
                            idx: EXT_SCRATCH_B,
                            src: EXT_SCRATCH_C,
                        })),
                    }
                }
                MirInst::BoundsCheck {
                    value,
                    limit,
                    inclusive,
                    site_id: _,
                } => {
                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, loc_of(*value))?;
                    ext_emit_load_loc(&mut asm, EXT_SCRATCH_B, loc_of(*limit))?;
                    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
                        lhs: EXT_SCRATCH_A,
                        rhs: EXT_SCRATCH_B,
                    }));
                    let ok_lbl = asm.new_label();
                    asm.jcc(
                        if *inclusive {
                            CondCode::Ule
                        } else {
                            CondCode::Ult
                        },
                        ok_lbl,
                    );
                    asm.push(SimdKitInst::base(RegAllocInst::Int3));
                    asm.bind_label(ok_lbl);
                }
                MirInst::Load { .. } | MirInst::Store { .. } | MirInst::Call { .. } => {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "MmioOrCall",
                        detail: "extended scalar SIMD kit supports Ram leaf functions".to_string(),
                    });
                }
            }
        }

        match &blk.terminator {
            MirTerminator::Jump(edge) => {
                ext_emit_edge_copies(&mut asm, &opt_mir, &alloc, edge)?;
                if next_block != Some(edge.target) {
                    asm.jmp(block_labels[&edge.target]);
                }
            }
            MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => {
                match loc_of(*cond) {
                    AssignedLoc::Reg(p) => {
                        asm.push(SimdKitInst::base(RegAllocInst::TestSelf(
                            ext_gpr_from_phys(p)?,
                        )));
                    }
                    other => {
                        ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, other)?;
                        asm.push(SimdKitInst::base(RegAllocInst::TestSelf(EXT_SCRATCH_A)));
                    }
                }
                let then_has = !opt_mir.blocks[then_edge.target.index()].params.is_empty();
                let else_has = !opt_mir.blocks[else_edge.target.index()].params.is_empty();
                if !then_has && !else_has {
                    if next_block == Some(then_edge.target) {
                        asm.jcc(CondCode::Eq, block_labels[&else_edge.target]);
                    } else if next_block == Some(else_edge.target) {
                        asm.jcc(CondCode::Ne, block_labels[&then_edge.target]);
                    } else {
                        asm.jcc(CondCode::Ne, block_labels[&then_edge.target]);
                        asm.jmp(block_labels[&else_edge.target]);
                    }
                } else {
                    let else_tramp = asm.new_label();
                    asm.jcc(CondCode::Eq, else_tramp);
                    ext_emit_edge_copies(&mut asm, &opt_mir, &alloc, then_edge)?;
                    asm.jmp(block_labels[&then_edge.target]);
                    asm.bind_label(else_tramp);
                    ext_emit_edge_copies(&mut asm, &opt_mir, &alloc, else_edge)?;
                    if next_block != Some(else_edge.target) {
                        asm.jmp(block_labels[&else_edge.target]);
                    }
                }
            }
            MirTerminator::Return { value } => {
                ext_emit_load_loc(&mut asm, Gpr::Rax, loc_of(*value))?;
                if next_block.is_some() {
                    asm.jmp(epilogue_label);
                }
            }
            MirTerminator::Trap { code: _ } => {
                asm.push(SimdKitInst::base(RegAllocInst::Int3));
            }
        }
    }

    asm.bind_label(epilogue_label);
    ext_emit_stack_adjust(&mut asm, AluOp::Add, alloc.frame.frame_bytes)?;
    if alloc.frame.uses_frame_pointer {
        asm.push(SimdKitInst::base(RegAllocInst::PopReg(Gpr::Rbp)));
    }
    for &p in alloc.frame.callee_saved_regs.iter().rev() {
        asm.push(SimdKitInst::base(RegAllocInst::PopReg(ext_gpr_from_phys(p)?)));
    }
    asm.push(SimdKitInst::base(RegAllocInst::Ret));

    let encoded = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .map_err(|e| SharedRaError::EncodeFailed {
            isa: TargetIsa::X86_64,
            detail: format!("extended scalar encode failed: {e}"),
        })?;
    let inst_count = verify_simd_roundtrip(&encoded.bytes)?;
    let text_blake3 = hash_pcc_text_bytes(&encoded.bytes);
    Ok(ExtendedScalarArtifact {
        isa: TargetIsa::X86_64,
        abi_name: "sysv_amd64_superopt",
        trust_role: "untrusted_compiler_zero_lean_emission",
        execution_admitted: false,
        fn_name: func.name.clone(),
        text_bytes: encoded.bytes,
        text_blake3,
        inst_count,
        simd_roundtrip_verified: true,
        superopt_witness: witness,
    })
}
