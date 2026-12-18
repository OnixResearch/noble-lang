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
    MemWidth, RegAllocInst, ShiftOp, SpillDisp, SubWidth, SuperoptTypedInst, TypedAsmProgram,
    TypedX86Inst, X86ExtEncodeError, Ymm,
};
use noble_ssa::nssa_call_ir::IsaRequirement;
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;
use serde::Serialize;

use super::facts::FactEnvironment;
use super::kit::{LoweredMachineCode, PhysReg, RegFileSpec, TargetBackendKit, TargetIsa};
use super::kits::X86_64BackendKit;
use super::liveness::analyze_liveness;
use super::mir::{
    BlockArgEdge, BlockId, MirBinOp, MirBlock, MirEndian, MirFunc, MirInst, MirLoopMeta,
    MirMemRegion, MirTerminator, MirUnaryOp, MirWidth, RegClass, VReg, MAX_MIR_BLOCKS,
    MAX_MIR_VREGS,
};
use super::parallel_copy::{resolve_parallel_copies, CopyLoc, ParallelMove, ResolvedMove};
use super::regalloc::{allocate_registers, AssignedLoc, RegAllocPolicy, RegAllocResult};
use super::spill::MAX_SHARED_RA_FRAME_BYTES;
use super::superopt::{
    compute_mir_blake3, superoptimize_mir, SuperoptRewriteWitness,
};
use super::{compile_mir_with_kit, SharedRaError};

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

/// Derive exact architectural [`IsaRequirement`] directly from a decoded [`SimdKitInst`] stream
/// (instruction-derived, Inv #18 — never blindly hardcoded).
pub fn derive_simd_kit_required_isa(insts: &[SimdKitInst]) -> IsaRequirement {
    let mut requires_avx2 = false;
    for inst in insts {
        match *inst {
            SimdKitInst::Vpaddq { .. }
            | SimdKitInst::Avx2(Avx2TypedInst::VpshufbYmm { .. })
            | SimdKitInst::Avx2(Avx2TypedInst::Superopt(
                SuperoptTypedInst::VmovdquLoad { .. }
                | SuperoptTypedInst::VmovdquLoadIdx { .. }
                | SuperoptTypedInst::VmovdquStore { .. }
                | SuperoptTypedInst::VmovdquStoreIdx { .. }
                | SuperoptTypedInst::Vpxor { .. }
                | SuperoptTypedInst::Vzeroupper,
            )) => {
                requires_avx2 = true;
            }
            SimdKitInst::ImulMemImm32 { .. } | SimdKitInst::Avx2(_) => {}
        }
    }
    if requires_avx2 {
        IsaRequirement::Avx2YmmXcr0
    } else {
        IsaRequirement::BaselineX86_64
    }
}

/// Decode `bytes` through [`decode_simd_stream`] and derive its exact [`IsaRequirement`].
pub fn derive_simd_bytes_required_isa(bytes: &[u8]) -> Result<IsaRequirement, SharedRaError> {
    let decoded = decode_simd_stream(bytes)?;
    Ok(derive_simd_kit_required_isa(&decoded))
}

/// Return canonical CPUID / XCR0 feature requirement tags for an [`IsaRequirement`].
pub fn cpuid_features_for_isa(isa: IsaRequirement) -> Vec<&'static str> {
    match isa {
        IsaRequirement::BaselineX86_64 => vec!["x86_64_baseline"],
        IsaRequirement::Avx2YmmXcr0 => vec!["avx2", "xcr0_ymm"],
        IsaRequirement::Avx512BwZmmXcr0 => vec!["avx512f", "avx512bw", "xcr0_zmm"],
    }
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
    /// Exact instruction-derived ISA / CPUID requirement (`IsaRequirement::Avx2YmmXcr0` when AVX2 emitted).
    pub required_isa: IsaRequirement,
    /// Explicit CPUID / XCR0 feature tags required before executing `text_bytes`.
    pub cpuid_features: Vec<&'static str>,
    pub simd_roundtrip_verified: bool,
    pub superopt_witness: SuperoptRewriteWitness,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VectorLaneVal {
    Const(u64),
    ByteOff,
    Load { arg_idx: usize, endian: MirEndian },
    BinLane {
        op: VectorLaneOp,
        a_arg: usize,
        b_arg: usize,
    },
    BswapLane { a_arg: usize },
}

/// Detect whether `func` is a single-loop 4-lane independent `u64` array kernel eligible for
/// AVX2 256-bit vectorization (`vpaddq`, `vpxor`, or `vpshufb`-based `bswap64`).
///
/// Strictly validates ALL 4 CFG blocks (`bb0`, `header`, `body`, `exit`), loop control flow,
/// zero pre-loop side effects, exact `Ult(iter, count)` header, unconditional `Jump(header)`
/// back-edge (NO `BreakIf`/`CondBranch`/`Trap`), strict pre-increment `off = iter * 8` ordering,
/// zero mutation of entry args (`count`/`dst`/`src`), and strict `Return(count)` exit!
pub fn detect_vectorizable_u64_loop(func: &MirFunc) -> Option<DetectedVectorLoop> {
    if func.loops.len() != 1
        || func.arity < 3
        || func.arity > 4
        || func.entry_vregs.len() != func.arity
    {
        return None;
    }
    let lp = &func.loops[0];
    // Single-block body (no inner branches/early breaks) with exact 4-block reachable CFG.
    if lp.body_blocks.len() != 1
        || lp.body_entry_block != lp.latch_block
        || !lp.body_blocks.contains(&lp.body_entry_block)
    {
        return None;
    }
    let entry_id = BlockId::ENTRY;
    let hdr_id = lp.header_block;
    let body_id = lp.body_entry_block;
    let exit_id = lp.exit_block;
    if entry_id == hdr_id
        || entry_id == body_id
        || entry_id == exit_id
        || hdr_id == body_id
        || hdr_id == exit_id
        || body_id == exit_id
    {
        return None;
    }
    let entry_blk = func.blocks.get(entry_id.index())?;
    let hdr_blk = func.blocks.get(hdr_id.index())?;
    let body_blk = func.blocks.get(body_id.index())?;
    let exit_blk = func.blocks.get(exit_id.index())?;

    if !entry_blk.params.is_empty()
        || !hdr_blk.params.is_empty()
        || !body_blk.params.is_empty()
        || !exit_blk.params.is_empty()
    {
        return None;
    }
    let reachable: BTreeSet<BlockId> = func.reachable_rpo().into_iter().collect();
    let expected_blocks: BTreeSet<BlockId> = [entry_id, hdr_id, body_id, exit_id]
        .into_iter()
        .collect();
    if reachable != expected_blocks {
        return None;
    }

    let arg_idx_of = |v: VReg| -> Option<usize> {
        func.entry_vregs.iter().position(|&ev| ev == v)
    };
    let entry_set: BTreeSet<VReg> = func.entry_vregs.iter().copied().collect();
    let count_arg_idx = arg_idx_of(lp.count_vreg)?;
    if entry_set.contains(&lp.iter_vreg) {
        return None;
    }

    // 1. Strictly validate `bb0` (entry/preheader):
    //    - Must unconditionally `Jump(header_block)` with empty edge args.
    //    - Only `Nop` or pure `Const` instructions (ZERO Store/Load/BoundsCheck/Call/BinOp/UnaryOp/Copy).
    //    - Zero mutation of entry arguments.
    //    - Final definition of `lp.iter_vreg` in `bb0` MUST be `Const 0`.
    match &entry_blk.terminator {
        MirTerminator::Jump(edge) if edge.target == hdr_id && edge.args.is_empty() => {}
        _ => return None,
    }
    let mut bb0_consts: BTreeMap<VReg, u64> = BTreeMap::new();
    let mut iter_init: Option<u64> = None;
    for inst in &entry_blk.insts {
        match *inst {
            MirInst::Nop => {}
            MirInst::Const { dst, imm } => {
                if entry_set.contains(&dst) {
                    return None;
                }
                if dst == lp.iter_vreg {
                    iter_init = Some(imm);
                } else {
                    bb0_consts.insert(dst, imm);
                }
            }
            MirInst::Copy { .. }
            | MirInst::UnaryOp { .. }
            | MirInst::BinOp { .. }
            | MirInst::Load { .. }
            | MirInst::Store { .. }
            | MirInst::BoundsCheck { .. }
            | MirInst::Call { .. } => return None,
        }
    }
    if iter_init != Some(0) {
        return None;
    }

    // 2. Strictly validate `lp.header_block`:
    //    - Must end with `CondBranch { cond, then_edge: body, else_edge: exit }` (empty args).
    //    - Instructions may ONLY be `Nop`, pure `Const` (not touching entry args or `iter`), or
    //      non-self-overwriting `Ult(iter, count)` computing `cond` with no later overwrite.
    let hdr_cond = match &hdr_blk.terminator {
        MirTerminator::CondBranch {
            cond,
            then_edge,
            else_edge,
        } if then_edge.target == body_id
            && then_edge.args.is_empty()
            && else_edge.target == exit_id
            && else_edge.args.is_empty() =>
        {
            *cond
        }
        _ => return None,
    };
    let mut hdr_written: BTreeSet<VReg> = BTreeSet::new();
    let mut hdr_consts: BTreeMap<VReg, u64> = BTreeMap::new();
    let mut cond_is_exact_ult = false;
    for inst in &hdr_blk.insts {
        match *inst {
            MirInst::Nop => {}
            MirInst::Const { dst, imm } => {
                if dst == lp.iter_vreg || entry_set.contains(&dst) {
                    return None;
                }
                hdr_written.insert(dst);
                hdr_consts.insert(dst, imm);
                if dst == hdr_cond {
                    cond_is_exact_ult = false;
                }
            }
            MirInst::BinOp {
                op: MirBinOp::Ult,
                dst,
                lhs,
                rhs,
            } if dst == hdr_cond
                && lhs == lp.iter_vreg
                && rhs == lp.count_vreg
                && dst != lhs
                && dst != rhs
                && !entry_set.contains(&dst) =>
            {
                hdr_written.insert(dst);
                hdr_consts.remove(&dst);
                cond_is_exact_ult = true;
            }
            MirInst::Copy { .. }
            | MirInst::UnaryOp { .. }
            | MirInst::BinOp { .. }
            | MirInst::Load { .. }
            | MirInst::Store { .. }
            | MirInst::BoundsCheck { .. }
            | MirInst::Call { .. } => return None,
        }
    }
    if !cond_is_exact_ult {
        return None;
    }

    // 3. Strictly validate `exit_blk`:
    //    - Must return `lp.count_vreg` with ZERO redefinition of `lp.count_vreg` and ZERO side effects.
    match exit_blk.terminator {
        MirTerminator::Return { value } if value == lp.count_vreg => {}
        _ => return None,
    }
    for inst in &exit_blk.insts {
        match *inst {
            MirInst::Nop => {}
            MirInst::Const { dst, .. } if dst != lp.count_vreg => {}
            _ => return None,
        }
    }

    // 4. Strictly validate `body_blk`:
    //    - Terminator MUST be exact unconditional back-edge `Jump(header_block)` (NO BreakIf/CondBranch/Trap!).
    //    - Zero in-body mutation of ANY entry argument (`count`, `dst`, `src_a`, `src_b`).
    //    - Strict sequential ordering: `off = iter * 8` (or `iter << 3`) BEFORE `iter = iter + 1`,
    //      all `Load`s BEFORE the single `Store`, and exact `iter = iter + 1` once.
    match &body_blk.terminator {
        MirTerminator::Jump(edge) if edge.target == hdr_id && edge.args.is_empty() => {}
        _ => return None,
    }

    // Any vreg mutated in `body_blk` cannot carry a cross-iteration `bb0` constant value!
    let mut body_written: BTreeSet<VReg> = BTreeSet::new();
    for inst in &body_blk.insts {
        if let Some(d) = inst.def() {
            if entry_set.contains(&d) {
                return None;
            }
            body_written.insert(d);
        }
    }

    let mut lane_vals: BTreeMap<VReg, VectorLaneVal> = BTreeMap::new();
    for (&v, &imm) in &bb0_consts {
        if !hdr_written.contains(&v) && !body_written.contains(&v) {
            lane_vals.insert(v, VectorLaneVal::Const(imm));
        }
    }
    for (&v, &imm) in &hdr_consts {
        if !body_written.contains(&v) {
            lane_vals.insert(v, VectorLaneVal::Const(imm));
        }
    }

    let mut iter_incremented = false;
    let mut matched_store: Option<(VectorLaneOp, usize, usize, Option<usize>)> = None;

    for inst in &body_blk.insts {
        let const_of = |v: VReg, map: &BTreeMap<VReg, VectorLaneVal>| -> Option<u64> {
            match map.get(&v) {
                Some(&VectorLaneVal::Const(c)) => Some(c),
                _ => None,
            }
        };

        match *inst {
            MirInst::Nop => {}
            MirInst::Const { dst, imm } => {
                if dst == lp.iter_vreg || entry_set.contains(&dst) {
                    return None;
                }
                lane_vals.insert(dst, VectorLaneVal::Const(imm));
            }
            MirInst::Copy { dst, src } => {
                if dst == lp.iter_vreg || entry_set.contains(&dst) {
                    return None;
                }
                if let Some(&lv) = lane_vals.get(&src) {
                    lane_vals.insert(dst, lv);
                } else {
                    lane_vals.remove(&dst);
                }
            }
            MirInst::BinOp { op, dst, lhs, rhs } => {
                if entry_set.contains(&dst) {
                    return None;
                }
                if dst == lp.iter_vreg {
                    // Exact single latch increment `iter = iter + 1`.
                    if iter_incremented {
                        return None;
                    }
                    let is_inc1 = op == MirBinOp::Add
                        && ((lhs == lp.iter_vreg && const_of(rhs, &lane_vals) == Some(1))
                            || (rhs == lp.iter_vreg && const_of(lhs, &lane_vals) == Some(1)));
                    if !is_inc1 {
                        return None;
                    }
                    iter_incremented = true;
                    continue;
                }
                // Check `off = iter << 3` or `off = iter * 8` — MUST precede `iter = iter + 1`!
                let is_stride8 = (op == MirBinOp::Shl
                    && lhs == lp.iter_vreg
                    && const_of(rhs, &lane_vals) == Some(3))
                    || (op == MirBinOp::Mul
                        && ((lhs == lp.iter_vreg && const_of(rhs, &lane_vals) == Some(8))
                            || (rhs == lp.iter_vreg && const_of(lhs, &lane_vals) == Some(8))));
                if is_stride8 {
                    if iter_incremented {
                        return None;
                    }
                    lane_vals.insert(dst, VectorLaneVal::ByteOff);
                } else {
                    if lhs == lp.iter_vreg || rhs == lp.iter_vreg {
                        return None;
                    }
                    let next_val = match (op, lane_vals.get(&lhs), lane_vals.get(&rhs)) {
                        (
                            MirBinOp::Add,
                            Some(&VectorLaneVal::Load {
                                arg_idx: a_arg,
                                endian: MirEndian::Little,
                            }),
                            Some(&VectorLaneVal::Load {
                                arg_idx: b_arg,
                                endian: MirEndian::Little,
                            }),
                        ) => Some(VectorLaneVal::BinLane {
                            op: VectorLaneOp::AddU64,
                            a_arg,
                            b_arg,
                        }),
                        (
                            MirBinOp::Bxor,
                            Some(&VectorLaneVal::Load {
                                arg_idx: a_arg,
                                endian: MirEndian::Little,
                            }),
                            Some(&VectorLaneVal::Load {
                                arg_idx: b_arg,
                                endian: MirEndian::Little,
                            }),
                        ) => Some(VectorLaneVal::BinLane {
                            op: VectorLaneOp::XorU64,
                            a_arg,
                            b_arg,
                        }),
                        _ => None,
                    };
                    if let Some(lv) = next_val {
                        lane_vals.insert(dst, lv);
                    } else {
                        lane_vals.remove(&dst);
                    }
                }
            }
            MirInst::UnaryOp { op, dst, src } => {
                if dst == lp.iter_vreg || entry_set.contains(&dst) {
                    return None;
                }
                let next_val = match (op, lane_vals.get(&src)) {
                    (
                        MirUnaryOp::Bswap64,
                        Some(&VectorLaneVal::Load {
                            arg_idx: a_arg,
                            endian: MirEndian::Little,
                        }),
                    ) => Some(VectorLaneVal::BswapLane { a_arg }),
                    _ => None,
                };
                if let Some(lv) = next_val {
                    lane_vals.insert(dst, lv);
                } else {
                    lane_vals.remove(&dst);
                }
            }
            MirInst::Load {
                region: MirMemRegion::Ram,
                width: MirWidth::U64,
                endian,
                dst,
                base,
                idx,
            } => {
                if dst == lp.iter_vreg || entry_set.contains(&dst) || matched_store.is_some() {
                    return None;
                }
                if lane_vals.get(&idx) != Some(&VectorLaneVal::ByteOff) {
                    return None;
                }
                let base_arg = arg_idx_of(base)?;
                lane_vals.insert(
                    dst,
                    VectorLaneVal::Load {
                        arg_idx: base_arg,
                        endian,
                    },
                );
            }
            MirInst::Store {
                region: MirMemRegion::Ram,
                width: MirWidth::U64,
                endian,
                base,
                idx,
                val,
            } => {
                if matched_store.is_some() {
                    return None;
                }
                if lane_vals.get(&idx) != Some(&VectorLaneVal::ByteOff) {
                    return None;
                }
                let dst_arg_idx = arg_idx_of(base)?;
                let matched = match lane_vals.get(&val) {
                    Some(&VectorLaneVal::BinLane { op, a_arg, b_arg })
                        if endian == MirEndian::Little =>
                    {
                        (op, dst_arg_idx, a_arg, Some(b_arg))
                    }
                    Some(&VectorLaneVal::BswapLane { a_arg }) if endian == MirEndian::Little => {
                        (VectorLaneOp::Bswap64Pshufb, dst_arg_idx, a_arg, None)
                    }
                    Some(&VectorLaneVal::Load {
                        arg_idx: a_arg,
                        endian: load_endian,
                    }) if load_endian != endian => {
                        (VectorLaneOp::Bswap64Pshufb, dst_arg_idx, a_arg, None)
                    }
                    _ => return None,
                };
                matched_store = Some(matched);
            }
            MirInst::Load { .. }
            | MirInst::Store { .. }
            | MirInst::BoundsCheck { .. }
            | MirInst::Call { .. } => return None,
        }
    }

    if !iter_incremented {
        return None;
    }
    let (op, dst_arg_idx, src_a_arg_idx, src_b_arg_idx) = matched_store?;
    if dst_arg_idx == count_arg_idx
        || src_a_arg_idx == count_arg_idx
        || src_b_arg_idx == Some(count_arg_idx)
    {
        return None;
    }

    Some(DetectedVectorLoop {
        loop_ordinal: lp.ordinal,
        op,
        dst_arg_idx,
        src_a_arg_idx,
        src_b_arg_idx,
        count_arg_idx,
    })
}

/// Emit System V AMD64 AVX2 256-bit vectorized code for a [`DetectedVectorLoop`]:
/// - Guards `count < 4` and `count >= (1 << 61)` (preventing `count << 3` overflow) by branching
///   to an exact element-indexed scalar fallback loop (`iter = 0..count`).
/// - Emits an explicit runtime non-aliasing / disjointness guard comparing `[dst, dst + count*8)`
///   against `[src_a, src_a + count*8)` (and `[src_b, src_b + count*8)` for binary ops, including
///   64-bit unsigned address wraparound), falling back to the exact scalar loop whenever overlapping
///   (matching `NobleNativeRefineExt3.lean` `disjoint32`).
/// - Processes 4×u64 (32 bytes) per vector iteration using `vmovdqu`, `vpaddq`/`vpxor`/`vpshufb`,
///   plus `0..3` tail elements, with mandatory `vzeroupper` and zero callee-saved clobbers!
pub fn emit_vectorized_u64_loop_avx2(
    detected: &DetectedVectorLoop,
) -> Result<(Vec<u8>, usize), SharedRaError> {
    let arg_gprs = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx];
    if detected.dst_arg_idx >= arg_gprs.len()
        || detected.src_a_arg_idx >= arg_gprs.len()
        || detected.count_arg_idx >= arg_gprs.len()
        || detected
            .src_b_arg_idx
            .is_some_and(|idx| idx >= arg_gprs.len())
    {
        return Err(SharedRaError::UnsupportedOp {
            op: "avx2_vectorize_arg_idx",
            detail: "DetectedVectorLoop argument index exceeds 4-arg System V ABI".to_string(),
        });
    }
    let dst_in = arg_gprs[detected.dst_arg_idx];
    let src_a_in = arg_gprs[detected.src_a_arg_idx];
    let count_in = arg_gprs[detected.count_arg_idx];

    // Map arguments cleanly into dedicated caller-saved working registers:
    // - `r8`  = dst ptr
    // - `r9`  = src_a ptr
    // - `r10` = src_b ptr (if binary)
    // - `r11` = count (saved for return in `rax`)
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

    let vec_loop_lbl = asm.new_label();
    let tail_loop_lbl = asm.new_label();
    let vec_done_lbl = asm.new_label();
    let scalar_fallback_lbl = asm.new_label();
    let scalar_loop_lbl = asm.new_label();
    let done_lbl = asm.new_label();

    // Guard 1: If `count < 4`, skip AVX2 vectorization and run exact scalar loop directly.
    asm.push(SimdKitInst::base(RegAllocInst::CmpRI8 {
        lhs: Gpr::R11,
        imm8: 4,
    }));
    asm.jcc(CondCode::Ult, scalar_fallback_lbl);

    // Guard 2 (Overflow): If `count >= (1u64 << 61)`, `count << 3` overflows u64!
    // Check `(count >> 61) != 0` and branch to element-indexed scalar fallback.
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rax,
        src: Gpr::R11,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shr,
        dst: Gpr::Rax,
        shamt: 61,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::TestSelf(Gpr::Rax)));
    asm.jcc(CondCode::Ne, scalar_fallback_lbl);

    // `rsi = count << 3` (total byte length; guaranteed not to overflow since `4 <= count < 2^61`).
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rsi,
        src: Gpr::R11,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shl,
        dst: Gpr::Rsi,
        shamt: 3,
    }));

    // Guard 3 (Pre-Wrap Mathematical Non-Aliasing / Disjointness Guard, `AGENTS.md §2`):
    // Check `bytes <= u64::MAX - base` BEFORE performing ANY `base + bytes` addition so no
    // wrapping arithmetic can ever hide an interval overflow!
    // Check `dst` (`r8`): `rax = u64::MAX - r8`; if `rsi > rax`, branch to scalar fallback BEFORE adding!
    asm.push(SimdKitInst::base(RegAllocInst::MovImm64 {
        dst: Gpr::Rax,
        imm: u64::MAX,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::Rax,
        src: Gpr::R8,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rsi,
        rhs: Gpr::Rax,
    }));
    asm.jcc(CondCode::Ugt, scalar_fallback_lbl);
    // Guaranteed wrap-free: `rdx = dst_end = r8 + rsi <= u64::MAX`.
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rdx,
        src: Gpr::R8,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::Rdx,
        src: Gpr::Rsi,
    }));

    // Check `src_a` (`r9`) pre-wrap: `rax = u64::MAX - r9`; if `rsi > rax`, fallback BEFORE adding!
    // Then `rax = r9 + rsi` (wrap-free) and disjoint iff `rdx <= r9 || rax <= r8`.
    let src_a_ok_lbl = asm.new_label();
    asm.push(SimdKitInst::base(RegAllocInst::MovImm64 {
        dst: Gpr::Rax,
        imm: u64::MAX,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::Rax,
        src: Gpr::R9,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rsi,
        rhs: Gpr::Rax,
    }));
    asm.jcc(CondCode::Ugt, scalar_fallback_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rax,
        src: Gpr::R9,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::Rax,
        src: Gpr::Rsi,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rdx,
        rhs: Gpr::R9,
    }));
    asm.jcc(CondCode::Ule, src_a_ok_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rax,
        rhs: Gpr::R8,
    }));
    asm.jcc(CondCode::Ule, src_a_ok_lbl);
    asm.jmp(scalar_fallback_lbl);
    asm.bind_label(src_a_ok_lbl);

    // If binary op, check `src_b` (`r10`) symmetrically with pre-wrap mathematical bound first.
    if detected.src_b_arg_idx.is_some() {
        let src_b_ok_lbl = asm.new_label();
        asm.push(SimdKitInst::base(RegAllocInst::MovImm64 {
            dst: Gpr::Rax,
            imm: u64::MAX,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::AluRR {
            op: AluOp::Sub,
            dst: Gpr::Rax,
            src: Gpr::R10,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
            lhs: Gpr::Rsi,
            rhs: Gpr::Rax,
        }));
        asm.jcc(CondCode::Ugt, scalar_fallback_lbl);
        asm.push(SimdKitInst::base(RegAllocInst::MovRR {
            dst: Gpr::Rax,
            src: Gpr::R10,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::AluRR {
            op: AluOp::Add,
            dst: Gpr::Rax,
            src: Gpr::Rsi,
        }));
        asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
            lhs: Gpr::Rdx,
            rhs: Gpr::R10,
        }));
        asm.jcc(CondCode::Ule, src_b_ok_lbl);
        asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
            lhs: Gpr::Rax,
            rhs: Gpr::R8,
        }));
        asm.jcc(CondCode::Ule, src_b_ok_lbl);
        asm.jmp(scalar_fallback_lbl);
        asm.bind_label(src_b_ok_lbl);
    }

    // --- Vector Fast Path (strictly non-overlapping, 4 <= count < 2^61) ---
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

    // `rcx = 0` (byte offset), `rdi = (count & !3) << 3` (vector byte limit); `rsi = count << 3`.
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

    // Vector 4×u64 loop: while rcx < rdi (32 bytes / iteration)
    asm.bind_label(vec_loop_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rcx,
        rhs: Gpr::Rdi,
    }));
    asm.jcc(CondCode::Uge, tail_loop_lbl);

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

    // Scalar tail loop for remaining `0..3` elements: while rcx < rsi (8 bytes / iteration)
    asm.bind_label(tail_loop_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rcx,
        rhs: Gpr::Rsi,
    }));
    asm.jcc(CondCode::Uge, vec_done_lbl);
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

    // Vector path epilogue: mandatory `vzeroupper` + restore 32-byte mask frame -> `done_lbl`.
    asm.bind_label(vec_done_lbl);
    asm.push(SimdKitInst::vzeroupper());
    if uses_stack_mask {
        asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
            op: AluOp::Add,
            dst: Gpr::Rsp,
            imm8: 32,
        }));
    }
    asm.jmp(done_lbl);

    // --- Exact Element-Indexed Scalar Fallback (overlapping buffers / count < 4 / count >= 2^61) ---
    asm.bind_label(scalar_fallback_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::XorSelf32 { dst: Gpr::Rcx }));
    asm.bind_label(scalar_loop_lbl);
    asm.push(SimdKitInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rcx,
        rhs: Gpr::R11,
    }));
    asm.jcc(CondCode::Uge, done_lbl);
    // `rdi = rcx << 3` (exact 64-bit wrapping byte offset matching MIR `iter << 3`)
    asm.push(SimdKitInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rdi,
        src: Gpr::Rcx,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shl,
        dst: Gpr::Rdi,
        shamt: 3,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::LoadMemIdx {
        dst: Gpr::Rax,
        base: Gpr::R9,
        idx: Gpr::Rdi,
    }));
    match detected.op {
        VectorLaneOp::AddU64 => {
            asm.push(SimdKitInst::base(RegAllocInst::LoadMemIdx {
                dst: Gpr::Rdx,
                base: Gpr::R10,
                idx: Gpr::Rdi,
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
                idx: Gpr::Rdi,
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
        idx: Gpr::Rdi,
        src: Gpr::Rax,
    }));
    asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::Rcx,
        imm8: 1,
    }));
    asm.jmp(scalar_loop_lbl);

    // Shared epilogue: return `count` in `rax`.
    asm.bind_label(done_lbl);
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
    compile_mir_avx2_vectorized_with_ct(
        func,
        facts_env,
        KernelCtClass::NonConstantTime,
        &BTreeSet::new(),
    )
}

/// Superoptimize `func` and lower its 4-lane `u64` loop to AVX2 256-bit machine code under an
/// explicit [`KernelCtClass`]. When `ct_class == KernelCtClass::ConstantTime` and any pointer
/// or count operand feeding the runtime alias guard is in `secret_vregs`, runtime alias
/// branching is disabled fail-closed (`SharedRaError::UnsupportedOp`).
pub fn compile_mir_avx2_vectorized_with_ct(
    func: &MirFunc,
    facts_env: Option<&FactEnvironment>,
    ct_class: KernelCtClass,
    secret_vregs: &BTreeSet<VReg>,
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
    if ct_class == KernelCtClass::ConstantTime {
        let mut guard_vregs = vec![
            opt_mir.entry_vregs[detected.dst_arg_idx],
            opt_mir.entry_vregs[detected.src_a_arg_idx],
            opt_mir.entry_vregs[detected.count_arg_idx],
        ];
        if let Some(b_idx) = detected.src_b_arg_idx {
            guard_vregs.push(opt_mir.entry_vregs[b_idx]);
        }
        if let Some(sec_v) = guard_vregs.into_iter().find(|v| secret_vregs.contains(v)) {
            return Err(SharedRaError::UnsupportedOp {
                op: "avx2_ct_alias_branch_disabled",
                detail: format!(
                    "runtime alias guard branching disabled for ConstantTime kernel on secret operand {sec_v}"
                ),
            });
        }
    }
    let (text_bytes, inst_count) = emit_vectorized_u64_loop_avx2(&detected)?;
    let required_isa = derive_simd_bytes_required_isa(&text_bytes)?;
    let cpuid_features = cpuid_features_for_isa(required_isa);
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
        required_isa,
        cpuid_features,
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
    /// Exact instruction-derived ISA / CPUID requirement (`BaselineX86_64` for scalar-only code).
    pub required_isa: IsaRequirement,
    pub cpuid_features: Vec<&'static str>,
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
    let reg_file: RegFileSpec = X86_64BackendKit.reg_file();
    if opt_mir.arity > reg_file.arg_regs.len()
        || opt_mir.entry_vregs.len() > reg_file.arg_regs.len()
    {
        return Err(SharedRaError::UnsupportedOp {
            op: "arity",
            detail: format!(
                "x86-64 extended-scalar ABI supports at most {} scalar args, got {}",
                reg_file.arg_regs.len(),
                opt_mir.arity.max(opt_mir.entry_vregs.len())
            ),
        });
    }
    let liveness = analyze_liveness(&opt_mir);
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

    // Count per-VReg defs and uses to safely fuse single-def/single-use block-tail `Cmp + CondBranch`.
    let mut vreg_defs: BTreeMap<VReg, usize> = BTreeMap::new();
    let mut vreg_uses: BTreeMap<VReg, usize> = BTreeMap::new();
    for &v in &opt_mir.entry_vregs {
        *vreg_defs.entry(v).or_insert(0) += 1;
    }
    *vreg_uses.entry(opt_mir.ret_vreg).or_insert(0) += 1;
    let mut scratch_uses = Vec::new();
    for blk in &opt_mir.blocks {
        for &p in &blk.params {
            *vreg_defs.entry(p).or_insert(0) += 1;
        }
        for inst in &blk.insts {
            if let Some(d) = inst.def() {
                *vreg_defs.entry(d).or_insert(0) += 1;
            }
            scratch_uses.clear();
            inst.uses(&mut scratch_uses);
            for &u in &scratch_uses {
                *vreg_uses.entry(u).or_insert(0) += 1;
            }
        }
        scratch_uses.clear();
        blk.terminator.uses(&mut scratch_uses);
        for &u in &scratch_uses {
            *vreg_uses.entry(u).or_insert(0) += 1;
        }
    }

    let ext_materialize =
        |asm: &mut TypedAsmProgram<SimdKitInst>,
         loc: AssignedLoc,
         scratch: Gpr|
         -> Result<Gpr, SharedRaError> {
            match loc {
                AssignedLoc::Reg(p) => ext_gpr_from_phys(p),
                other => {
                    ext_emit_load_loc(asm, scratch, other)?;
                    Ok(scratch)
                }
            }
        };

    let ext_emit_alu_ri =
        |asm: &mut TypedAsmProgram<SimdKitInst>, op: AluOp, dst: Gpr, imm: i32| {
            if op == AluOp::Add && imm == 1 {
                asm.push(SimdKitInst::base(RegAllocInst::IncReg(dst)));
            } else if let Ok(i8v) = i8::try_from(imm) {
                asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
                    op,
                    dst,
                    imm8: i8v,
                }));
            } else {
                asm.push(SimdKitInst::base(RegAllocInst::AluRI32 {
                    op,
                    dst,
                    imm32: imm,
                }));
            }
        };

    let ext_emit_cmp_maybe_swap =
        |asm: &mut TypedAsmProgram<SimdKitInst>,
         lloc: AssignedLoc,
         rloc: AssignedLoc|
         -> Result<bool, SharedRaError> {
            let emit_cmp_ri = |asm: &mut TypedAsmProgram<SimdKitInst>, lhs: Gpr, imm: i32| {
                if let Ok(imm8) = i8::try_from(imm) {
                    asm.push(SimdKitInst::base(RegAllocInst::CmpRI8 { lhs, imm8 }));
                } else {
                    asm.push(SimdKitInst::base(RegAllocInst::CmpRI32 { lhs, imm32: imm }));
                }
            };
            let emit_cmp_spill = |asm: &mut TypedAsmProgram<SimdKitInst>,
                                  off: u32,
                                  imm: i32|
             -> Result<(), SharedRaError> {
                let disp = SpillDisp::from_offset(off).map_err(|e| SharedRaError::EncodeFailed {
                    isa: TargetIsa::X86_64,
                    detail: format!("cmp spill offset {off}: {e}"),
                })?;
                if let Ok(imm8) = i8::try_from(imm) {
                    asm.push(SimdKitInst::base(RegAllocInst::CmpSpillImm8 { disp, imm8 }));
                } else {
                    asm.push(SimdKitInst::base(RegAllocInst::CmpSpillImm32 {
                        disp,
                        imm32: imm,
                    }));
                }
                Ok(())
            };
            match (lloc, rloc) {
                (AssignedLoc::Spill(off), AssignedLoc::Const(c))
                    if i32::try_from(c as i64).is_ok() =>
                {
                    emit_cmp_spill(asm, off, (c as i64) as i32)?;
                    Ok(false)
                }
                (AssignedLoc::Reg(lp), AssignedLoc::Const(c))
                    if i32::try_from(c as i64).is_ok() =>
                {
                    emit_cmp_ri(asm, ext_gpr_from_phys(lp)?, (c as i64) as i32);
                    Ok(false)
                }
                (AssignedLoc::Const(c), AssignedLoc::Spill(off))
                    if i32::try_from(c as i64).is_ok() =>
                {
                    emit_cmp_spill(asm, off, (c as i64) as i32)?;
                    Ok(true)
                }
                (AssignedLoc::Const(c), AssignedLoc::Reg(rp))
                    if i32::try_from(c as i64).is_ok() =>
                {
                    emit_cmp_ri(asm, ext_gpr_from_phys(rp)?, (c as i64) as i32);
                    Ok(true)
                }
                _ => {
                    let lr = ext_materialize(asm, lloc, EXT_SCRATCH_A)?;
                    match rloc {
                        AssignedLoc::Const(c) if i32::try_from(c as i64).is_ok() => {
                            emit_cmp_ri(asm, lr, (c as i64) as i32);
                        }
                        _ => {
                            let rr = ext_materialize(asm, rloc, EXT_SCRATCH_B)?;
                            asm.push(SimdKitInst::base(RegAllocInst::CmpRR { lhs: lr, rhs: rr }));
                        }
                    }
                    Ok(false)
                }
            }
        };

    let ext_cmp_cc = |op: MirBinOp, swapped: bool| -> CondCode {
        match (op, swapped) {
            (MirBinOp::Eq, _) => CondCode::Eq,
            (MirBinOp::Ne, _) => CondCode::Ne,
            (MirBinOp::Ult, false) => CondCode::Ult,
            (MirBinOp::Ult, true) => CondCode::Ugt,
            (MirBinOp::Ule, false) => CondCode::Ule,
            (MirBinOp::Ule, true) => CondCode::Uge,
            (MirBinOp::Slt, false) => CondCode::Slt,
            (MirBinOp::Slt, true) => CondCode::Sgt,
            (MirBinOp::Sle, false) => CondCode::Sle,
            (MirBinOp::Sle, true) => CondCode::Sge,
            _ => unreachable!(),
        }
    };
    let ext_invert_cc = |cc: CondCode| -> CondCode {
        match cc {
            CondCode::Eq => CondCode::Ne,
            CondCode::Ne => CondCode::Eq,
            CondCode::Ult => CondCode::Uge,
            CondCode::Uge => CondCode::Ult,
            CondCode::Ule => CondCode::Ugt,
            CondCode::Ugt => CondCode::Ule,
            CondCode::Slt => CondCode::Sge,
            CondCode::Sge => CondCode::Slt,
            CondCode::Sle => CondCode::Sgt,
            CondCode::Sgt => CondCode::Sle,
        }
    };

    for (pos_idx, &bid) in emit_order.iter().enumerate() {
        let blk = &opt_mir.blocks[bid.index()];
        let next_block = emit_order.get(pos_idx + 1).copied();
        asm.bind_label(block_labels[&bid]);

        let fused_tail_cmp: Option<(usize, MirBinOp, VReg, VReg)> = match &blk.terminator {
            MirTerminator::CondBranch { cond, .. }
                if vreg_defs.get(cond).copied().unwrap_or(0) == 1
                    && vreg_uses.get(cond).copied().unwrap_or(0) == 1 =>
            {
                blk.insts
                    .iter()
                    .enumerate()
                    .rev()
                    .find(|(_, inst)| !matches!(inst, MirInst::Nop))
                    .and_then(|(idx, inst)| match *inst {
                        MirInst::BinOp { op, dst, lhs, rhs }
                            if dst == *cond
                                && matches!(
                                    op,
                                    MirBinOp::Eq
                                        | MirBinOp::Ne
                                        | MirBinOp::Ult
                                        | MirBinOp::Ule
                                        | MirBinOp::Slt
                                        | MirBinOp::Sle
                                ) =>
                        {
                            Some((idx, op, lhs, rhs))
                        }
                        _ => None,
                    })
            }
            _ => None,
        };
        let skip_idx = fused_tail_cmp.map(|(i, _, _, _)| i);

        for (inst_idx, inst) in blk.insts.iter().enumerate() {
            if skip_idx == Some(inst_idx) {
                continue;
            }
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
                    let dloc = loc_of(*dst);
                    let sloc = loc_of(*src);
                    if dloc == sloc {
                        continue;
                    }
                    match dloc {
                        AssignedLoc::Reg(p) => {
                            ext_emit_load_loc(&mut asm, ext_gpr_from_phys(p)?, sloc)?
                        }
                        AssignedLoc::Spill(off) => match sloc {
                            AssignedLoc::Reg(sp) => ext_emit_store_loc(
                                &mut asm,
                                ext_gpr_from_phys(sp)?,
                                AssignedLoc::Spill(off),
                            )?,
                            other => {
                                ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, other)?;
                                ext_emit_store_loc(
                                    &mut asm,
                                    EXT_SCRATCH_A,
                                    AssignedLoc::Spill(off),
                                )?;
                            }
                        },
                        AssignedLoc::Const(_) | AssignedLoc::Dead => {}
                    }
                }
                MirInst::UnaryOp { op, dst, src } => {
                    let dloc = loc_of(*dst);
                    if matches!(dloc, AssignedLoc::Dead | AssignedLoc::Const(_)) {
                        continue;
                    }
                    let target = match dloc {
                        AssignedLoc::Reg(p) => ext_gpr_from_phys(p)?,
                        _ => EXT_SCRATCH_A,
                    };
                    ext_emit_load_loc(&mut asm, target, loc_of(*src))?;
                    match op {
                        MirUnaryOp::Neg => {
                            asm.push(SimdKitInst::superopt(SuperoptTypedInst::Neg64(target)));
                        }
                        MirUnaryOp::BitNot => {
                            asm.push(SimdKitInst::base(RegAllocInst::AluRI8 {
                                op: AluOp::Bxor,
                                dst: target,
                                imm8: -1,
                            }));
                        }
                        MirUnaryOp::Bswap32 => {
                            asm.push(SimdKitInst::base(RegAllocInst::Bswap32Reg(target)));
                        }
                        MirUnaryOp::Bswap64 => {
                            asm.push(SimdKitInst::base(RegAllocInst::Bswap64Reg(target)));
                        }
                    }
                    ext_emit_store_loc(&mut asm, target, dloc)?;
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
                            let target = match dloc {
                                AssignedLoc::Reg(p) => ext_gpr_from_phys(p)?,
                                _ => EXT_SCRATCH_A,
                            };
                            if let AssignedLoc::Const(c) = rloc {
                                if let Ok(i8v) = i8::try_from(c as i64) {
                                    let sr = ext_materialize(&mut asm, lloc, EXT_SCRATCH_A)?;
                                    asm.push(SimdKitInst::superopt(SuperoptTypedInst::ImulRRI8 {
                                        dst: target,
                                        src: sr,
                                        imm8: i8v,
                                    }));
                                    ext_emit_store_loc(&mut asm, target, dloc)?;
                                    continue;
                                } else if let Ok(i32v) = i32::try_from(c as i64) {
                                    let sr = ext_materialize(&mut asm, lloc, EXT_SCRATCH_A)?;
                                    asm.push(SimdKitInst::superopt(SuperoptTypedInst::ImulRRI32 {
                                        dst: target,
                                        src: sr,
                                        imm32: i32v,
                                    }));
                                    ext_emit_store_loc(&mut asm, target, dloc)?;
                                    continue;
                                }
                            }
                            if let AssignedLoc::Const(c) = lloc {
                                if let Ok(i8v) = i8::try_from(c as i64) {
                                    let sr = ext_materialize(&mut asm, rloc, EXT_SCRATCH_A)?;
                                    asm.push(SimdKitInst::superopt(SuperoptTypedInst::ImulRRI8 {
                                        dst: target,
                                        src: sr,
                                        imm8: i8v,
                                    }));
                                    ext_emit_store_loc(&mut asm, target, dloc)?;
                                    continue;
                                } else if let Ok(i32v) = i32::try_from(c as i64) {
                                    let sr = ext_materialize(&mut asm, rloc, EXT_SCRATCH_A)?;
                                    asm.push(SimdKitInst::superopt(SuperoptTypedInst::ImulRRI32 {
                                        dst: target,
                                        src: sr,
                                        imm32: i32v,
                                    }));
                                    ext_emit_store_loc(&mut asm, target, dloc)?;
                                    continue;
                                }
                            }
                            if let AssignedLoc::Reg(dp) = dloc {
                                let dr = ext_gpr_from_phys(dp)?;
                                if rloc != AssignedLoc::Reg(dp) {
                                    ext_emit_load_loc(&mut asm, dr, lloc)?;
                                    let rr = ext_materialize(&mut asm, rloc, EXT_SCRATCH_B)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::ImulRR {
                                        dst: dr,
                                        src: rr,
                                    }));
                                    continue;
                                } else if lloc != AssignedLoc::Reg(dp) {
                                    let lr = ext_materialize(&mut asm, lloc, EXT_SCRATCH_A)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::ImulRR {
                                        dst: dr,
                                        src: lr,
                                    }));
                                    continue;
                                } else {
                                    asm.push(SimdKitInst::base(RegAllocInst::ImulRR {
                                        dst: dr,
                                        src: dr,
                                    }));
                                    continue;
                                }
                            }
                            ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                            let rr = ext_materialize(&mut asm, rloc, EXT_SCRATCH_B)?;
                            asm.push(SimdKitInst::base(RegAllocInst::ImulRR {
                                dst: EXT_SCRATCH_A,
                                src: rr,
                            }));
                            ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                        }
                        MirBinOp::Rol => {
                            let target = match dloc {
                                AssignedLoc::Reg(p) => ext_gpr_from_phys(p)?,
                                _ => EXT_SCRATCH_A,
                            };
                            match rloc {
                                AssignedLoc::Const(c) => {
                                    ext_emit_load_loc(&mut asm, target, lloc)?;
                                    let k = (c & 63) as u8;
                                    if k == 1 {
                                        asm.push(SimdKitInst::superopt(
                                            SuperoptTypedInst::Rol64One(target),
                                        ));
                                    } else if k == 63 {
                                        asm.push(SimdKitInst::superopt(
                                            SuperoptTypedInst::Ror64One(target),
                                        ));
                                    } else if k != 0 {
                                        asm.push(SimdKitInst::superopt(
                                            SuperoptTypedInst::Rol64Imm8 {
                                                dst: target,
                                                shamt: k,
                                            },
                                        ));
                                    }
                                }
                                other => {
                                    ext_emit_load_loc(&mut asm, Gpr::Rcx, other)?;
                                    ext_emit_load_loc(&mut asm, target, lloc)?;
                                    asm.push(SimdKitInst::superopt(SuperoptTypedInst::Rol64Cl(
                                        target,
                                    )));
                                }
                            }
                            ext_emit_store_loc(&mut asm, target, dloc)?;
                        }
                        MirBinOp::Add
                        | MirBinOp::Sub
                        | MirBinOp::Band
                        | MirBinOp::Bor
                        | MirBinOp::Bxor => {
                            // 3-operand `lea` fusion for non-destructive `Add`!
                            if *op == MirBinOp::Add {
                                if let AssignedLoc::Reg(dp) = dloc {
                                    let dr = ext_gpr_from_phys(dp)?;
                                    if let (AssignedLoc::Reg(lp), AssignedLoc::Const(c)) =
                                        (lloc, rloc)
                                    {
                                        let lr = ext_gpr_from_phys(lp)?;
                                        if dr != lr {
                                            if let Ok(disp) = i32::try_from(c as i64) {
                                                asm.push(SimdKitInst::superopt(
                                                    SuperoptTypedInst::LeaDisp {
                                                        dst: dr,
                                                        base: lr,
                                                        disp: DispKind::shortest_for_base(lr, disp),
                                                    },
                                                ));
                                                continue;
                                            }
                                        }
                                    }
                                    if let (AssignedLoc::Const(c), AssignedLoc::Reg(rp)) =
                                        (lloc, rloc)
                                    {
                                        let rr = ext_gpr_from_phys(rp)?;
                                        if dr != rr {
                                            if let Ok(disp) = i32::try_from(c as i64) {
                                                asm.push(SimdKitInst::superopt(
                                                    SuperoptTypedInst::LeaDisp {
                                                        dst: dr,
                                                        base: rr,
                                                        disp: DispKind::shortest_for_base(rr, disp),
                                                    },
                                                ));
                                                continue;
                                            }
                                        }
                                    }
                                    if let (AssignedLoc::Reg(lp), AssignedLoc::Reg(rp)) =
                                        (lloc, rloc)
                                    {
                                        let lr = ext_gpr_from_phys(lp)?;
                                        let rr = ext_gpr_from_phys(rp)?;
                                        if dr != lr && dr != rr {
                                            asm.push(SimdKitInst::superopt(
                                                SuperoptTypedInst::LeaIdxDisp {
                                                    dst: dr,
                                                    base: lr,
                                                    idx: rr,
                                                    disp: DispKind::shortest_for_base(lr, 0),
                                                },
                                            ));
                                            continue;
                                        }
                                    }
                                }
                            }
                            let (alu, commutative) = match op {
                                MirBinOp::Add => (AluOp::Add, true),
                                MirBinOp::Sub => (AluOp::Sub, false),
                                MirBinOp::Band => (AluOp::Band, true),
                                MirBinOp::Bor => (AluOp::Bor, true),
                                MirBinOp::Bxor => (AluOp::Bxor, true),
                                _ => unreachable!(),
                            };
                            if let AssignedLoc::Reg(dp) = dloc {
                                let dr = ext_gpr_from_phys(dp)?;
                                if let AssignedLoc::Const(c) = rloc {
                                    if let Ok(imm32) = i32::try_from(c as i64) {
                                        ext_emit_load_loc(&mut asm, dr, lloc)?;
                                        if imm32 != 0 || *op == MirBinOp::Band {
                                            ext_emit_alu_ri(&mut asm, alu, dr, imm32);
                                        }
                                        continue;
                                    }
                                }
                                if commutative {
                                    if let AssignedLoc::Const(c) = lloc {
                                        if let Ok(imm32) = i32::try_from(c as i64) {
                                            ext_emit_load_loc(&mut asm, dr, rloc)?;
                                            if imm32 != 0 || *op == MirBinOp::Band {
                                                ext_emit_alu_ri(&mut asm, alu, dr, imm32);
                                            }
                                            continue;
                                        }
                                    }
                                }
                                if let AssignedLoc::Reg(rp) = rloc {
                                    let rr = ext_gpr_from_phys(rp)?;
                                    if dr != rr {
                                        ext_emit_load_loc(&mut asm, dr, lloc)?;
                                        asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                                            op: alu,
                                            dst: dr,
                                            src: rr,
                                        }));
                                        continue;
                                    } else if commutative {
                                        let lr = ext_materialize(&mut asm, lloc, EXT_SCRATCH_A)?;
                                        asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                                            op: alu,
                                            dst: dr,
                                            src: lr,
                                        }));
                                        continue;
                                    }
                                }
                                if lloc == AssignedLoc::Reg(dp) {
                                    let rr = ext_materialize(&mut asm, rloc, EXT_SCRATCH_B)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                                        op: alu,
                                        dst: dr,
                                        src: rr,
                                    }));
                                    continue;
                                }
                            }
                            if commutative {
                                if let AssignedLoc::Const(c) = lloc {
                                    if let Ok(imm32) = i32::try_from(c as i64) {
                                        ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, rloc)?;
                                        if imm32 != 0 || *op == MirBinOp::Band {
                                            ext_emit_alu_ri(&mut asm, alu, EXT_SCRATCH_A, imm32);
                                        }
                                        ext_emit_store_loc(&mut asm, EXT_SCRATCH_A, dloc)?;
                                        continue;
                                    }
                                }
                            }
                            ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, lloc)?;
                            match rloc {
                                AssignedLoc::Const(c) if i32::try_from(c as i64).is_ok() => {
                                    let imm32 = (c as i64) as i32;
                                    if imm32 != 0 || *op == MirBinOp::Band {
                                        ext_emit_alu_ri(&mut asm, alu, EXT_SCRATCH_A, imm32);
                                    }
                                }
                                other => {
                                    let rr = ext_materialize(&mut asm, other, EXT_SCRATCH_B)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::AluRR {
                                        op: alu,
                                        dst: EXT_SCRATCH_A,
                                        src: rr,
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
                            let target = match dloc {
                                AssignedLoc::Reg(p) => ext_gpr_from_phys(p)?,
                                _ => EXT_SCRATCH_A,
                            };
                            match rloc {
                                AssignedLoc::Const(c) => {
                                    let shamt = (c & 63) as u8;
                                    if *op == MirBinOp::Shl && shamt == 1 {
                                        if let (AssignedLoc::Reg(dp), AssignedLoc::Reg(lp)) =
                                            (dloc, lloc)
                                        {
                                            let dr = ext_gpr_from_phys(dp)?;
                                            let lr = ext_gpr_from_phys(lp)?;
                                            if dr != lr {
                                                asm.push(SimdKitInst::superopt(
                                                    SuperoptTypedInst::LeaIdxDisp {
                                                        dst: dr,
                                                        base: lr,
                                                        idx: lr,
                                                        disp: DispKind::shortest_for_base(lr, 0),
                                                    },
                                                ));
                                                continue;
                                            }
                                        }
                                    }
                                    ext_emit_load_loc(&mut asm, target, lloc)?;
                                    if shamt == 1 {
                                        asm.push(SimdKitInst::base(RegAllocInst::ShiftOne {
                                            op: sop,
                                            dst: target,
                                        }));
                                    } else if shamt != 0 {
                                        asm.push(SimdKitInst::base(RegAllocInst::ShiftImm8 {
                                            op: sop,
                                            dst: target,
                                            shamt,
                                        }));
                                    }
                                }
                                other => {
                                    ext_emit_load_loc(&mut asm, Gpr::Rcx, other)?;
                                    ext_emit_load_loc(&mut asm, target, lloc)?;
                                    asm.push(SimdKitInst::base(RegAllocInst::ShiftCl {
                                        op: sop,
                                        dst: target,
                                    }));
                                }
                            }
                            ext_emit_store_loc(&mut asm, target, dloc)?;
                        }
                        MirBinOp::Eq
                        | MirBinOp::Ne
                        | MirBinOp::Ult
                        | MirBinOp::Ule
                        | MirBinOp::Slt
                        | MirBinOp::Sle => {
                            let swapped = ext_emit_cmp_maybe_swap(&mut asm, lloc, rloc)?;
                            let cc = ext_cmp_cc(*op, swapped);
                            let target = match dloc {
                                AssignedLoc::Reg(p) => ext_gpr_from_phys(p)?,
                                _ => EXT_SCRATCH_A,
                            };
                            asm.push(SimdKitInst::base(RegAllocInst::SetccAl(cc)));
                            asm.push(SimdKitInst::base(RegAllocInst::MovzxAl { dst: target }));
                            ext_emit_store_loc(&mut asm, target, dloc)?;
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
                    let target = match dloc {
                        AssignedLoc::Reg(p) => ext_gpr_from_phys(p)?,
                        _ => EXT_SCRATCH_A,
                    };
                    let br = ext_materialize(&mut asm, loc_of(*base), EXT_SCRATCH_C)?;
                    let idx_loc = loc_of(*idx);
                    if let AssignedLoc::Const(c) = idx_loc {
                        if let Ok(disp) = i32::try_from(c as i64) {
                            let mw = match width {
                                MirWidth::U8 => MemWidth::U8,
                                MirWidth::U16 => MemWidth::U16,
                                MirWidth::U32 => MemWidth::U32,
                                MirWidth::U64 => MemWidth::U64,
                            };
                            asm.push(SimdKitInst::base(RegAllocInst::LoadMemDisp {
                                width: mw,
                                dst: target,
                                base: br,
                                disp: DispKind::shortest_for_base(br, disp),
                            }));
                            if *endian == MirEndian::Big {
                                match width {
                                    MirWidth::U8 => {}
                                    MirWidth::U16 => {
                                        asm.push(SimdKitInst::base(RegAllocInst::Bswap16Reg(target)))
                                    }
                                    MirWidth::U32 => {
                                        asm.push(SimdKitInst::base(RegAllocInst::Bswap32Reg(target)))
                                    }
                                    MirWidth::U64 => {
                                        asm.push(SimdKitInst::base(RegAllocInst::Bswap64Reg(target)))
                                    }
                                }
                            }
                            ext_emit_store_loc(&mut asm, target, dloc)?;
                            continue;
                        }
                    }
                    let ir = ext_materialize(&mut asm, idx_loc, EXT_SCRATCH_B)?;
                    match width {
                        MirWidth::U8 => asm.push(SimdKitInst::base(
                            RegAllocInst::LoadMemIdxSubCompact {
                                width: SubWidth::U8,
                                dst: target,
                                base: br,
                                idx: ir,
                            },
                        )),
                        MirWidth::U16 => asm.push(SimdKitInst::base(
                            RegAllocInst::LoadMemIdxSubCompact {
                                width: SubWidth::U16,
                                dst: target,
                                base: br,
                                idx: ir,
                            },
                        )),
                        MirWidth::U32 => asm.push(SimdKitInst::base(
                            RegAllocInst::LoadMemIdxSubCompact {
                                width: SubWidth::U32,
                                dst: target,
                                base: br,
                                idx: ir,
                            },
                        )),
                        MirWidth::U64 => asm.push(SimdKitInst::base(RegAllocInst::LoadMemIdx {
                            dst: target,
                            base: br,
                            idx: ir,
                        })),
                    }
                    if *endian == MirEndian::Big {
                        match width {
                            MirWidth::U8 => {}
                            MirWidth::U16 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap16Reg(target)))
                            }
                            MirWidth::U32 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap32Reg(target)))
                            }
                            MirWidth::U64 => {
                                asm.push(SimdKitInst::base(RegAllocInst::Bswap64Reg(target)))
                            }
                        }
                    }
                    ext_emit_store_loc(&mut asm, target, dloc)?;
                }
                MirInst::Store {
                    region: MirMemRegion::Ram,
                    width,
                    endian,
                    base,
                    idx,
                    val,
                } => {
                    let br = ext_materialize(&mut asm, loc_of(*base), EXT_SCRATCH_C)?;
                    let vr = if *endian == MirEndian::Big && *width != MirWidth::U8 {
                        ext_emit_load_loc(&mut asm, EXT_SCRATCH_A, loc_of(*val))?;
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
                        EXT_SCRATCH_A
                    } else {
                        ext_materialize(&mut asm, loc_of(*val), EXT_SCRATCH_A)?
                    };
                    let idx_loc = loc_of(*idx);
                    if let AssignedLoc::Const(c) = idx_loc {
                        if let Ok(disp) = i32::try_from(c as i64) {
                            let mw = match width {
                                MirWidth::U8 => MemWidth::U8,
                                MirWidth::U16 => MemWidth::U16,
                                MirWidth::U32 => MemWidth::U32,
                                MirWidth::U64 => MemWidth::U64,
                            };
                            asm.push(SimdKitInst::base(RegAllocInst::StoreMemDisp {
                                width: mw,
                                base: br,
                                disp: DispKind::shortest_for_base(br, disp),
                                src: vr,
                            }));
                            continue;
                        }
                    }
                    let ir = ext_materialize(&mut asm, idx_loc, EXT_SCRATCH_B)?;
                    match width {
                        MirWidth::U8 => asm.push(SimdKitInst::base(
                            RegAllocInst::StoreMemIdxSubCompact {
                                width: SubWidth::U8,
                                base: br,
                                idx: ir,
                                src: vr,
                            },
                        )),
                        MirWidth::U16 => asm.push(SimdKitInst::base(
                            RegAllocInst::StoreMemIdxSubCompact {
                                width: SubWidth::U16,
                                base: br,
                                idx: ir,
                                src: vr,
                            },
                        )),
                        MirWidth::U32 => asm.push(SimdKitInst::base(
                            RegAllocInst::StoreMemIdxSubCompact {
                                width: SubWidth::U32,
                                base: br,
                                idx: ir,
                                src: vr,
                            },
                        )),
                        MirWidth::U64 => asm.push(SimdKitInst::base(RegAllocInst::StoreMemIdx {
                            base: br,
                            idx: ir,
                            src: vr,
                        })),
                    }
                }
                MirInst::BoundsCheck {
                    value,
                    limit,
                    inclusive,
                    site_id: _,
                } => {
                    let swapped =
                        ext_emit_cmp_maybe_swap(&mut asm, loc_of(*value), loc_of(*limit))?;
                    let ok_lbl = asm.new_label();
                    let cmp_op = if *inclusive {
                        MirBinOp::Ule
                    } else {
                        MirBinOp::Ult
                    };
                    asm.jcc(ext_cmp_cc(cmp_op, swapped), ok_lbl);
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
                let (cc_true, cc_false) = if let Some((_, cmp_op, lhs, rhs)) = fused_tail_cmp {
                    let swapped = ext_emit_cmp_maybe_swap(&mut asm, loc_of(lhs), loc_of(rhs))?;
                    let t = ext_cmp_cc(cmp_op, swapped);
                    (t, ext_invert_cc(t))
                } else {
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
                    (CondCode::Ne, CondCode::Eq)
                };
                let then_has = !opt_mir.blocks[then_edge.target.index()].params.is_empty();
                let else_has = !opt_mir.blocks[else_edge.target.index()].params.is_empty();
                if !then_has && !else_has {
                    if next_block == Some(then_edge.target) {
                        asm.jcc(cc_false, block_labels[&else_edge.target]);
                    } else if next_block == Some(else_edge.target) {
                        asm.jcc(cc_true, block_labels[&then_edge.target]);
                    } else {
                        asm.jcc(cc_true, block_labels[&then_edge.target]);
                        asm.jmp(block_labels[&else_edge.target]);
                    }
                } else {
                    let else_tramp = asm.new_label();
                    asm.jcc(cc_false, else_tramp);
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
    let required_isa = derive_simd_bytes_required_isa(&encoded.bytes)?;
    let cpuid_features = cpuid_features_for_isa(required_isa);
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
        required_isa,
        cpuid_features,
        simd_roundtrip_verified: true,
        superopt_witness: witness,
    })
}

// ============================================================================
// D3 (Phase 1): Multi-Range Pre-Wrap Mathematical Alias Guards (`wide/apart`)
// & Loop Scalar Cell-Holding (`hold`)
// ============================================================================

/// Maximum loop trip count admitted by pre-wrap mathematical alias guards (matches Rattle
/// `wide/apart.rt` `MAX_TURNS = 1 << 40`).
pub const MAX_PREWRAP_TRIP_COUNT: u64 = 1u64 << 40;

/// Maximum per-iteration byte stride admitted by pre-wrap mathematical alias guards (`1 << 20`).
/// Guarantees `(trip_count - 1) * stride + access_width < 2^61` with ZERO possibility of u64 wrap.
pub const MAX_PREWRAP_STRIDE: u64 = 1u64 << 20;

/// Maximum pairwise alias tests emitted for a single loop (matches Rattle `hold.rt` `MAX_TESTS`).
pub const MAX_ALIAS_GUARD_PAIRS: usize = 8;

/// Maximum scalar cells simultaneously register-promoted in a single loop.
pub const MAX_HELD_SCALAR_CELLS: usize = 6;

/// Closed enum classifying whether a kernel is subject to constant-time execution discipline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum KernelCtClass {
    /// Standard kernel: runtime pre-wrap alias guards allowed.
    NonConstantTime,
    /// Constant-time kernel: runtime alias branching on secret offsets MUST be disabled.
    ConstantTime,
}

/// Concrete memory access range specification for multi-range pre-wrap mathematical non-overlap
/// checking (`wide/apart`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct PreWrapMemoryRange {
    pub range_id: u32,
    pub base_addr: u64,
    pub byte_offset: u64,
    pub stride: u64,
    pub access_width: u64,
    pub is_written: bool,
    pub is_secret_offset: bool,
}

/// Result of evaluating multi-range pre-wrap mathematical non-overlap guards (`wide/apart`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum PreWrapApartOutcome {
    /// Every required `(written, other)` range pair is mathematically wrap-free and disjoint.
    ProvenApart { pairs_checked: usize },
    /// Either a pre-wrap arithmetic overflow bound failed or two ranges overlap.
    OverlapOrWrapDetected {
        range_a: u32,
        range_b: u32,
        reason: &'static str,
    },
    /// Runtime alias branching refused because `ct_class == ConstantTime` and a range carries a
    /// secret offset.
    DisabledForConstantTime { range_id: u32 },
}

/// Check mathematically — strictly BEFORE any wrapping 64-bit addition or multiplication — that
/// every required pair of accessed ranges in `ranges` over `trip_count` iterations stays within
/// `[0, u64::MAX]` without wraparound AND is pairwise disjoint (`end_a <= start_b || end_b <= start_a`).
///
/// Mirrors Rattle `passes/vector/src/wide/apart.rt` under Noble's pre-wrap mathematical bounds
/// mandate (`AGENTS.md §2`) and CT runtime-branch refusal rule.
pub fn check_pre_wrap_ranges_apart(
    ranges: &[PreWrapMemoryRange],
    trip_count: u64,
    ct_class: KernelCtClass,
) -> PreWrapApartOutcome {
    if ct_class == KernelCtClass::ConstantTime {
        for i in 0..ranges.len() {
            for j in (i + 1)..ranges.len() {
                if (ranges[i].is_written || ranges[j].is_written)
                    && (ranges[i].is_secret_offset || ranges[j].is_secret_offset)
                {
                    let sec_id = if ranges[i].is_secret_offset {
                        ranges[i].range_id
                    } else {
                        ranges[j].range_id
                    };
                    return PreWrapApartOutcome::DisabledForConstantTime { range_id: sec_id };
                }
            }
        }
    }

    if trip_count == 0 {
        return PreWrapApartOutcome::ProvenApart { pairs_checked: 0 };
    }
    if trip_count > MAX_PREWRAP_TRIP_COUNT {
        let id = ranges.first().map_or(0, |r| r.range_id);
        return PreWrapApartOutcome::OverlapOrWrapDetected {
            range_a: id,
            range_b: id,
            reason: "trip_count_exceeds_prewrap_cap",
        };
    }

    // Compute exact wrap-free `[start, end)` mathematical intervals in `[0, u64::MAX]`.
    let mut intervals: Vec<(u32, u64, u64, bool)> = Vec::with_capacity(ranges.len());
    for r in ranges {
        if r.access_width == 0 || r.access_width > 64 {
            return PreWrapApartOutcome::OverlapOrWrapDetected {
                range_a: r.range_id,
                range_b: r.range_id,
                reason: "invalid_access_width",
            };
        }
        if r.stride > MAX_PREWRAP_STRIDE {
            return PreWrapApartOutcome::OverlapOrWrapDetected {
                range_a: r.range_id,
                range_b: r.range_id,
                reason: "stride_exceeds_prewrap_cap",
            };
        }
        // Pre-wrap check 1: `byte_offset <= u64::MAX - base_addr` BEFORE adding `base_addr + byte_offset`.
        let rem_base = u64::MAX - r.base_addr;
        if r.byte_offset > rem_base {
            return PreWrapApartOutcome::OverlapOrWrapDetected {
                range_a: r.range_id,
                range_b: r.range_id,
                reason: "base_plus_offset_would_wrap",
            };
        }
        let start = r.base_addr + r.byte_offset;

        // Pre-wrap check 2: `(trip_count - 1) * stride + access_width <= u64::MAX - start`.
        let Some(reach) = (trip_count - 1).checked_mul(r.stride) else {
            return PreWrapApartOutcome::OverlapOrWrapDetected {
                range_a: r.range_id,
                range_b: r.range_id,
                reason: "stride_reach_would_overflow",
            };
        };
        let Some(span) = reach.checked_add(r.access_width) else {
            return PreWrapApartOutcome::OverlapOrWrapDetected {
                range_a: r.range_id,
                range_b: r.range_id,
                reason: "span_would_overflow",
            };
        };
        let rem_start = u64::MAX - start;
        if span > rem_start {
            return PreWrapApartOutcome::OverlapOrWrapDetected {
                range_a: r.range_id,
                range_b: r.range_id,
                reason: "start_plus_span_would_wrap",
            };
        }
        let end = start + span;
        intervals.push((r.range_id, start, end, r.is_written));
    }

    let mut pairs_checked = 0usize;
    for i in 0..intervals.len() {
        for j in (i + 1)..intervals.len() {
            let (id_a, start_a, end_a, w_a) = intervals[i];
            let (id_b, start_b, end_b, w_b) = intervals[j];
            if !w_a && !w_b {
                continue;
            }
            pairs_checked = pairs_checked.saturating_add(1);
            if !(end_a <= start_b || end_b <= start_a) {
                return PreWrapApartOutcome::OverlapOrWrapDetected {
                    range_a: id_a,
                    range_b: id_b,
                    reason: "intervals_overlap",
                };
            }
        }
    }

    PreWrapApartOutcome::ProvenApart { pairs_checked }
}

/// One loop-invariant RAM scalar cell promoted into a register across inner loop iterations (`hold`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HeldScalarCell {
    pub cell_id: u32,
    pub base_vreg: VReg,
    pub idx_vreg: VReg,
    pub width: MirWidth,
    pub endian: MirEndian,
    pub is_loaded: bool,
    pub is_stored: bool,
    pub is_secret_offset: bool,
    pub promoted_vreg: Option<VReg>,
}

/// MIR-level memory range accessed inside a candidate `hold` loop.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoopAccessRangeMir {
    pub range_id: u32,
    pub base_vreg: VReg,
    pub offset_vreg: Option<VReg>,
    pub stride: u64,
    pub access_width: u64,
    pub is_written: bool,
    pub is_secret_offset: bool,
}

/// Complete detection plan for loop scalar cell-holding (`hold`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CellHoldPlan {
    pub loop_ordinal: usize,
    pub preheader_block: BlockId,
    pub header_block: BlockId,
    pub body_block: BlockId,
    pub exit_block: BlockId,
    pub iter_vreg: VReg,
    pub count_vreg: VReg,
    pub cells: Vec<HeldScalarCell>,
    pub ranges: Vec<LoopAccessRangeMir>,
    pub guard_pairs: Vec<(usize, usize)>,
    pub alias_branch_disabled_for_ct: bool,
}

/// Untrusted summary report produced by [`apply_loop_cell_holding`] (`execution_admitted: false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CellHoldReport {
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub loop_ordinal: usize,
    pub held_cells: Vec<HeldScalarCell>,
    pub guarded_ranges: Vec<LoopAccessRangeMir>,
    pub alias_guard_pairs: usize,
    pub pre_wrap_guard_emitted: bool,
    pub alias_branch_disabled_for_ct: bool,
    pub eliminated_loop_loads: usize,
    pub eliminated_loop_stores: usize,
    pub required_isa: IsaRequirement,
    pub cpuid_features: Vec<&'static str>,
}

/// Detect whether `func` contains a counted inner loop with loop-invariant RAM scalar cells
/// eligible for Rattle-style register promotion (`hold`) guarded by pre-wrap `wide/apart` checks.
pub fn detect_holdable_loop_cells(
    func: &MirFunc,
    ct_class: KernelCtClass,
    secret_vregs: &BTreeSet<VReg>,
) -> Option<CellHoldPlan> {
    let (_succs, preds) = func.cfg_edges();

    for lp in &func.loops {
        if lp.body_blocks.len() != 1
            || lp.body_entry_block != lp.latch_block
            || !lp.body_blocks.contains(&lp.body_entry_block)
        {
            continue;
        }
        let hdr_id = lp.header_block;
        let body_id = lp.body_entry_block;
        let exit_id = lp.exit_block;

        // Require a single outside preheader unconditionally jumping to `hdr_id` with no block params.
        let outside_preds: Vec<BlockId> = preds[hdr_id.index()]
            .iter()
            .copied()
            .filter(|&p| p != body_id && !lp.body_blocks.contains(&p))
            .collect();
        if outside_preds.len() != 1 {
            continue;
        }
        let preheader_id = outside_preds[0];
        let pre_blk = func.blocks.get(preheader_id.index())?;
        let hdr_blk = func.blocks.get(hdr_id.index())?;
        let body_blk = func.blocks.get(body_id.index())?;
        let exit_blk = func.blocks.get(exit_id.index())?;

        if !hdr_blk.params.is_empty()
            || !body_blk.params.is_empty()
            || !exit_blk.params.is_empty()
        {
            continue;
        }
        match &pre_blk.terminator {
            MirTerminator::Jump(edge) if edge.target == hdr_id && edge.args.is_empty() => {}
            _ => continue,
        }
        match &hdr_blk.terminator {
            MirTerminator::CondBranch {
                cond: _,
                then_edge,
                else_edge,
            } if then_edge.target == body_id
                && then_edge.args.is_empty()
                && else_edge.target == exit_id
                && else_edge.args.is_empty() => {}
            _ => continue,
        }
        match &body_blk.terminator {
            MirTerminator::Jump(edge) if edge.target == hdr_id && edge.args.is_empty() => {}
            _ => continue,
        }

        // Collect all vregs mutated inside the loop header or body.
        let mut loop_mutated: BTreeSet<VReg> = BTreeSet::new();
        loop_mutated.insert(lp.iter_vreg);
        let mut has_disqualifying_inst = false;
        for inst in hdr_blk.insts.iter().chain(body_blk.insts.iter()) {
            if let Some(d) = inst.def() {
                loop_mutated.insert(d);
            }
            match inst {
                MirInst::Call { .. } | MirInst::BoundsCheck { .. } => {
                    has_disqualifying_inst = true;
                }
                MirInst::Load {
                    region: MirMemRegion::MmioVolatile,
                    ..
                }
                | MirInst::Store {
                    region: MirMemRegion::MmioVolatile,
                    ..
                } => {
                    has_disqualifying_inst = true;
                }
                _ => {}
            }
        }
        if has_disqualifying_inst || loop_mutated.contains(&lp.count_vreg) {
            continue;
        }

        // Track simple affine stride expressions `v = iter * C` or `v = iter << S` in `body_blk`,
        // plus constants defined before or inside the body.
        let mut known_consts: BTreeMap<VReg, u64> = BTreeMap::new();
        for inst in &pre_blk.insts {
            if let MirInst::Const { dst, imm } = *inst {
                if !loop_mutated.contains(&dst) {
                    known_consts.insert(dst, imm);
                }
            }
        }
        let mut affine_strides: BTreeMap<VReg, u64> = BTreeMap::new();
        let mut iter_updated = false;
        let mut valid_body = true;

        // Track unique cells keyed by `(base_vreg, idx_vreg, width, endian)` and all access ranges.
        let mut cell_map: BTreeMap<(VReg, VReg, MirWidth, MirEndian), usize> = BTreeMap::new();
        let mut cells: Vec<HeldScalarCell> = Vec::new();
        let mut range_map: BTreeMap<(VReg, Option<VReg>, u64, u64), usize> = BTreeMap::new();
        let mut ranges: Vec<LoopAccessRangeMir> = Vec::new();

        for inst in &body_blk.insts {
            match *inst {
                MirInst::Const { dst, imm } => {
                    known_consts.insert(dst, imm);
                    affine_strides.remove(&dst);
                }
                MirInst::Copy { dst, src } => {
                    if let Some(&c) = known_consts.get(&src) {
                        known_consts.insert(dst, c);
                    } else {
                        known_consts.remove(&dst);
                    }
                    if let Some(&st) = affine_strides.get(&src) {
                        affine_strides.insert(dst, st);
                    } else {
                        affine_strides.remove(&dst);
                    }
                }
                MirInst::BinOp { op, dst, lhs, rhs } => {
                    known_consts.remove(&dst);
                    affine_strides.remove(&dst);
                    if dst == lp.iter_vreg {
                        let is_inc1 = op == MirBinOp::Add
                            && ((lhs == lp.iter_vreg && known_consts.get(&rhs) == Some(&1))
                                || (rhs == lp.iter_vreg && known_consts.get(&lhs) == Some(&1)));
                        if !is_inc1 || iter_updated {
                            valid_body = false;
                            break;
                        }
                        iter_updated = true;
                        continue;
                    }
                    if !iter_updated {
                        if op == MirBinOp::Shl && lhs == lp.iter_vreg {
                            if let Some(&sh) = known_consts.get(&rhs) {
                                if sh <= 20 {
                                    affine_strides.insert(dst, 1u64 << sh);
                                }
                            }
                        } else if op == MirBinOp::Mul {
                            if lhs == lp.iter_vreg {
                                if let Some(&c) = known_consts.get(&rhs) {
                                    if c <= MAX_PREWRAP_STRIDE {
                                        affine_strides.insert(dst, c);
                                    }
                                }
                            } else if rhs == lp.iter_vreg {
                                if let Some(&c) = known_consts.get(&lhs) {
                                    if c <= MAX_PREWRAP_STRIDE {
                                        affine_strides.insert(dst, c);
                                    }
                                }
                            }
                        }
                    }
                }
                MirInst::UnaryOp { dst, .. } => {
                    known_consts.remove(&dst);
                    affine_strides.remove(&dst);
                }
                MirInst::Load {
                    region: MirMemRegion::Ram,
                    width,
                    endian,
                    dst,
                    base,
                    idx,
                } => {
                    known_consts.remove(&dst);
                    affine_strides.remove(&dst);
                    if loop_mutated.contains(&base) {
                        valid_body = false;
                        break;
                    }
                    let is_sec = secret_vregs.contains(&base)
                        || secret_vregs.contains(&idx)
                        || secret_vregs.contains(&lp.count_vreg);
                    if !loop_mutated.contains(&idx) {
                        let key = (base, idx, width, endian);
                        if let Some(&c_idx) = cell_map.get(&key) {
                            cells[c_idx].is_loaded = true;
                            cells[c_idx].is_secret_offset |= is_sec;
                        } else {
                            let cid = cells.len() as u32;
                            cell_map.insert(key, cells.len());
                            cells.push(HeldScalarCell {
                                cell_id: cid,
                                base_vreg: base,
                                idx_vreg: idx,
                                width,
                                endian,
                                is_loaded: true,
                                is_stored: false,
                                is_secret_offset: is_sec,
                                promoted_vreg: None,
                            });
                        }
                        let rkey = (base, Some(idx), 0u64, width.byte_len() as u64);
                        if let Some(&r_idx) = range_map.get(&rkey) {
                            ranges[r_idx].is_secret_offset |= is_sec;
                        } else {
                            let rid = ranges.len() as u32;
                            range_map.insert(rkey, ranges.len());
                            ranges.push(LoopAccessRangeMir {
                                range_id: rid,
                                base_vreg: base,
                                offset_vreg: Some(idx),
                                stride: 0,
                                access_width: width.byte_len() as u64,
                                is_written: false,
                                is_secret_offset: is_sec,
                            });
                        }
                    } else if let Some(&stride) = affine_strides.get(&idx) {
                        let rkey = (base, None, stride, width.byte_len() as u64);
                        if let Some(&r_idx) = range_map.get(&rkey) {
                            ranges[r_idx].is_secret_offset |= is_sec;
                        } else {
                            let rid = ranges.len() as u32;
                            range_map.insert(rkey, ranges.len());
                            ranges.push(LoopAccessRangeMir {
                                range_id: rid,
                                base_vreg: base,
                                offset_vreg: None,
                                stride,
                                access_width: width.byte_len() as u64,
                                is_written: false,
                                is_secret_offset: is_sec,
                            });
                        }
                    } else {
                        valid_body = false;
                        break;
                    }
                }
                MirInst::Store {
                    region: MirMemRegion::Ram,
                    width,
                    endian,
                    base,
                    idx,
                    val: _,
                } => {
                    if loop_mutated.contains(&base) {
                        valid_body = false;
                        break;
                    }
                    let is_sec = secret_vregs.contains(&base)
                        || secret_vregs.contains(&idx)
                        || secret_vregs.contains(&lp.count_vreg);
                    if !loop_mutated.contains(&idx) {
                        let key = (base, idx, width, endian);
                        if let Some(&c_idx) = cell_map.get(&key) {
                            cells[c_idx].is_stored = true;
                            cells[c_idx].is_secret_offset |= is_sec;
                        } else {
                            let cid = cells.len() as u32;
                            cell_map.insert(key, cells.len());
                            cells.push(HeldScalarCell {
                                cell_id: cid,
                                base_vreg: base,
                                idx_vreg: idx,
                                width,
                                endian,
                                is_loaded: false,
                                is_stored: true,
                                is_secret_offset: is_sec,
                                promoted_vreg: None,
                            });
                        }
                        let rkey = (base, Some(idx), 0u64, width.byte_len() as u64);
                        if let Some(&r_idx) = range_map.get(&rkey) {
                            ranges[r_idx].is_written = true;
                            ranges[r_idx].is_secret_offset |= is_sec;
                        } else {
                            let rid = ranges.len() as u32;
                            range_map.insert(rkey, ranges.len());
                            ranges.push(LoopAccessRangeMir {
                                range_id: rid,
                                base_vreg: base,
                                offset_vreg: Some(idx),
                                stride: 0,
                                access_width: width.byte_len() as u64,
                                is_written: true,
                                is_secret_offset: is_sec,
                            });
                        }
                    } else if let Some(&stride) = affine_strides.get(&idx) {
                        let rkey = (base, None, stride, width.byte_len() as u64);
                        if let Some(&r_idx) = range_map.get(&rkey) {
                            ranges[r_idx].is_written = true;
                            ranges[r_idx].is_secret_offset |= is_sec;
                        } else {
                            let rid = ranges.len() as u32;
                            range_map.insert(rkey, ranges.len());
                            ranges.push(LoopAccessRangeMir {
                                range_id: rid,
                                base_vreg: base,
                                offset_vreg: None,
                                stride,
                                access_width: width.byte_len() as u64,
                                is_written: true,
                                is_secret_offset: is_sec,
                            });
                        }
                    } else {
                        valid_body = false;
                        break;
                    }
                }
                MirInst::Nop => {}
                MirInst::Load { .. }
                | MirInst::Store { .. }
                | MirInst::BoundsCheck { .. }
                | MirInst::Call { .. } => {
                    valid_body = false;
                    break;
                }
            }
        }

        if !valid_body || !iter_updated || cells.is_empty() || cells.len() > MAX_HELD_SCALAR_CELLS {
            continue;
        }

        // Reject mixed widths/endians at the exact same `(base, idx)` to prevent partial-cell aliasing.
        let mut base_idx_seen: BTreeMap<(VReg, VReg), (MirWidth, MirEndian)> = BTreeMap::new();
        let mut cell_conflict = false;
        for c in &cells {
            if let Some(&(w, e)) = base_idx_seen.get(&(c.base_vreg, c.idx_vreg)) {
                if w != c.width || e != c.endian {
                    cell_conflict = true;
                    break;
                }
            } else {
                base_idx_seen.insert((c.base_vreg, c.idx_vreg), (c.width, c.endian));
            }
        }
        if cell_conflict {
            continue;
        }

        // Collect every required `(a, b)` alias guard pair: one is a cell (`stride == 0`) and at
        // least one is written (exact Rattle `hold.rt` `needs_test` rule).
        let mut guard_pairs = Vec::new();
        for i in 0..ranges.len() {
            for j in (i + 1)..ranges.len() {
                if (ranges[i].stride == 0 || ranges[j].stride == 0)
                    && (ranges[i].is_written || ranges[j].is_written)
                {
                    guard_pairs.push((i, j));
                }
            }
        }
        if guard_pairs.len() > MAX_ALIAS_GUARD_PAIRS {
            continue;
        }

        // Constant-time guard: disable runtime alias branching if `ConstantTime` and any guard
        // pair depends on a secret offset/pointer/count.
        let alias_branch_disabled_for_ct = ct_class == KernelCtClass::ConstantTime
            && guard_pairs
                .iter()
                .any(|&(i, j)| ranges[i].is_secret_offset || ranges[j].is_secret_offset);

        return Some(CellHoldPlan {
            loop_ordinal: lp.ordinal,
            preheader_block: preheader_id,
            header_block: hdr_id,
            body_block: body_id,
            exit_block: exit_id,
            iter_vreg: lp.iter_vreg,
            count_vreg: lp.count_vreg,
            cells,
            ranges,
            guard_pairs,
            alias_branch_disabled_for_ct,
        });
    }

    None
}

fn alloc_mir_vreg(func: &mut MirFunc) -> Result<VReg, SharedRaError> {
    if func.num_vregs >= MAX_MIR_VREGS {
        return Err(SharedRaError::InvalidMir {
            detail: format!("vreg count exceeds MAX_MIR_VREGS ({MAX_MIR_VREGS})"),
        });
    }
    let v = VReg(func.num_vregs);
    func.vreg_classes.push(RegClass::Gpr);
    func.num_vregs += 1;
    Ok(v)
}

fn alloc_mir_block(func: &mut MirFunc, loop_depth: u32) -> Result<BlockId, SharedRaError> {
    if func.blocks.len() >= MAX_MIR_BLOCKS as usize {
        return Err(SharedRaError::InvalidMir {
            detail: format!("block count exceeds MAX_MIR_BLOCKS ({MAX_MIR_BLOCKS})"),
        });
    }
    let id = BlockId(func.blocks.len() as u32);
    func.blocks.push(MirBlock {
        id,
        params: Vec::new(),
        insts: Vec::new(),
        terminator: MirTerminator::Trap { code: 0 },
        loop_depth,
    });
    Ok(id)
}

fn width_truncation_mask(w: MirWidth) -> Option<u64> {
    match w {
        MirWidth::U8 => Some(0xFF),
        MirWidth::U16 => Some(0xFFFF),
        MirWidth::U32 => Some(0xFFFF_FFFF),
        MirWidth::U64 => None,
    }
}

/// Apply Rattle-inspired loop scalar cell-holding (`hold`) with multi-range **pre-wrap
/// mathematical** non-overlap guards (`wide/apart`) directly to a [`MirFunc`].
///
/// - Guards `count > 0` (preventing spurious prologue loads / epilogue stores on 0-trip loops)
///   and `count <= MAX_PREWRAP_TRIP_COUNT` BEFORE any address span multiplication.
/// - Checks `offset <= u64::MAX - base` and `span <= u64::MAX - start` BEFORE adding, then checks
///   pairwise `end_a <= start_b || end_b <= start_a`; falls back to the exact original scalar loop
///   whenever overlapping or wrap-unsafe.
/// - On `KernelCtClass::ConstantTime` with secret-dependent alias offsets, disables runtime alias
///   branching fail-closed and returns `func` unchanged with `alias_branch_disabled_for_ct: true`.
pub fn apply_loop_cell_holding(
    func: &MirFunc,
    ct_class: KernelCtClass,
    secret_vregs: &BTreeSet<VReg>,
) -> Result<(MirFunc, CellHoldReport), SharedRaError> {
    func.validate()?;
    let Some(plan) = detect_holdable_loop_cells(func, ct_class, secret_vregs) else {
        return Ok((
            func.clone(),
            CellHoldReport {
                trust_role: "untrusted_compiler_zero_lean_emission",
                execution_admitted: false,
                loop_ordinal: 0,
                held_cells: Vec::new(),
                guarded_ranges: Vec::new(),
                alias_guard_pairs: 0,
                pre_wrap_guard_emitted: false,
                alias_branch_disabled_for_ct: false,
                eliminated_loop_loads: 0,
                eliminated_loop_stores: 0,
                required_isa: IsaRequirement::BaselineX86_64,
                cpuid_features: cpuid_features_for_isa(IsaRequirement::BaselineX86_64),
            },
        ));
    };

    if plan.alias_branch_disabled_for_ct {
        return Ok((
            func.clone(),
            CellHoldReport {
                trust_role: "untrusted_compiler_zero_lean_emission",
                execution_admitted: false,
                loop_ordinal: plan.loop_ordinal,
                held_cells: Vec::new(),
                guarded_ranges: plan.ranges,
                alias_guard_pairs: plan.guard_pairs.len(),
                pre_wrap_guard_emitted: false,
                alias_branch_disabled_for_ct: true,
                eliminated_loop_loads: 0,
                eliminated_loop_stores: 0,
                required_isa: IsaRequirement::BaselineX86_64,
                cpuid_features: cpuid_features_for_isa(IsaRequirement::BaselineX86_64),
            },
        ));
    }

    let mut out = func.clone();
    let outer_depth = out.blocks[plan.preheader_block.index()].loop_depth;
    let inner_depth = out.blocks[plan.header_block.index()].loop_depth;

    // Allocate fast-path blocks: prologue -> fast_hdr -> fast_body -> fast_epilogue -> exit.
    // Original `plan.header_block` + `plan.body_block` stay untouched as the exact fallback loop!
    let fast_prologue = alloc_mir_block(&mut out, outer_depth)?;
    let fast_hdr = alloc_mir_block(&mut out, inner_depth)?;
    let fast_body = alloc_mir_block(&mut out, inner_depth)?;
    let fast_epilogue = alloc_mir_block(&mut out, outer_depth)?;
    let fallback_hdr = plan.header_block;

    // Start building pre-wrap guard chain right after `plan.preheader_block`.
    let guard_entry = alloc_mir_block(&mut out, outer_depth)?;
    out.blocks[plan.preheader_block.index()].terminator =
        MirTerminator::Jump(BlockArgEdge::plain(guard_entry));

    // Guard 1: `count == 0` -> jump directly to `plan.exit_block` (zero spurious memory access!).
    let mut cur_blk = guard_entry;
    let zero_v = alloc_mir_vreg(&mut out)?;
    let count_pos_v = alloc_mir_vreg(&mut out)?;
    let check_cap_blk = alloc_mir_block(&mut out, outer_depth)?;
    out.blocks[cur_blk.index()].insts.push(MirInst::Const {
        dst: zero_v,
        imm: 0,
    });
    out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
        op: MirBinOp::Ne,
        dst: count_pos_v,
        lhs: plan.count_vreg,
        rhs: zero_v,
    });
    out.blocks[cur_blk.index()].terminator = MirTerminator::CondBranch {
        cond: count_pos_v,
        then_edge: BlockArgEdge::plain(check_cap_blk),
        else_edge: BlockArgEdge::plain(plan.exit_block),
    };
    cur_blk = check_cap_blk;

    // Guard 2: `count <= MAX_PREWRAP_TRIP_COUNT`, else branch to fallback scalar loop.
    let max_trips_v = alloc_mir_vreg(&mut out)?;
    let cap_ok_v = alloc_mir_vreg(&mut out)?;
    let after_cap_blk = alloc_mir_block(&mut out, outer_depth)?;
    out.blocks[cur_blk.index()].insts.push(MirInst::Const {
        dst: max_trips_v,
        imm: MAX_PREWRAP_TRIP_COUNT,
    });
    out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
        op: MirBinOp::Ule,
        dst: cap_ok_v,
        lhs: plan.count_vreg,
        rhs: max_trips_v,
    });
    out.blocks[cur_blk.index()].terminator = MirTerminator::CondBranch {
        cond: cap_ok_v,
        then_edge: BlockArgEdge::plain(after_cap_blk),
        else_edge: BlockArgEdge::plain(fallback_hdr),
    };
    cur_blk = after_cap_blk;

    // Guard 3: Pre-wrap mathematical `[start_i, end_i)` bounds & pairwise non-overlap checks.
    let mut needed_ranges: BTreeSet<usize> = BTreeSet::new();
    for &(i, j) in &plan.guard_pairs {
        needed_ranges.insert(i);
        needed_ranges.insert(j);
    }

    let mut range_bounds: BTreeMap<usize, (VReg, VReg)> = BTreeMap::new();
    let max_u64_v = alloc_mir_vreg(&mut out)?;
    let one_v = alloc_mir_vreg(&mut out)?;
    let fewer_v = alloc_mir_vreg(&mut out)?;
    if !needed_ranges.is_empty() {
        out.blocks[cur_blk.index()].insts.push(MirInst::Const {
            dst: max_u64_v,
            imm: u64::MAX,
        });
        out.blocks[cur_blk.index()].insts.push(MirInst::Const {
            dst: one_v,
            imm: 1,
        });
        out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
            op: MirBinOp::Sub,
            dst: fewer_v,
            lhs: plan.count_vreg,
            rhs: one_v,
        });
    }

    for &r_idx in &needed_ranges {
        let r = &plan.ranges[r_idx];
        // Pre-wrap check on `base + offset`: `offset <= u64::MAX - base` BEFORE adding.
        let start_v = if let Some(off_v) = r.offset_vreg {
            let rem_base = alloc_mir_vreg(&mut out)?;
            let off_ok = alloc_mir_vreg(&mut out)?;
            let next_blk = alloc_mir_block(&mut out, outer_depth)?;
            out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
                op: MirBinOp::Sub,
                dst: rem_base,
                lhs: max_u64_v,
                rhs: r.base_vreg,
            });
            out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
                op: MirBinOp::Ule,
                dst: off_ok,
                lhs: off_v,
                rhs: rem_base,
            });
            out.blocks[cur_blk.index()].terminator = MirTerminator::CondBranch {
                cond: off_ok,
                then_edge: BlockArgEdge::plain(next_blk),
                else_edge: BlockArgEdge::plain(fallback_hdr),
            };
            cur_blk = next_blk;

            let s_v = alloc_mir_vreg(&mut out)?;
            out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
                op: MirBinOp::Add,
                dst: s_v,
                lhs: r.base_vreg,
                rhs: off_v,
            });
            s_v
        } else {
            r.base_vreg
        };

        // Compute wrap-free `span = (count - 1) * stride + access_width`.
        let span_v = alloc_mir_vreg(&mut out)?;
        if r.stride == 0 {
            out.blocks[cur_blk.index()].insts.push(MirInst::Const {
                dst: span_v,
                imm: r.access_width,
            });
        } else {
            let stride_v = alloc_mir_vreg(&mut out)?;
            let reach_v = alloc_mir_vreg(&mut out)?;
            let width_v = alloc_mir_vreg(&mut out)?;
            out.blocks[cur_blk.index()].insts.push(MirInst::Const {
                dst: stride_v,
                imm: r.stride,
            });
            out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
                op: MirBinOp::Mul,
                dst: reach_v,
                lhs: fewer_v,
                rhs: stride_v,
            });
            out.blocks[cur_blk.index()].insts.push(MirInst::Const {
                dst: width_v,
                imm: r.access_width,
            });
            out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
                op: MirBinOp::Add,
                dst: span_v,
                lhs: reach_v,
                rhs: width_v,
            });
        }

        // Pre-wrap check on `start + span`: `span <= u64::MAX - start` BEFORE adding.
        let rem_start = alloc_mir_vreg(&mut out)?;
        let span_ok = alloc_mir_vreg(&mut out)?;
        let next_blk = alloc_mir_block(&mut out, outer_depth)?;
        out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
            op: MirBinOp::Sub,
            dst: rem_start,
            lhs: max_u64_v,
            rhs: start_v,
        });
        out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
            op: MirBinOp::Ule,
            dst: span_ok,
            lhs: span_v,
            rhs: rem_start,
        });
        out.blocks[cur_blk.index()].terminator = MirTerminator::CondBranch {
            cond: span_ok,
            then_edge: BlockArgEdge::plain(next_blk),
            else_edge: BlockArgEdge::plain(fallback_hdr),
        };
        cur_blk = next_blk;

        let end_v = alloc_mir_vreg(&mut out)?;
        out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
            op: MirBinOp::Add,
            dst: end_v,
            lhs: start_v,
            rhs: span_v,
        });
        range_bounds.insert(r_idx, (start_v, end_v));
    }

    // Pairwise disjointness checks: `end_a <= start_b || end_b <= start_a`.
    for &(i, j) in &plan.guard_pairs {
        let (start_a, end_a) = range_bounds[&i];
        let (start_b, end_b) = range_bounds[&j];
        let a_before_b = alloc_mir_vreg(&mut out)?;
        let b_before_a = alloc_mir_vreg(&mut out)?;
        let apart_ok = alloc_mir_vreg(&mut out)?;
        let next_blk = alloc_mir_block(&mut out, outer_depth)?;
        out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
            op: MirBinOp::Ule,
            dst: a_before_b,
            lhs: end_a,
            rhs: start_b,
        });
        out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
            op: MirBinOp::Ule,
            dst: b_before_a,
            lhs: end_b,
            rhs: start_a,
        });
        out.blocks[cur_blk.index()].insts.push(MirInst::BinOp {
            op: MirBinOp::Bor,
            dst: apart_ok,
            lhs: a_before_b,
            rhs: b_before_a,
        });
        out.blocks[cur_blk.index()].terminator = MirTerminator::CondBranch {
            cond: apart_ok,
            then_edge: BlockArgEdge::plain(next_blk),
            else_edge: BlockArgEdge::plain(fallback_hdr),
        };
        cur_blk = next_blk;
    }

    // All pre-wrap guards passed! Enter `fast_prologue`.
    out.blocks[cur_blk.index()].terminator = MirTerminator::Jump(BlockArgEdge::plain(fast_prologue));

    // Allocate promoted register VReg per held cell and emit clean prologue loads & epilogue stores.
    let mut held_cells = plan.cells;
    let mut cell_lookup: BTreeMap<(VReg, VReg, MirWidth, MirEndian), (VReg, MirWidth)> =
        BTreeMap::new();
    for cell in &mut held_cells {
        let promoted = alloc_mir_vreg(&mut out)?;
        cell.promoted_vreg = Some(promoted);
        cell_lookup.insert(
            (cell.base_vreg, cell.idx_vreg, cell.width, cell.endian),
            (promoted, cell.width),
        );
        if cell.is_loaded {
            out.blocks[fast_prologue.index()].insts.push(MirInst::Load {
                region: MirMemRegion::Ram,
                width: cell.width,
                endian: cell.endian,
                dst: promoted,
                base: cell.base_vreg,
                idx: cell.idx_vreg,
            });
        }
        if cell.is_stored {
            out.blocks[fast_epilogue.index()].insts.push(MirInst::Store {
                region: MirMemRegion::Ram,
                width: cell.width,
                endian: cell.endian,
                base: cell.base_vreg,
                idx: cell.idx_vreg,
                val: promoted,
            });
        }
    }
    out.blocks[fast_prologue.index()].insts.push(MirInst::Const {
        dst: plan.iter_vreg,
        imm: 0,
    });
    out.blocks[fast_prologue.index()].terminator = MirTerminator::Jump(BlockArgEdge::plain(fast_hdr));
    out.blocks[fast_epilogue.index()].terminator =
        MirTerminator::Jump(BlockArgEdge::plain(plan.exit_block));

    // Populate `fast_hdr` as a copy of the original loop header targeting `fast_body` / `fast_epilogue`.
    let orig_hdr_insts = out.blocks[plan.header_block.index()].insts.clone();
    let orig_hdr_cond = match out.blocks[plan.header_block.index()].terminator {
        MirTerminator::CondBranch { cond, .. } => cond,
        _ => {
            return Err(SharedRaError::InvalidMir {
                detail: "cell-hold header missing CondBranch".to_string(),
            })
        }
    };
    out.blocks[fast_hdr.index()].insts = orig_hdr_insts;
    out.blocks[fast_hdr.index()].terminator = MirTerminator::CondBranch {
        cond: orig_hdr_cond,
        then_edge: BlockArgEdge::plain(fast_body),
        else_edge: BlockArgEdge::plain(fast_epilogue),
    };

    // Populate `fast_body`, replacing held-cell Loads/Stores with pure register Copies (with
    // exact width masking for sub-64-bit stores).
    let orig_body_insts = out.blocks[plan.body_block.index()].insts.clone();
    let mut eliminated_loop_loads = 0usize;
    let mut eliminated_loop_stores = 0usize;
    for inst in orig_body_insts {
        match inst {
            MirInst::Load {
                region: MirMemRegion::Ram,
                width,
                endian,
                dst,
                base,
                idx,
            } => {
                if let Some(&(promoted, _)) = cell_lookup.get(&(base, idx, width, endian)) {
                    out.blocks[fast_body.index()].insts.push(MirInst::Copy {
                        dst,
                        src: promoted,
                    });
                    eliminated_loop_loads = eliminated_loop_loads.saturating_add(1);
                } else {
                    out.blocks[fast_body.index()].insts.push(MirInst::Load {
                        region: MirMemRegion::Ram,
                        width,
                        endian,
                        dst,
                        base,
                        idx,
                    });
                }
            }
            MirInst::Store {
                region: MirMemRegion::Ram,
                width,
                endian,
                base,
                idx,
                val,
            } => {
                if let Some(&(promoted, w)) = cell_lookup.get(&(base, idx, width, endian)) {
                    if let Some(mask) = width_truncation_mask(w) {
                        let mask_v = alloc_mir_vreg(&mut out)?;
                        out.blocks[fast_body.index()].insts.push(MirInst::Const {
                            dst: mask_v,
                            imm: mask,
                        });
                        out.blocks[fast_body.index()].insts.push(MirInst::BinOp {
                            op: MirBinOp::Band,
                            dst: promoted,
                            lhs: val,
                            rhs: mask_v,
                        });
                    } else {
                        out.blocks[fast_body.index()].insts.push(MirInst::Copy {
                            dst: promoted,
                            src: val,
                        });
                    }
                    eliminated_loop_stores = eliminated_loop_stores.saturating_add(1);
                } else {
                    out.blocks[fast_body.index()].insts.push(MirInst::Store {
                        region: MirMemRegion::Ram,
                        width,
                        endian,
                        base,
                        idx,
                        val,
                    });
                }
            }
            other => out.blocks[fast_body.index()].insts.push(other),
        }
    }
    out.blocks[fast_body.index()].terminator = MirTerminator::Jump(BlockArgEdge::plain(fast_hdr));

    // Register the new fast loop in `out.loops` so liveness & region-tree DP recognize its back-edge.
    let mut fast_body_blocks = BTreeSet::new();
    fast_body_blocks.insert(fast_body);
    let fast_ordinal = out.loops.len();
    let orig_meta = &func.loops[plan.loop_ordinal];
    out.loops.push(MirLoopMeta {
        ordinal: fast_ordinal,
        header_block: fast_hdr,
        body_entry_block: fast_body,
        latch_block: fast_body,
        exit_block: fast_epilogue,
        iter_vreg: orig_meta.iter_vreg,
        count_vreg: orig_meta.count_vreg,
        iter_slot: orig_meta.iter_slot,
        count_slot: orig_meta.count_slot,
        body_blocks: fast_body_blocks,
    });

    out.validate()?;

    Ok((
        out,
        CellHoldReport {
            trust_role: "untrusted_compiler_zero_lean_emission",
            execution_admitted: false,
            loop_ordinal: plan.loop_ordinal,
            held_cells,
            guarded_ranges: plan.ranges,
            alias_guard_pairs: plan.guard_pairs.len(),
            pre_wrap_guard_emitted: true,
            alias_branch_disabled_for_ct: false,
            eliminated_loop_loads,
            eliminated_loop_stores,
            required_isa: IsaRequirement::BaselineX86_64,
            cpuid_features: cpuid_features_for_isa(IsaRequirement::BaselineX86_64),
        },
    ))
}

/// Apply loop scalar cell-holding (`hold`) + pre-wrap mathematical alias guards and lower the
/// resulting MIR to x86-64 machine code via [`X86_64BackendKit`], updating `report.required_isa`
/// and `report.cpuid_features` directly from the decoded emitted instructions.
pub fn compile_mir_cell_held_x86_64(
    func: &MirFunc,
    policy: RegAllocPolicy,
    ct_class: KernelCtClass,
    secret_vregs: &BTreeSet<VReg>,
) -> Result<(LoweredMachineCode, CellHoldReport), SharedRaError> {
    let (held_mir, mut report) = apply_loop_cell_holding(func, ct_class, secret_vregs)?;
    let kit = X86_64BackendKit;
    let lowered = compile_mir_with_kit(&held_mir, &kit, policy, None)?;
    let required_isa = derive_simd_bytes_required_isa(&lowered.text_bytes)?;
    report.required_isa = required_isa;
    report.cpuid_features = cpuid_features_for_isa(required_isa);
    Ok((lowered, report))
}
