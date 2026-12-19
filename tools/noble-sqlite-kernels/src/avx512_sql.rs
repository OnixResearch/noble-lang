#![forbid(unsafe_code)]
//! Raw-dog position-independent x86-64 & AVX-512F SQLite hot-path kernel emitters.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, zero `unsafe`, zero `.rodata`, zero RIP-relative
//! relocations, zero stack usage, zero callee-saved GPR clobbers). Callee-saved GPRs
//! (`rbx, rbp, r12..r15`) and `rsp` are unrepresentable by construction in [`CallerGpr`].
//!
//! Emitted kernels (System V AMD64 ABI):
//! 1. [`emit_sql_filter_sum_avx512`]:
//!    `fn(ptr: *const i64, len: u64, lo: i64, hi: i64, out_count_sum: *mut i64) -> u64`
//!    4x8 = 32 `i64`/iter AVX-512F masked compare (`vpcmpq`) + masked accumulate (`vpaddq`/`vpsubq`)
//!    + 8-wide tail + scalar tail. Zero `k -> GPR` domain crossings in the hot loop.
//! 2. [`emit_sql_btree_bsearch_x86`]:
//!    `fn(keys: *const i64, len: u64, target: i64) -> i64`
//!    Branchless `cmovl`/`cmovge` lower-bound binary search returning index `pos` if found or
//!    `-(insert_pos + 1)` (`~insert_pos`) if absent.
//! 3. [`emit_sql_varint_batch_x86`]:
//!    `fn(src: *const u8, src_len: u64, dst: *mut u64, max_vals: u64) -> u64`
//!    Fast-path 1-byte (`< 0x80`) + full SQLite3 9-byte big-endian varint batch decoder,
//!    fail-closed on truncated input without OOB reads or partial writes.
//! 4. [`emit_sql_wal_checksum_x86`]:
//!    `fn(data: *const u32, pairs: u64, s0_in: u32, s1_in: u32, out_s0_s1: *mut u32) -> u64`
//!    Unrolled 4x SQLite3 WAL cumulative little-endian checksum (`0x377f0682`) achieving the
//!    2-cycle/pair serial-recurrence critical-path floor via parallel load + 3-op `lea`.
//!
//! Every emitted byte stream is independently proved in pure Lean 4.35 in
//! `verification/gpu-lower/proofs/NobleSqliteCoreByteProof.lean` (triple-kernel verified by
//! `nanoda_bin` 8 MiB stack, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`).

use serde::{Deserialize, Serialize};

/// Exact byte lengths of the 4 verified position-independent SQLite kernels.
pub const SQL_FILTER_SUM_AVX512_LEN: usize = 498;
pub const SQL_BTREE_BSEARCH_X86_LEN: usize = 86;
pub const SQL_VARINT_BATCH_X86_LEN: usize = 163;
pub const SQL_WAL_CHECKSUM_X86_LEN: usize = 150;

/// Canonical BLAKE3 digests of the 4 verified position-independent SQLite kernels.
pub const SQL_FILTER_SUM_AVX512_BLAKE3: &str =
    "e785e44333f82edd01f7c3b80522dc4653fab7818ea5bb593ae472aa35cbb0fb";
pub const SQL_BTREE_BSEARCH_X86_BLAKE3: &str =
    "64e72a8848d6f624bfe48e3275be1d2a620ba9e49c6982baed042198c321075b";
pub const SQL_VARINT_BATCH_X86_BLAKE3: &str =
    "60ad9db5fb2121454bdd983014978103c293cdaf3525822a8b286c1eb5049921";
pub const SQL_WAL_CHECKSUM_X86_BLAKE3: &str =
    "d59513ccb2e4689339bf94b0b854f1b8e2b20e2812271342056914880248b619";

/// Error returned by the typed x86-64 / AVX-512 SQLite kernel assembler.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SqlEmitError {
    UnboundLabel(usize),
    BranchOutOfRange { inst_idx: usize, rel: i64 },
    InvalidDisp64(i32),
    InvalidMaskReg(u8),
}

impl core::fmt::Display for SqlEmitError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::UnboundLabel(id) => write!(f, "E_SQL_EMIT_UNBOUND_LABEL: label {id} not bound"),
            Self::BranchOutOfRange { inst_idx, rel } => {
                write!(
                    f,
                    "E_SQL_EMIT_BRANCH_RANGE: instruction {inst_idx} rel32 {rel} out of i32 range"
                )
            }
            Self::InvalidDisp64(d) => {
                write!(f, "E_SQL_EMIT_DISP64: EVEX disp {d} not a valid 64-byte multiple")
            }
            Self::InvalidMaskReg(k) => {
                write!(f, "E_SQL_EMIT_MASK_REG: opmask k{k} out of range 0..=7")
            }
        }
    }
}

impl std::error::Error for SqlEmitError {}

/// ISA requirement classification for an emitted native SQLite kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SqlKernelIsa {
    X86_64Baseline,
    X86_64Avx512F,
}

impl SqlKernelIsa {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64Baseline => "x86_64-baseline",
            Self::X86_64Avx512F => "x86_64-avx512f-avx2",
        }
    }
}

/// Self-describing metadata + position-independent machine code for an emitted SQLite kernel.
///
/// Strictly untrusted data artifact (contains zero verification claims; independent proof lives in
/// `verification/gpu-lower/proofs/NobleSqliteCoreByteProof.lean`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EmittedSqlKernel {
    pub name: String,
    pub isa_required: SqlKernelIsa,
    pub static_stack_bound_bytes: usize,
    pub text_len: usize,
    pub text_blake3: String,
    #[serde(skip)]
    pub text_bytes: Vec<u8>,
}

/// Caller-saved x86-64 GPRs exclusively.
/// Callee-saved registers (`rbx, rbp, r12..r15`) and `rsp` are omitted so clobbering them is
/// unrepresentable by construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallerGpr {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
}

impl CallerGpr {
    const fn code(self) -> u8 {
        self as u8
    }

    const fn low3(self) -> u8 {
        self.code() & 7
    }

    const fn is_ext(self) -> bool {
        self.code() >= 8
    }
}

/// Vector registers `zmm0..zmm15` (and their `ymm`/`xmm` sub-views).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZmmReg {
    Z0 = 0,
    Z1 = 1,
    Z2 = 2,
    Z3 = 3,
    Z4 = 4,
    Z5 = 5,
    Z6 = 6,
    Z7 = 7,
    Z8 = 8,
    Z9 = 9,
    Z10 = 10,
    Z11 = 11,
    Z12 = 12,
    Z13 = 13,
    Z14 = 14,
}

impl ZmmReg {
    const fn code(self) -> u8 {
        self as u8
    }

    const fn low3(self) -> u8 {
        self.code() & 7
    }

    const fn is_ext(self) -> bool {
        self.code() >= 8
    }
}

/// AVX-512 opmask registers `k0..k7` (`k0` means unmasked).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opmask {
    K0 = 0,
    K1 = 1,
    K2 = 2,
    K3 = 3,
    K4 = 4,
}

impl Opmask {
    const fn code(self) -> u8 {
        self as u8
    }
}

/// x86-64 condition codes for `jcc` and `cmovcc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cond {
    /// Unsigned `<` (CF = 1).
    B = 0x2,
    /// Unsigned `>=` (CF = 0).
    Ae = 0x3,
    /// Equal / zero (ZF = 1).
    E = 0x4,
    /// Not equal / nonzero (ZF = 0).
    Ne = 0x5,
    /// Signed `<` (SF != OF).
    L = 0xC,
    /// Signed `>=` (SF == OF).
    Ge = 0xD,
    /// Signed `<=` (ZF = 1 || SF != OF).
    Le = 0xE,
    /// Signed `>` (ZF = 0 && SF == OF).
    G = 0xF,
}

impl Cond {
    const fn cc(self) -> u8 {
        self as u8
    }
}

/// Symbolic branch target label.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LabelId(usize);

/// Typed x86-64 + VEX + EVEX instruction set for all 4 native SQLite kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SqlInst {
    Ret,
    Vzeroupper,
    /// `xor r32, r32` (zero-extends to 64-bit)
    Xor32RR { dst: CallerGpr, src: CallerGpr },
    /// `mov r32, imm32` (zero-extends to 64-bit)
    Mov32Imm { dst: CallerGpr, imm: u32 },
    /// `mov r32, r32` (zero-extends to 64-bit)
    Mov32RR { dst: CallerGpr, src: CallerGpr },
    /// `mov r64, r64`
    Mov64RR { dst: CallerGpr, src: CallerGpr },
    /// `mov r64, [base + disp8]` (disp8 == 0 omits disp byte)
    Load64BaseDisp { dst: CallerGpr, base: CallerGpr, disp: i8 },
    /// `mov r64, [base + idx*8]`
    Load64Indexed8 { dst: CallerGpr, base: CallerGpr, idx: CallerGpr },
    /// `movzx r32, byte ptr [base + idx]`
    LoadU8Indexed1 { dst: CallerGpr, base: CallerGpr, idx: CallerGpr },
    /// `mov r32, dword ptr [base + disp8]` (zero-extends to 64-bit)
    LoadU32BaseDisp { dst: CallerGpr, base: CallerGpr, disp: i8 },
    /// `mov qword ptr [base + disp8], src`
    Store64BaseDisp { base: CallerGpr, disp: i8, src: CallerGpr },
    /// `mov qword ptr [base + idx*8], src`
    Store64Indexed8 { base: CallerGpr, idx: CallerGpr, src: CallerGpr },
    /// `mov dword ptr [base + disp8], src32`
    StoreU32BaseDisp { base: CallerGpr, disp: i8, src: CallerGpr },
    /// `add r32, dword ptr [base + disp8]`
    Add32MemDisp { dst: CallerGpr, base: CallerGpr, disp: i8 },
    /// `add r32, r32`
    Add32RR { dst: CallerGpr, src: CallerGpr },
    /// `lea r32, [base + idx]` (32-bit wrapping sum zero-extended to 64-bit)
    Lea32BaseIdx { dst: CallerGpr, base: CallerGpr, idx: CallerGpr },
    /// `lea r64, [base + disp8]`
    Lea64Disp8 { dst: CallerGpr, base: CallerGpr, disp: i8 },
    /// `add r64, r64`
    Add64RR { dst: CallerGpr, src: CallerGpr },
    /// `add r64, imm8`
    Add64Imm8 { dst: CallerGpr, imm: i8 },
    /// `add r64, imm32`
    Add64Imm32 { dst: CallerGpr, imm: i32 },
    /// `sub r64, r64`
    Sub64RR { dst: CallerGpr, src: CallerGpr },
    /// `sub r64, imm8`
    Sub64Imm8 { dst: CallerGpr, imm: i8 },
    /// `not r64`
    Not64 { dst: CallerGpr },
    /// `and r32, imm8` (zero-extends to 64-bit)
    And32Imm8 { dst: CallerGpr, imm: u8 },
    /// `or r64, r64`
    Or64RR { dst: CallerGpr, src: CallerGpr },
    /// `shl r64, imm8`
    Shl64Imm8 { dst: CallerGpr, imm: u8 },
    /// `shr r64, imm8`
    Shr64Imm8 { dst: CallerGpr, imm: u8 },
    /// `test r32, imm32` (uses `F7 /0 id` so any GPR works uniformly)
    Test32Imm32 { lhs: CallerGpr, imm: u32 },
    /// `test r64, r64`
    Test64RR { lhs: CallerGpr, rhs: CallerGpr },
    /// `cmp r64, r64`
    Cmp64RR { lhs: CallerGpr, rhs: CallerGpr },
    /// `cmp r64, imm8`
    Cmp64Imm8 { lhs: CallerGpr, imm: i8 },
    /// `cmovcc r64, r64`
    Cmov64RR { cond: Cond, dst: CallerGpr, src: CallerGpr },
    /// `jmp rel32` (`E9 rel32`)
    JmpRel32 { target: LabelId },
    /// `jcc rel32` (`0F 8x rel32`)
    JccRel32 { cond: Cond, target: LabelId },
    /// `vpbroadcastq zmm, r64` (AVX-512F)
    VpbroadcastqZmmGpr { dst: ZmmReg, src: CallerGpr },
    /// `vpxorq zmm, zmm, zmm` (AVX-512F)
    VpxorqZmm { dst: ZmmReg, src1: ZmmReg, src2: ZmmReg },
    /// `vpternlogq zmm, zmm, zmm, imm8` (AVX-512F)
    VpternlogqZmm { dst: ZmmReg, src1: ZmmReg, src2: ZmmReg, imm8: u8 },
    /// `vmovdqu64 zmm, [base + disp64]` (AVX-512F compressed disp8*64)
    Vmovdqu64Load { dst: ZmmReg, base: CallerGpr, disp_bytes: i32 },
    /// `vpcmpq k_dst {k_mask}, zmm_src1, zmm_src2, imm8` (AVX-512F)
    VpcmpqZmm {
        dst: Opmask,
        mask: Opmask,
        src1: ZmmReg,
        src2: ZmmReg,
        imm8: u8,
    },
    /// `vpaddq zmm_dst {k_mask}, zmm_src1, zmm_src2` (AVX-512F merge-masked)
    VpaddqZmmMasked {
        dst: ZmmReg,
        mask: Opmask,
        src1: ZmmReg,
        src2: ZmmReg,
    },
    /// `vpsubq zmm_dst {k_mask}, zmm_src1, zmm_src2` (AVX-512F merge-masked)
    VpsubqZmmMasked {
        dst: ZmmReg,
        mask: Opmask,
        src1: ZmmReg,
        src2: ZmmReg,
    },
    /// `vextracti64x4 ymm_dst, zmm_src, imm8` (AVX-512F)
    Vextracti64x4 { dst: ZmmReg, src: ZmmReg, imm8: u8 },
    /// `vpaddq ymm_dst, ymm_src1, ymm_src2` (VEX 256-bit AVX2)
    VpaddqYmm { dst: ZmmReg, src1: ZmmReg, src2: ZmmReg },
    /// `vextracti128 xmm_dst, ymm_src, imm8` (VEX 256-bit AVX2)
    Vextracti128 { dst: ZmmReg, src: ZmmReg, imm8: u8 },
    /// `vpaddq xmm_dst, xmm_src1, xmm_src2` (VEX 128-bit AVX)
    VpaddqXmm { dst: ZmmReg, src1: ZmmReg, src2: ZmmReg },
    /// `vpshufd xmm_dst, xmm_src, imm8` (VEX 128-bit AVX)
    VpshufdXmm { dst: ZmmReg, src: ZmmReg, imm8: u8 },
    /// `vmovq r64_dst, xmm_src` (VEX 128-bit AVX)
    VmovqGprFromXmm { dst: CallerGpr, src: ZmmReg },
}

enum AsmItem {
    Label(LabelId),
    Inst(SqlInst),
}

struct SqlAsm {
    items: Vec<AsmItem>,
    next_label: usize,
}

impl SqlAsm {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            next_label: 0,
        }
    }

    fn new_label(&mut self) -> LabelId {
        let id = LabelId(self.next_label);
        self.next_label = self.next_label.saturating_add(1);
        id
    }

    fn bind(&mut self, label: LabelId) {
        self.items.push(AsmItem::Label(label));
    }

    fn emit(&mut self, inst: SqlInst) {
        self.items.push(AsmItem::Inst(inst));
    }

    fn assemble(self) -> Result<Vec<u8>, SqlEmitError> {
        let mut label_offsets: Vec<Option<usize>> = vec![None; self.next_label];
        let mut cur_off: usize = 0;

        // Pass 1: compute exact instruction offsets (fixed rel32 branches).
        for item in &self.items {
            match item {
                AsmItem::Label(LabelId(id)) => {
                    label_offsets[*id] = Some(cur_off);
                }
                AsmItem::Inst(inst) => {
                    let mut scratch = Vec::with_capacity(16);
                    encode_inst(*inst, 0, &mut scratch)?;
                    cur_off = cur_off.saturating_add(scratch.len());
                }
            }
        }

        // Pass 2: emit final bytes with exact rel32 displacements.
        let mut out = Vec::with_capacity(cur_off);
        for (inst_idx, item) in self.items.iter().enumerate() {
            let AsmItem::Inst(inst) = item else {
                continue;
            };
            match *inst {
                SqlInst::JmpRel32 { target } | SqlInst::JccRel32 { target, .. } => {
                    let target_off = label_offsets[target.0]
                        .ok_or(SqlEmitError::UnboundLabel(target.0))?;
                    let inst_len = match inst {
                        SqlInst::JmpRel32 { .. } => 5usize,
                        SqlInst::JccRel32 { .. } => 6usize,
                        _ => 0usize,
                    };
                    let next_pc = out.len().saturating_add(inst_len) as i64;
                    let rel = (target_off as i64) - next_pc;
                    let rel32 = i32::try_from(rel)
                        .map_err(|_| SqlEmitError::BranchOutOfRange { inst_idx, rel })?;
                    encode_inst(*inst, rel32, &mut out)?;
                }
                other => {
                    encode_inst(other, 0, &mut out)?;
                }
            }
        }

        Ok(out)
    }
}

fn push_rex(out: &mut Vec<u8>, w: bool, r: bool, x: bool, b: bool) {
    let rex = 0x40
        | (if w { 0x08 } else { 0 })
        | (if r { 0x04 } else { 0 })
        | (if x { 0x02 } else { 0 })
        | (if b { 0x01 } else { 0 });
    if rex != 0x40 {
        out.push(rex);
    }
}

fn push_base_disp(out: &mut Vec<u8>, reg_low3: u8, base: CallerGpr, disp: i8) {
    // CallerGpr never contains Rsp(4) or Rbp(5), so no SIB or forced disp8=0 is needed.
    if disp == 0 {
        out.push((reg_low3 << 3) | base.low3());
    } else {
        out.push(0x40 | (reg_low3 << 3) | base.low3());
        out.push(disp as u8);
    }
}

fn push_sib_indexed(out: &mut Vec<u8>, reg_low3: u8, base: CallerGpr, idx: CallerGpr, scale_bits: u8) {
    // CallerGpr never contains Rsp(4) or Rbp(5), so mod=00 + rm=4 (SIB) is always exact.
    out.push((reg_low3 << 3) | 0x04);
    out.push((scale_bits << 6) | (idx.low3() << 3) | base.low3());
}

#[derive(Clone, Copy)]
struct EvexPrefix {
    r_ext: bool,
    b_ext: bool,
    mm: u8,
    w: bool,
    vvvv: u8,
    pp: u8,
    ll: u8,
    aaa: u8,
}

#[derive(Clone, Copy)]
struct Vex3Prefix {
    r_ext: bool,
    b_ext: bool,
    mm: u8,
    w: bool,
    vvvv: u8,
    l: bool,
    pp: u8,
}

fn push_evex(out: &mut Vec<u8>, p: EvexPrefix) -> Result<(), SqlEmitError> {
    if p.aaa > 7 {
        return Err(SqlEmitError::InvalidMaskReg(p.aaa));
    }
    out.push(0x62);
    let r_bit = if p.r_ext { 0u8 } else { 1u8 };
    let b_bit = if p.b_ext { 0u8 } else { 1u8 };
    // X=1, R'=1 (registers stay in 0..=15).
    let p1 = (r_bit << 7) | (1 << 6) | (b_bit << 5) | (1 << 4) | (p.mm & 0x03);
    let p2 = (if p.w { 0x80 } else { 0 }) | (((!p.vvvv) & 0x0F) << 3) | 0x04 | (p.pp & 0x03);
    // z=0 (merge masking), b=0, V'=1 (vvvv in 0..=15).
    let p3 = ((p.ll & 0x03) << 5) | 0x08 | (p.aaa & 0x07);
    out.push(p1);
    out.push(p2);
    out.push(p3);
    Ok(())
}

fn push_vex3(out: &mut Vec<u8>, p: Vex3Prefix) {
    out.push(0xC4);
    let r_bit = if p.r_ext { 0u8 } else { 1u8 };
    let b_bit = if p.b_ext { 0u8 } else { 1u8 };
    let b1 = (r_bit << 7) | (1 << 6) | (b_bit << 5) | (p.mm & 0x1F);
    let b2 = (if p.w { 0x80 } else { 0 })
        | (((!p.vvvv) & 0x0F) << 3)
        | (if p.l { 0x04 } else { 0 })
        | (p.pp & 0x03);
    out.push(b1);
    out.push(b2);
}

fn encode_inst(inst: SqlInst, rel32: i32, out: &mut Vec<u8>) -> Result<(), SqlEmitError> {
    match inst {
        SqlInst::Ret => {
            out.push(0xC3);
        }
        SqlInst::Vzeroupper => {
            out.extend_from_slice(&[0xC5, 0xF8, 0x77]);
        }
        SqlInst::Xor32RR { dst, src } => {
            push_rex(out, false, src.is_ext(), false, dst.is_ext());
            out.push(0x31);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
        }
        SqlInst::Mov32Imm { dst, imm } => {
            push_rex(out, false, false, false, dst.is_ext());
            out.push(0xB8 + dst.low3());
            out.extend_from_slice(&imm.to_le_bytes());
        }
        SqlInst::Mov32RR { dst, src } => {
            push_rex(out, false, src.is_ext(), false, dst.is_ext());
            out.push(0x89);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
        }
        SqlInst::Mov64RR { dst, src } => {
            push_rex(out, true, src.is_ext(), false, dst.is_ext());
            out.push(0x89);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
        }
        SqlInst::Load64BaseDisp { dst, base, disp } => {
            push_rex(out, true, dst.is_ext(), false, base.is_ext());
            out.push(0x8B);
            push_base_disp(out, dst.low3(), base, disp);
        }
        SqlInst::Load64Indexed8 { dst, base, idx } => {
            push_rex(out, true, dst.is_ext(), idx.is_ext(), base.is_ext());
            out.push(0x8B);
            push_sib_indexed(out, dst.low3(), base, idx, 3);
        }
        SqlInst::LoadU8Indexed1 { dst, base, idx } => {
            push_rex(out, false, dst.is_ext(), idx.is_ext(), base.is_ext());
            out.extend_from_slice(&[0x0F, 0xB6]);
            push_sib_indexed(out, dst.low3(), base, idx, 0);
        }
        SqlInst::LoadU32BaseDisp { dst, base, disp } => {
            push_rex(out, false, dst.is_ext(), false, base.is_ext());
            out.push(0x8B);
            push_base_disp(out, dst.low3(), base, disp);
        }
        SqlInst::Store64BaseDisp { base, disp, src } => {
            push_rex(out, true, src.is_ext(), false, base.is_ext());
            out.push(0x89);
            push_base_disp(out, src.low3(), base, disp);
        }
        SqlInst::Store64Indexed8 { base, idx, src } => {
            push_rex(out, true, src.is_ext(), idx.is_ext(), base.is_ext());
            out.push(0x89);
            push_sib_indexed(out, src.low3(), base, idx, 3);
        }
        SqlInst::StoreU32BaseDisp { base, disp, src } => {
            push_rex(out, false, src.is_ext(), false, base.is_ext());
            out.push(0x89);
            push_base_disp(out, src.low3(), base, disp);
        }
        SqlInst::Add32MemDisp { dst, base, disp } => {
            push_rex(out, false, dst.is_ext(), false, base.is_ext());
            out.push(0x03);
            push_base_disp(out, dst.low3(), base, disp);
        }
        SqlInst::Add32RR { dst, src } => {
            push_rex(out, false, src.is_ext(), false, dst.is_ext());
            out.push(0x01);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
        }
        SqlInst::Lea32BaseIdx { dst, base, idx } => {
            push_rex(out, false, dst.is_ext(), idx.is_ext(), base.is_ext());
            out.push(0x8D);
            push_sib_indexed(out, dst.low3(), base, idx, 0);
        }
        SqlInst::Lea64Disp8 { dst, base, disp } => {
            push_rex(out, true, dst.is_ext(), false, base.is_ext());
            out.push(0x8D);
            push_base_disp(out, dst.low3(), base, disp);
        }
        SqlInst::Add64RR { dst, src } => {
            push_rex(out, true, src.is_ext(), false, dst.is_ext());
            out.push(0x01);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
        }
        SqlInst::Add64Imm8 { dst, imm } => {
            push_rex(out, true, false, false, dst.is_ext());
            out.push(0x83);
            out.push(0xC0 | dst.low3());
            out.push(imm as u8);
        }
        SqlInst::Add64Imm32 { dst, imm } => {
            push_rex(out, true, false, false, dst.is_ext());
            out.push(0x81);
            out.push(0xC0 | dst.low3());
            out.extend_from_slice(&imm.to_le_bytes());
        }
        SqlInst::Sub64RR { dst, src } => {
            push_rex(out, true, src.is_ext(), false, dst.is_ext());
            out.push(0x29);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
        }
        SqlInst::Sub64Imm8 { dst, imm } => {
            push_rex(out, true, false, false, dst.is_ext());
            out.push(0x83);
            out.push(0xE8 | dst.low3());
            out.push(imm as u8);
        }
        SqlInst::Not64 { dst } => {
            push_rex(out, true, false, false, dst.is_ext());
            out.push(0xF7);
            out.push(0xD0 | dst.low3());
        }
        SqlInst::And32Imm8 { dst, imm } => {
            push_rex(out, false, false, false, dst.is_ext());
            out.push(0x83);
            out.push(0xE0 | dst.low3());
            out.push(imm);
        }
        SqlInst::Or64RR { dst, src } => {
            push_rex(out, true, src.is_ext(), false, dst.is_ext());
            out.push(0x09);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
        }
        SqlInst::Shl64Imm8 { dst, imm } => {
            push_rex(out, true, false, false, dst.is_ext());
            out.push(0xC1);
            out.push(0xE0 | dst.low3());
            out.push(imm);
        }
        SqlInst::Shr64Imm8 { dst, imm } => {
            push_rex(out, true, false, false, dst.is_ext());
            out.push(0xC1);
            out.push(0xE8 | dst.low3());
            out.push(imm);
        }
        SqlInst::Test32Imm32 { lhs, imm } => {
            push_rex(out, false, false, false, lhs.is_ext());
            out.push(0xF7);
            out.push(0xC0 | lhs.low3());
            out.extend_from_slice(&imm.to_le_bytes());
        }
        SqlInst::Test64RR { lhs, rhs } => {
            push_rex(out, true, rhs.is_ext(), false, lhs.is_ext());
            out.push(0x85);
            out.push(0xC0 | (rhs.low3() << 3) | lhs.low3());
        }
        SqlInst::Cmp64RR { lhs, rhs } => {
            push_rex(out, true, rhs.is_ext(), false, lhs.is_ext());
            out.push(0x39);
            out.push(0xC0 | (rhs.low3() << 3) | lhs.low3());
        }
        SqlInst::Cmp64Imm8 { lhs, imm } => {
            push_rex(out, true, false, false, lhs.is_ext());
            out.push(0x83);
            out.push(0xF8 | lhs.low3());
            out.push(imm as u8);
        }
        SqlInst::Cmov64RR { cond, dst, src } => {
            push_rex(out, true, dst.is_ext(), false, src.is_ext());
            out.extend_from_slice(&[0x0F, 0x40 | cond.cc()]);
            out.push(0xC0 | (dst.low3() << 3) | src.low3());
        }
        SqlInst::JmpRel32 { .. } => {
            out.push(0xE9);
            out.extend_from_slice(&rel32.to_le_bytes());
        }
        SqlInst::JccRel32 { cond, .. } => {
            out.extend_from_slice(&[0x0F, 0x80 | cond.cc()]);
            out.extend_from_slice(&rel32.to_le_bytes());
        }
        SqlInst::VpbroadcastqZmmGpr { dst, src } => {
            push_evex(
                out,
                EvexPrefix {
                    r_ext: dst.is_ext(),
                    b_ext: src.is_ext(),
                    mm: 0x02,
                    w: true,
                    vvvv: 0,
                    pp: 0x01,
                    ll: 0x02,
                    aaa: 0,
                },
            )?;
            out.push(0x7C);
            out.push(0xC0 | (dst.low3() << 3) | src.low3());
        }
        SqlInst::VpxorqZmm { dst, src1, src2 } => {
            push_evex(
                out,
                EvexPrefix {
                    r_ext: dst.is_ext(),
                    b_ext: src2.is_ext(),
                    mm: 0x01,
                    w: true,
                    vvvv: src1.code(),
                    pp: 0x01,
                    ll: 0x02,
                    aaa: 0,
                },
            )?;
            out.push(0xEF);
            out.push(0xC0 | (dst.low3() << 3) | src2.low3());
        }
        SqlInst::VpternlogqZmm {
            dst,
            src1,
            src2,
            imm8,
        } => {
            push_evex(
                out,
                EvexPrefix {
                    r_ext: dst.is_ext(),
                    b_ext: src2.is_ext(),
                    mm: 0x03,
                    w: true,
                    vvvv: src1.code(),
                    pp: 0x01,
                    ll: 0x02,
                    aaa: 0,
                },
            )?;
            out.push(0x25);
            out.push(0xC0 | (dst.low3() << 3) | src2.low3());
            out.push(imm8);
        }
        SqlInst::Vmovdqu64Load {
            dst,
            base,
            disp_bytes,
        } => {
            if disp_bytes % 64 != 0 {
                return Err(SqlEmitError::InvalidDisp64(disp_bytes));
            }
            let disp_units = disp_bytes / 64;
            let disp8 = i8::try_from(disp_units)
                .map_err(|_| SqlEmitError::InvalidDisp64(disp_bytes))?;
            push_evex(
                out,
                EvexPrefix {
                    r_ext: dst.is_ext(),
                    b_ext: base.is_ext(),
                    mm: 0x01,
                    w: true,
                    vvvv: 0,
                    pp: 0x02,
                    ll: 0x02,
                    aaa: 0,
                },
            )?;
            out.push(0x6F);
            push_base_disp(out, dst.low3(), base, disp8);
        }
        SqlInst::VpcmpqZmm {
            dst,
            mask,
            src1,
            src2,
            imm8,
        } => {
            push_evex(
                out,
                EvexPrefix {
                    r_ext: false,
                    b_ext: src2.is_ext(),
                    mm: 0x03,
                    w: true,
                    vvvv: src1.code(),
                    pp: 0x01,
                    ll: 0x02,
                    aaa: mask.code(),
                },
            )?;
            out.push(0x1F);
            out.push(0xC0 | (dst.code() << 3) | src2.low3());
            out.push(imm8);
        }
        SqlInst::VpaddqZmmMasked {
            dst,
            mask,
            src1,
            src2,
        } => {
            push_evex(
                out,
                EvexPrefix {
                    r_ext: dst.is_ext(),
                    b_ext: src2.is_ext(),
                    mm: 0x01,
                    w: true,
                    vvvv: src1.code(),
                    pp: 0x01,
                    ll: 0x02,
                    aaa: mask.code(),
                },
            )?;
            out.push(0xD4);
            out.push(0xC0 | (dst.low3() << 3) | src2.low3());
        }
        SqlInst::VpsubqZmmMasked {
            dst,
            mask,
            src1,
            src2,
        } => {
            push_evex(
                out,
                EvexPrefix {
                    r_ext: dst.is_ext(),
                    b_ext: src2.is_ext(),
                    mm: 0x01,
                    w: true,
                    vvvv: src1.code(),
                    pp: 0x01,
                    ll: 0x02,
                    aaa: mask.code(),
                },
            )?;
            out.push(0xFB);
            out.push(0xC0 | (dst.low3() << 3) | src2.low3());
        }
        SqlInst::Vextracti64x4 { dst, src, imm8 } => {
            // `vextracti64x4 ymm/m256, zmm, imm8`: src in ModRM.reg (R), dst in ModRM.rm (B).
            push_evex(
                out,
                EvexPrefix {
                    r_ext: src.is_ext(),
                    b_ext: dst.is_ext(),
                    mm: 0x03,
                    w: true,
                    vvvv: 0,
                    pp: 0x01,
                    ll: 0x02,
                    aaa: 0,
                },
            )?;
            out.push(0x3B);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
            out.push(imm8);
        }
        SqlInst::VpaddqYmm { dst, src1, src2 } => {
            push_vex3(
                out,
                Vex3Prefix {
                    r_ext: dst.is_ext(),
                    b_ext: src2.is_ext(),
                    mm: 0x01,
                    w: false,
                    vvvv: src1.code(),
                    l: true,
                    pp: 0x01,
                },
            );
            out.push(0xD4);
            out.push(0xC0 | (dst.low3() << 3) | src2.low3());
        }
        SqlInst::Vextracti128 { dst, src, imm8 } => {
            push_vex3(
                out,
                Vex3Prefix {
                    r_ext: src.is_ext(),
                    b_ext: dst.is_ext(),
                    mm: 0x03,
                    w: false,
                    vvvv: 0,
                    l: true,
                    pp: 0x01,
                },
            );
            out.push(0x39);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
            out.push(imm8);
        }
        SqlInst::VpaddqXmm { dst, src1, src2 } => {
            push_vex3(
                out,
                Vex3Prefix {
                    r_ext: dst.is_ext(),
                    b_ext: src2.is_ext(),
                    mm: 0x01,
                    w: false,
                    vvvv: src1.code(),
                    l: false,
                    pp: 0x01,
                },
            );
            out.push(0xD4);
            out.push(0xC0 | (dst.low3() << 3) | src2.low3());
        }
        SqlInst::VpshufdXmm { dst, src, imm8 } => {
            push_vex3(
                out,
                Vex3Prefix {
                    r_ext: dst.is_ext(),
                    b_ext: src.is_ext(),
                    mm: 0x01,
                    w: false,
                    vvvv: 0,
                    l: false,
                    pp: 0x01,
                },
            );
            out.push(0x70);
            out.push(0xC0 | (dst.low3() << 3) | src.low3());
            out.push(imm8);
        }
        SqlInst::VmovqGprFromXmm { dst, src } => {
            push_vex3(
                out,
                Vex3Prefix {
                    r_ext: src.is_ext(),
                    b_ext: dst.is_ext(),
                    mm: 0x01,
                    w: true,
                    vvvv: 0,
                    l: false,
                    pp: 0x01,
                },
            );
            out.push(0x7E);
            out.push(0xC0 | (src.low3() << 3) | dst.low3());
        }
    }
    Ok(())
}

fn finalize_kernel(
    name: &str,
    isa_required: SqlKernelIsa,
    text_bytes: Vec<u8>,
) -> EmittedSqlKernel {
    let text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
    let text_len = text_bytes.len();
    EmittedSqlKernel {
        name: name.to_string(),
        isa_required,
        static_stack_bound_bytes: 0,
        text_len,
        text_blake3,
        text_bytes,
    }
}

/// Emit `sql_filter_sum_avx512`:
/// `fn(ptr: *const i64, len: u64, lo: i64, hi: i64, out_count_sum: *mut i64) -> u64`
///
/// Computes `WHERE lo <= x[i] <= hi` -> `out[0] = count`, `out[1] = wrapping_sum`, returns `count`.
/// Uses 4x8 = 32 `i64`/iter AVX-512F unrolled masked compare+accumulate + 8-wide tail + scalar tail.
pub fn emit_sql_filter_sum_avx512() -> Result<EmittedSqlKernel, SqlEmitError> {
    use CallerGpr::*;
    use Opmask::*;
    use SqlInst::*;
    use ZmmReg::*;

    let mut a = SqlAsm::new();
    let lbl_done = a.new_label();
    let lbl_scalar_check = a.new_label();
    let lbl_loop32 = a.new_label();
    let lbl_tail8_check = a.new_label();
    let lbl_tail8 = a.new_label();
    let lbl_reduce = a.new_label();
    let lbl_scalar = a.new_label();
    let lbl_scalar_skip = a.new_label();

    // rax = count = 0, r10 = sum = 0
    a.emit(Xor32RR { dst: Rax, src: Rax });
    a.emit(Xor32RR { dst: R10, src: R10 });

    // If len == 0 or lo > hi, write (0, 0) and return 0 immediately.
    a.emit(Test64RR { lhs: Rsi, rhs: Rsi });
    a.emit(JccRel32 { cond: Cond::E, target: lbl_done });
    a.emit(Cmp64RR { lhs: Rdx, rhs: Rcx });
    a.emit(JccRel32 { cond: Cond::G, target: lbl_done });

    // Short-slice bypass: if len < 8, go straight to scalar loop (zero AVX-512 transition).
    a.emit(Cmp64Imm8 { lhs: Rsi, imm: 8 });
    a.emit(JccRel32 { cond: Cond::B, target: lbl_scalar });

    // Broadcast lo -> zmm0, hi -> zmm1; all-ones (-1) -> zmm10; zero sum (zmm2..5) & count (zmm11..14).
    a.emit(VpbroadcastqZmmGpr { dst: Z0, src: Rdx });
    a.emit(VpbroadcastqZmmGpr { dst: Z1, src: Rcx });
    a.emit(VpternlogqZmm { dst: Z10, src1: Z10, src2: Z10, imm8: 0xFF });
    a.emit(VpxorqZmm { dst: Z2, src1: Z2, src2: Z2 });
    a.emit(VpxorqZmm { dst: Z3, src1: Z3, src2: Z3 });
    a.emit(VpxorqZmm { dst: Z4, src1: Z4, src2: Z4 });
    a.emit(VpxorqZmm { dst: Z5, src1: Z5, src2: Z5 });
    a.emit(VpxorqZmm { dst: Z11, src1: Z11, src2: Z11 });
    a.emit(VpxorqZmm { dst: Z12, src1: Z12, src2: Z12 });
    a.emit(VpxorqZmm { dst: Z13, src1: Z13, src2: Z13 });
    a.emit(VpxorqZmm { dst: Z14, src1: Z14, src2: Z14 });

    a.emit(Cmp64Imm8 { lhs: Rsi, imm: 32 });
    a.emit(JccRel32 { cond: Cond::B, target: lbl_tail8_check });

    // Hot loop: 4 x 8 = 32 i64s (256 bytes) per iteration.
    a.bind(lbl_loop32);
    a.emit(Vmovdqu64Load { dst: Z6, base: Rdi, disp_bytes: 0 });
    a.emit(Vmovdqu64Load { dst: Z7, base: Rdi, disp_bytes: 64 });
    a.emit(Vmovdqu64Load { dst: Z8, base: Rdi, disp_bytes: 128 });
    a.emit(Vmovdqu64Load { dst: Z9, base: Rdi, disp_bytes: 192 });

    // k1..k4 = (lo <= x)
    a.emit(VpcmpqZmm { dst: K1, mask: K0, src1: Z0, src2: Z6, imm8: 2 });
    a.emit(VpcmpqZmm { dst: K2, mask: K0, src1: Z0, src2: Z7, imm8: 2 });
    a.emit(VpcmpqZmm { dst: K3, mask: K0, src1: Z0, src2: Z8, imm8: 2 });
    a.emit(VpcmpqZmm { dst: K4, mask: K0, src1: Z0, src2: Z9, imm8: 2 });

    // k1..k4 &= (x <= hi)
    a.emit(VpcmpqZmm { dst: K1, mask: K1, src1: Z6, src2: Z1, imm8: 2 });
    a.emit(VpcmpqZmm { dst: K2, mask: K2, src1: Z7, src2: Z1, imm8: 2 });
    a.emit(VpcmpqZmm { dst: K3, mask: K3, src1: Z8, src2: Z1, imm8: 2 });
    a.emit(VpcmpqZmm { dst: K4, mask: K4, src1: Z9, src2: Z1, imm8: 2 });

    // Masked sum accumulation into 4 independent accumulators.
    a.emit(VpaddqZmmMasked { dst: Z2, mask: K1, src1: Z2, src2: Z6 });
    a.emit(VpaddqZmmMasked { dst: Z3, mask: K2, src1: Z3, src2: Z7 });
    a.emit(VpaddqZmmMasked { dst: Z4, mask: K3, src1: Z4, src2: Z8 });
    a.emit(VpaddqZmmMasked { dst: Z5, mask: K4, src1: Z5, src2: Z9 });

    // Masked count accumulation: subtracting -1 adds +1 per matching lane (zero k->GPR crossing).
    a.emit(VpsubqZmmMasked { dst: Z11, mask: K1, src1: Z11, src2: Z10 });
    a.emit(VpsubqZmmMasked { dst: Z12, mask: K2, src1: Z12, src2: Z10 });
    a.emit(VpsubqZmmMasked { dst: Z13, mask: K3, src1: Z13, src2: Z10 });
    a.emit(VpsubqZmmMasked { dst: Z14, mask: K4, src1: Z14, src2: Z10 });

    a.emit(Add64Imm32 { dst: Rdi, imm: 256 });
    a.emit(Sub64Imm8 { dst: Rsi, imm: 32 });
    a.emit(Cmp64Imm8 { lhs: Rsi, imm: 32 });
    a.emit(JccRel32 { cond: Cond::Ae, target: lbl_loop32 });

    // Fold 4 accumulators down to zmm2 (sum) and zmm11 (count).
    a.emit(VpaddqZmmMasked { dst: Z2, mask: K0, src1: Z2, src2: Z3 });
    a.emit(VpaddqZmmMasked { dst: Z4, mask: K0, src1: Z4, src2: Z5 });
    a.emit(VpaddqZmmMasked { dst: Z2, mask: K0, src1: Z2, src2: Z4 });
    a.emit(VpaddqZmmMasked { dst: Z11, mask: K0, src1: Z11, src2: Z12 });
    a.emit(VpaddqZmmMasked { dst: Z13, mask: K0, src1: Z13, src2: Z14 });
    a.emit(VpaddqZmmMasked { dst: Z11, mask: K0, src1: Z11, src2: Z13 });

    // 8-wide tail loop.
    a.bind(lbl_tail8_check);
    a.emit(Cmp64Imm8 { lhs: Rsi, imm: 8 });
    a.emit(JccRel32 { cond: Cond::B, target: lbl_reduce });

    a.bind(lbl_tail8);
    a.emit(Vmovdqu64Load { dst: Z6, base: Rdi, disp_bytes: 0 });
    a.emit(VpcmpqZmm { dst: K1, mask: K0, src1: Z0, src2: Z6, imm8: 2 });
    a.emit(VpcmpqZmm { dst: K1, mask: K1, src1: Z6, src2: Z1, imm8: 2 });
    a.emit(VpaddqZmmMasked { dst: Z2, mask: K1, src1: Z2, src2: Z6 });
    a.emit(VpsubqZmmMasked { dst: Z11, mask: K1, src1: Z11, src2: Z10 });
    a.emit(Add64Imm8 { dst: Rdi, imm: 64 });
    a.emit(Sub64Imm8 { dst: Rsi, imm: 8 });
    a.emit(Cmp64Imm8 { lhs: Rsi, imm: 8 });
    a.emit(JccRel32 { cond: Cond::Ae, target: lbl_tail8 });

    // Horizontal 8-lane reduction of zmm2 -> r10 (sum) and zmm11 -> rax (count).
    a.bind(lbl_reduce);
    a.emit(Vextracti64x4 { dst: Z6, src: Z2, imm8: 1 });
    a.emit(VpaddqYmm { dst: Z2, src1: Z2, src2: Z6 });
    a.emit(Vextracti128 { dst: Z6, src: Z2, imm8: 1 });
    a.emit(VpaddqXmm { dst: Z2, src1: Z2, src2: Z6 });
    a.emit(VpshufdXmm { dst: Z6, src: Z2, imm8: 0xEE });
    a.emit(VpaddqXmm { dst: Z2, src1: Z2, src2: Z6 });
    a.emit(VmovqGprFromXmm { dst: R10, src: Z2 });

    a.emit(Vextracti64x4 { dst: Z7, src: Z11, imm8: 1 });
    a.emit(VpaddqYmm { dst: Z11, src1: Z11, src2: Z7 });
    a.emit(Vextracti128 { dst: Z7, src: Z11, imm8: 1 });
    a.emit(VpaddqXmm { dst: Z11, src1: Z11, src2: Z7 });
    a.emit(VpshufdXmm { dst: Z7, src: Z11, imm8: 0xEE });
    a.emit(VpaddqXmm { dst: Z11, src1: Z11, src2: Z7 });
    a.emit(VmovqGprFromXmm { dst: Rax, src: Z11 });

    a.emit(Vzeroupper);

    a.bind(lbl_scalar_check);
    a.emit(Test64RR { lhs: Rsi, rhs: Rsi });
    a.emit(JccRel32 { cond: Cond::E, target: lbl_done });

    // Scalar tail (0..7 elements).
    a.bind(lbl_scalar);
    a.emit(Load64BaseDisp { dst: R11, base: Rdi, disp: 0 });
    a.emit(Cmp64RR { lhs: R11, rhs: Rdx });
    a.emit(JccRel32 { cond: Cond::L, target: lbl_scalar_skip });
    a.emit(Cmp64RR { lhs: R11, rhs: Rcx });
    a.emit(JccRel32 { cond: Cond::G, target: lbl_scalar_skip });
    a.emit(Add64Imm8 { dst: Rax, imm: 1 });
    a.emit(Add64RR { dst: R10, src: R11 });
    a.bind(lbl_scalar_skip);
    a.emit(Add64Imm8 { dst: Rdi, imm: 8 });
    a.emit(Sub64Imm8 { dst: Rsi, imm: 1 });
    a.emit(JccRel32 { cond: Cond::Ne, target: lbl_scalar });

    a.bind(lbl_done);
    a.emit(Store64BaseDisp { base: R8, disp: 0, src: Rax });
    a.emit(Store64BaseDisp { base: R8, disp: 8, src: R10 });
    a.emit(Ret);

    let bytes = a.assemble()?;
    Ok(finalize_kernel(
        "sql_filter_sum_avx512",
        SqlKernelIsa::X86_64Avx512F,
        bytes,
    ))
}

/// Emit `sql_btree_bsearch_x86`:
/// `fn(keys: *const i64, len: u64, target: i64) -> i64`
///
/// Branchless `cmovl`/`cmovge` lower-bound binary search over sorted `i64` keys.
/// Returns `pos` if `keys[pos] == target`, else `-(insert_pos + 1)` (`!insert_pos`).
pub fn emit_sql_btree_bsearch_x86() -> Result<EmittedSqlKernel, SqlEmitError> {
    use CallerGpr::*;
    use SqlInst::*;

    let mut a = SqlAsm::new();
    let lbl_loop = a.new_label();
    let lbl_check = a.new_label();
    let lbl_not_found = a.new_label();

    // rax = lo = 0, rcx = hi = len
    a.emit(Xor32RR { dst: Rax, src: Rax });
    a.emit(Mov64RR { dst: Rcx, src: Rsi });
    a.emit(Test64RR { lhs: Rcx, rhs: Rcx });
    a.emit(JccRel32 { cond: Cond::E, target: lbl_not_found });

    // Branchless cmov binary search loop: zero data-dependent branches inside body.
    a.bind(lbl_loop);
    a.emit(Mov64RR { dst: R8, src: Rcx });
    a.emit(Sub64RR { dst: R8, src: Rax });
    a.emit(Shr64Imm8 { dst: R8, imm: 1 });
    a.emit(Add64RR { dst: R8, src: Rax }); // r8 = mid = lo + ((hi - lo) >> 1)
    a.emit(Load64Indexed8 { dst: R9, base: Rdi, idx: R8 }); // r9 = keys[mid]
    a.emit(Lea64Disp8 { dst: R10, base: R8, disp: 1 }); // r10 = mid + 1
    a.emit(Cmp64RR { lhs: R9, rhs: Rdx }); // compare keys[mid] vs target (signed i64)
    a.emit(Cmov64RR { cond: Cond::L, dst: Rax, src: R10 }); // if keys[mid] < target: lo = mid + 1
    a.emit(Cmov64RR { cond: Cond::Ge, dst: Rcx, src: R8 }); // if keys[mid] >= target: hi = mid
    a.emit(Cmp64RR { lhs: Rax, rhs: Rcx });
    a.emit(JccRel32 { cond: Cond::B, target: lbl_loop });

    // Check if lo < len && keys[lo] == target; else return ~lo = -(lo + 1).
    a.bind(lbl_check);
    a.emit(Cmp64RR { lhs: Rax, rhs: Rsi });
    a.emit(JccRel32 { cond: Cond::Ae, target: lbl_not_found });
    a.emit(Load64Indexed8 { dst: R9, base: Rdi, idx: Rax });
    a.emit(Mov64RR { dst: R10, src: Rax });
    a.emit(Not64 { dst: R10 });
    a.emit(Cmp64RR { lhs: R9, rhs: Rdx });
    a.emit(Cmov64RR { cond: Cond::Ne, dst: Rax, src: R10 });
    a.emit(Ret);

    a.bind(lbl_not_found);
    a.emit(Not64 { dst: Rax });
    a.emit(Ret);

    let bytes = a.assemble()?;
    Ok(finalize_kernel(
        "sql_btree_bsearch_x86",
        SqlKernelIsa::X86_64Baseline,
        bytes,
    ))
}

/// Emit `sql_varint_batch_x86`:
/// `fn(src: *const u8, src_len: u64, dst: *mut u64, max_vals: u64) -> u64`
///
/// Decodes up to `max_vals` exact SQLite3 9-byte big-endian varints from `src[0..src_len]`
/// into `dst`, with a hot fall-through 1-byte (`< 0x80`) fast path. Fail-closed on truncated
/// trailing varints (zero OOB reads, zero partial writes). Returns count of complete values.
pub fn emit_sql_varint_batch_x86() -> Result<EmittedSqlKernel, SqlEmitError> {
    use CallerGpr::*;
    use SqlInst::*;

    let mut a = SqlAsm::new();
    let lbl_loop = a.new_label();
    let lbl_multi = a.new_label();
    let lbl_cont = a.new_label();
    let lbl_multi_store = a.new_label();
    let lbl_done = a.new_label();

    // rax = count = 0, r8 = pos = 0
    a.emit(Xor32RR { dst: Rax, src: Rax });
    a.emit(Xor32RR { dst: R8, src: R8 });

    a.bind(lbl_loop);
    a.emit(Cmp64RR { lhs: Rax, rhs: Rcx });
    a.emit(JccRel32 { cond: Cond::Ae, target: lbl_done });
    a.emit(Cmp64RR { lhs: R8, rhs: Rsi });
    a.emit(JccRel32 { cond: Cond::Ae, target: lbl_done });

    // Load byte 0; fast-path if < 0x80.
    a.emit(LoadU8Indexed1 { dst: R9, base: Rdi, idx: R8 });
    a.emit(Test32Imm32 { lhs: R9, imm: 0x80 });
    a.emit(JccRel32 { cond: Cond::Ne, target: lbl_multi });

    // 1-byte fast path.
    a.emit(Store64Indexed8 { base: Rdx, idx: Rax, src: R9 });
    a.emit(Add64Imm8 { dst: R8, imm: 1 });
    a.emit(Add64Imm8 { dst: Rax, imm: 1 });
    a.emit(JmpRel32 { target: lbl_loop });

    // Multi-byte path (2..=9 bytes).
    a.bind(lbl_multi);
    a.emit(And32Imm8 { dst: R9, imm: 0x7F }); // val = b0 & 0x7F
    a.emit(Add64Imm8 { dst: R8, imm: 1 }); // pos += 1
    a.emit(Mov32Imm { dst: R10, imm: 7 }); // up to 7 more 7-bit bytes (indices 1..=7)

    a.bind(lbl_cont);
    a.emit(Cmp64RR { lhs: R8, rhs: Rsi });
    a.emit(JccRel32 { cond: Cond::Ae, target: lbl_done }); // truncated -> fail closed
    a.emit(LoadU8Indexed1 { dst: R11, base: Rdi, idx: R8 });
    a.emit(Add64Imm8 { dst: R8, imm: 1 });
    a.emit(Shl64Imm8 { dst: R9, imm: 7 });
    a.emit(Test32Imm32 { lhs: R11, imm: 0x80 });
    a.emit(JccRel32 { cond: Cond::E, target: lbl_multi_store }); // terminating byte (bit 7 == 0)
    a.emit(And32Imm8 { dst: R11, imm: 0x7F });
    a.emit(Or64RR { dst: R9, src: R11 });
    a.emit(Sub64Imm8 { dst: R10, imm: 1 });
    a.emit(JccRel32 { cond: Cond::Ne, target: lbl_cont });

    // Byte 8 (9th byte): all 8 bits are payload.
    a.emit(Cmp64RR { lhs: R8, rhs: Rsi });
    a.emit(JccRel32 { cond: Cond::Ae, target: lbl_done }); // truncated right before byte 8
    a.emit(LoadU8Indexed1 { dst: R11, base: Rdi, idx: R8 });
    a.emit(Add64Imm8 { dst: R8, imm: 1 });
    a.emit(Shl64Imm8 { dst: R9, imm: 8 });

    a.bind(lbl_multi_store);
    a.emit(Or64RR { dst: R9, src: R11 });
    a.emit(Store64Indexed8 { base: Rdx, idx: Rax, src: R9 });
    a.emit(Add64Imm8 { dst: Rax, imm: 1 });
    a.emit(JmpRel32 { target: lbl_loop });

    a.bind(lbl_done);
    a.emit(Ret);

    let bytes = a.assemble()?;
    Ok(finalize_kernel(
        "sql_varint_batch_x86",
        SqlKernelIsa::X86_64Baseline,
        bytes,
    ))
}

/// Emit `sql_wal_checksum_x86`:
/// `fn(data: *const u32, pairs: u64, s0_in: u32, s1_in: u32, out_s0_s1: *mut u32) -> u64`
///
/// Exact SQLite3 little-endian WAL cumulative checksum (`0x377f0682`) unrolled 4x with
/// 2-cycle/pair parallel scheduling. Writes `(s0, s1)` to `out_s0_s1[0..2]` and returns
/// `((s1 as u64) << 32) | (s0 as u64)`.
pub fn emit_sql_wal_checksum_x86() -> Result<EmittedSqlKernel, SqlEmitError> {
    use CallerGpr::*;
    use SqlInst::*;

    let mut a = SqlAsm::new();
    let lbl_loop4 = a.new_label();
    let lbl_tail_check = a.new_label();
    let lbl_tail = a.new_label();
    let lbl_done = a.new_label();

    // Ensure upper 32 bits of s0 (edx) and s1 (ecx) are zero even if pairs == 0.
    a.emit(Mov32RR { dst: Rdx, src: Rdx });
    a.emit(Mov32RR { dst: Rcx, src: Rcx });

    a.emit(Cmp64Imm8 { lhs: Rsi, imm: 4 });
    a.emit(JccRel32 { cond: Cond::B, target: lbl_tail_check });

    // Unrolled 4x loop: 4 (w0, w1) pairs = 32 bytes per iteration.
    a.bind(lbl_loop4);
    for pair_idx in 0..4i8 {
        let off0 = pair_idx * 8;
        let off1 = off0 + 4;
        // s0' = (s0 + w0) + s1; s1' = (s1 + w1) + s0'
        a.emit(Add32MemDisp { dst: Rdx, base: Rdi, disp: off0 });
        a.emit(LoadU32BaseDisp { dst: R9, base: Rdi, disp: off1 });
        a.emit(Add32RR { dst: R9, src: Rcx });
        a.emit(Add32RR { dst: Rdx, src: Rcx });
        a.emit(Lea32BaseIdx { dst: Rcx, base: R9, idx: Rdx });
    }
    a.emit(Add64Imm8 { dst: Rdi, imm: 32 });
    a.emit(Sub64Imm8 { dst: Rsi, imm: 4 });
    a.emit(Cmp64Imm8 { lhs: Rsi, imm: 4 });
    a.emit(JccRel32 { cond: Cond::Ae, target: lbl_loop4 });

    a.bind(lbl_tail_check);
    a.emit(Test64RR { lhs: Rsi, rhs: Rsi });
    a.emit(JccRel32 { cond: Cond::E, target: lbl_done });

    a.bind(lbl_tail);
    a.emit(Add32MemDisp { dst: Rdx, base: Rdi, disp: 0 });
    a.emit(LoadU32BaseDisp { dst: R9, base: Rdi, disp: 4 });
    a.emit(Add32RR { dst: R9, src: Rcx });
    a.emit(Add32RR { dst: Rdx, src: Rcx });
    a.emit(Lea32BaseIdx { dst: Rcx, base: R9, idx: Rdx });
    a.emit(Add64Imm8 { dst: Rdi, imm: 8 });
    a.emit(Sub64Imm8 { dst: Rsi, imm: 1 });
    a.emit(JccRel32 { cond: Cond::Ne, target: lbl_tail });

    a.bind(lbl_done);
    a.emit(StoreU32BaseDisp { base: R8, disp: 0, src: Rdx });
    a.emit(StoreU32BaseDisp { base: R8, disp: 4, src: Rcx });
    // Pack return value: (u64(s1) << 32) | u64(s0).
    a.emit(Mov32RR { dst: Rax, src: Rcx });
    a.emit(Shl64Imm8 { dst: Rax, imm: 32 });
    a.emit(Or64RR { dst: Rax, src: Rdx });
    a.emit(Ret);

    let bytes = a.assemble()?;
    Ok(finalize_kernel(
        "sql_wal_checksum_x86",
        SqlKernelIsa::X86_64Baseline,
        bytes,
    ))
}

/// Emit all 4 native SQLite hot-path kernels in deterministic canonical order.
pub fn emit_all_sql_kernels() -> Result<[EmittedSqlKernel; 4], SqlEmitError> {
    Ok([
        emit_sql_filter_sum_avx512()?,
        emit_sql_btree_bsearch_x86()?,
        emit_sql_varint_batch_x86()?,
        emit_sql_wal_checksum_x86()?,
    ])
}
