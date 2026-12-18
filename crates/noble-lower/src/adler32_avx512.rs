#![forbid(unsafe_code)]
//! Noble native AVX-512 VNNI/BW Adler-32 emitter (`adler32_avx512.rs`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, zero external deps) emitter producing
//! standalone PIC x86-64 AVX-512 VNNI/BW machine code for RFC 1950 Adler-32 (`noble_adler32`)
//! under the exact System V AMD64 StoreWorld 4-arg ABI:
//!
//! ```text
//! int64_t noble_adler32(uint8_t *ctx, const uint8_t *io, int64_t init, int64_t len)
//!   rdi = ctx   (unused; never dereferenced)
//!   rsi = io    (read-only input buffer over [0, len))
//!   rdx = init  (initial Adler-32 state: s1 = init & 0xFFFF, s2 = (init >> 16) & 0xFFFF)
//!   rcx = len   (input length in bytes; refused with -1 when (uint64_t)len > 1073741824)
//!   rax = ((s2 % 65521) << 16) | (s1 % 65521), or -1 on invalid len
//! ```
//!
//! Design properties:
//! - **256 B/iter (2×128 B = 4×64 B) AVX-512 VNNI/BW hot loop**: four independent `vpdpbusd`
//!   accumulators (`zmm4..zmm7`) hide the 4-cycle VNNI latency completely while `vpsadbw`
//!   computes 64-byte sums in parallel on independent ports.
//! - **Deferred `NMAX = 5552` reduction**: outer chunks process at most `21 * 256 = 5376 <= 5552`
//!   bytes so every 32-bit vector lane, combined horizontal sum, and scalar accumulator stays
//!   strictly below `2^32`, followed by division-free base-`2^16` modulo-65521 folding.
//! - **100% self-contained PIC**: constructs the 64-byte `[64, 63, ..., 1]` weight vector purely
//!   in vector registers (zero `.rodata`, zero RIP-relative relocations).
//! - **Zero callee-saved register clobbers & zero stack usage**: uses caller-saved GPRs
//!   (`rax, rcx, rdx, rsi, rdi, r8..r10`) and `zmm0..zmm15` exclusively, executes `vzeroupper`
//!   before returning on every SIMD path, and never writes to `ctx` or `io`.
//!
//! `noble-lower` is strictly **untrusted**: formal byte-for-byte decoding and universal
//! algebraic + machine-level soundness are proved independently in pure Lean 4.35 in
//! `verification/gpu-lower/proofs/NobleAdler32Avx512ByteProof.lean`.

use noble_pcc::pcc_elf::hash_pcc_text_bytes;
use noble_ssa::nssa_call_ir::CallError;

use crate::nssa_call_emit::package_linked_pic_elf64_so;

/// RFC 1950 Adler-32 prime modulus (`65521 = 2^16 - 15`).
pub const ADLER32_MOD: u64 = 65_521;

/// Maximum permitted input length (`1 GiB = 2^30` bytes).
pub const ADLER32_MAX_LEN: u64 = 1_073_741_824;

/// Maximum 256-byte iterations per deferred-modulo chunk (`21 * 256 = 5376 <= NMAX = 5552`).
pub const ADLER32_MAX_BLOCKS_256: u32 = 21;

/// Exact byte length of the emitted PIC AVX-512 VNNI Adler-32 `.text` image.
pub const ADLER32_AVX512_TEXT_LEN: usize = 987;

/// Canonical BLAKE3 digest of the emitted PIC AVX-512 VNNI Adler-32 `.text` image.
pub const ADLER32_AVX512_TEXT_BLAKE3: &str =
    "65a1ac0080941eae3f71ac931179fb3f2b8749381c4ae5689720ab38ebb58119";

/// Pure Rust RFC 1950 Adler-32 reference specification matching `noble_adler32` ABI semantics.
pub fn adler32_reference(init_adler: i64, data: &[u8]) -> i64 {
    let mut s1 = (init_adler as u64) & 0xFFFF;
    let mut s2 = ((init_adler as u64) >> 16) & 0xFFFF;
    if s1 >= ADLER32_MOD {
        s1 -= ADLER32_MOD;
    }
    if s2 >= ADLER32_MOD {
        s2 -= ADLER32_MOD;
    }
    for &b in data {
        s1 += u64::from(b);
        if s1 >= ADLER32_MOD {
            s1 -= ADLER32_MOD;
        }
        s2 += s1;
        if s2 >= ADLER32_MOD {
            s2 -= ADLER32_MOD;
        }
    }
    ((s2 << 16) | s1) as i64
}

/// Checked reference matching `noble_adler32` length-refusal semantics (`(uint64_t)len > 2^30 => -1`).
pub fn adler32_reference_checked(init_adler: i64, len: i64, data: &[u8]) -> i64 {
    if (len as u64) > ADLER32_MAX_LEN {
        return -1;
    }
    let slice_len = (len as u64) as usize;
    adler32_reference(init_adler, &data[..slice_len])
}

/// 64-bit caller-saved general-purpose registers used by the Adler-32 AVX-512 kernel.
/// Callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp` are intentionally absent so they are
/// unrepresentable by construction in the emitted instruction stream.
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
pub enum VReg {
    V0 = 0,
    V1 = 1,
    V2 = 2,
    V3 = 3,
    V4 = 4,
    V5 = 5,
    V6 = 6,
    V7 = 7,
    V8 = 8,
    V12 = 12,
    V13 = 13,
    V14 = 14,
    V15 = 15,
}

impl VReg {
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

/// Condition codes used by conditional branches and conditional moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cond {
    /// Below (CF = 1, unsigned `<`).
    B = 0x2,
    /// Above or equal (CF = 0, unsigned `>=`).
    Ae = 0x3,
    /// Equal / zero (ZF = 1).
    E = 0x4,
    /// Not equal / nonzero (ZF = 0).
    Ne = 0x5,
    /// Above (CF = 0 and ZF = 0, unsigned `>`).
    A = 0x7,
}

impl Cond {
    const fn cc(self) -> u8 {
        self as u8
    }
}

/// Symbolic branch target label handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LabelId(usize);

/// Typed x86-64 + VEX + EVEX instruction subset emitted for `noble_adler32`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdlerInst {
    /// `nop` (`90`)
    Nop,
    /// `ret` (`C3`)
    Ret,
    /// `vzeroupper` (`C5 F8 77`)
    Vzeroupper,
    /// `mov r32, imm32` (zero-extends to 64-bit)
    MovImm32 { dst: CallerGpr, imm: u32 },
    /// `movabs r64, imm64`
    MovImm64 { dst: CallerGpr, imm: u64 },
    /// `mov r64, imm32_sext` (`REX.W C7 /0 id`)
    MovImm64Sext32 { dst: CallerGpr, imm: i32 },
    /// `mov r32, r32` (zero-extends to 64-bit)
    Mov32RR { dst: CallerGpr, src: CallerGpr },
    /// `mov r64, r64`
    Mov64RR { dst: CallerGpr, src: CallerGpr },
    /// `movzbl dst32, byte ptr [base]`
    MovzxU8Mem { dst: CallerGpr, base: CallerGpr },
    /// `and r32, imm32` (zero-extends to 64-bit)
    And32Imm32 { dst: CallerGpr, imm: u32 },
    /// `shr r32, imm8` (zero-extends to 64-bit)
    Shr32Imm8 { dst: CallerGpr, imm: u8 },
    /// `shl r32, imm8` (zero-extends to 64-bit)
    Shl32Imm8 { dst: CallerGpr, imm: u8 },
    /// `shr r64, imm8`
    Shr64Imm8 { dst: CallerGpr, imm: u8 },
    /// `shl r64, imm8`
    Shl64Imm8 { dst: CallerGpr, imm: u8 },
    /// `add r32, r32` (zero-extends to 64-bit)
    Add32RR { dst: CallerGpr, src: CallerGpr },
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
    /// `or r32, r32` (zero-extends to 64-bit)
    Or32RR { dst: CallerGpr, src: CallerGpr },
    /// `imul r32, r32, imm8` (zero-extends to 64-bit)
    Imul32Imm8 { dst: CallerGpr, src: CallerGpr, imm: i8 },
    /// `imul r64, r64`
    Imul64RR { dst: CallerGpr, src: CallerGpr },
    /// `lea r32, [base + disp32]` (zero-extends to 64-bit)
    Lea32Disp32 { dst: CallerGpr, base: CallerGpr, disp: i32 },
    /// `cmp r32, imm32`
    Cmp32Imm32 { lhs: CallerGpr, imm: u32 },
    /// `cmp r64, r64`
    Cmp64RR { lhs: CallerGpr, rhs: CallerGpr },
    /// `cmp r64, imm8`
    Cmp64Imm8 { lhs: CallerGpr, imm: i8 },
    /// `cmp r64, imm32`
    Cmp64Imm32 { lhs: CallerGpr, imm: i32 },
    /// `test r64, r64`
    Test64RR { lhs: CallerGpr, rhs: CallerGpr },
    /// `cmovcc r32, r32` (zero-extends to 64-bit)
    Cmov32RR { cond: Cond, dst: CallerGpr, src: CallerGpr },
    /// `cmovcc r64, r64`
    Cmov64RR { cond: Cond, dst: CallerGpr, src: CallerGpr },
    /// `jcc rel32` (`0F 8x rel32`)
    JccRel32 { cond: Cond, target: LabelId },
    /// `vmovq xmm, r64` (`C4 E1 F9 6E /r`)
    VmovqXmmFromGpr { dst: VReg, src: CallerGpr },
    /// `vmovd r32, xmm` (`C5 F9 7E /r`, zero-extends to 64-bit)
    VmovdGprFromXmm { dst: CallerGpr, src: VReg },
    /// `vpunpcklqdq xmm, xmm, xmm` (2-byte VEX `66 0F 6C`)
    VpunpcklqdqXmm { dst: VReg, src1: VReg, src2: VReg },
    /// `vpsubb xmm, xmm, xmm` (2-byte VEX `66 0F F8`)
    VpsubbXmm { dst: VReg, src1: VReg, src2: VReg },
    /// `vinserti64x2 zmm, zmm, xmm, imm8` (EVEX `66 0F3A 38 /r ib`, W=1, L'L=10)
    Vinserti64x2Zmm { dst: VReg, src1: VReg, src2: VReg, imm8: u8 },
    /// `vpxord zmm, zmm, zmm` (EVEX `66 0F EF /r`, W=0, L'L=10)
    VpxordZmm { dst: VReg, src1: VReg, src2: VReg },
    /// `vmovdqu8 zmm, [base + disp8_scaled * 64]` (EVEX `F2 0F 6F /r`, W=0, L'L=10)
    Vmovdqu8ZmmLoad { dst: VReg, base: CallerGpr, disp64_units: u8 },
    /// `vpsadbw zmm, zmm, zmm` (EVEX `66 0F F6 /r`, W=0, L'L=10)
    VpsadbwZmm { dst: VReg, src1: VReg, src2: VReg },
    /// `vpdpbusd zmm, zmm, zmm` (EVEX `66 0F38 50 /r`, W=0, L'L=10)
    VpdpbusdZmm { dst: VReg, src1: VReg, src2: VReg },
    /// `vpaddd zmm, zmm, zmm` (EVEX `66 0F FE /r`, W=0, L'L=10)
    VpadddZmm { dst: VReg, src1: VReg, src2: VReg },
    /// `vpslld zmm, zmm, imm8` (EVEX `66 0F 72 /6 ib`, W=0, L'L=10)
    VpslldZmmImm8 { dst: VReg, src: VReg, imm8: u8 },
    /// `vextracti64x4 ymm, zmm, imm8` (EVEX `66 0F3A 3B /r ib`, W=1, L'L=10)
    Vextracti64x4Ymm { dst: VReg, src: VReg, imm8: u8 },
    /// `vpaddd ymm, ymm, ymm` (2-byte VEX `66 0F FE`, L=1)
    VpadddYmm { dst: VReg, src1: VReg, src2: VReg },
    /// `vextracti128 xmm, ymm, imm8` (3-byte VEX `66 0F3A 39 /r ib`, L=1)
    Vextracti128Xmm { dst: VReg, src: VReg, imm8: u8 },
    /// `vpaddd xmm, xmm, xmm` (2-byte VEX `66 0F FE`, L=0)
    VpadddXmm { dst: VReg, src1: VReg, src2: VReg },
    /// `vpshufd xmm, xmm, imm8` (2-byte VEX `66 0F 70 /r ib`, L=0)
    VpshufdXmm { dst: VReg, src: VReg, imm8: u8 },
}

enum AsmItem {
    Inst(AdlerInst),
    Label(LabelId),
    Align32,
}

struct AdlerAsm {
    items: Vec<AsmItem>,
    next_label: usize,
}

impl AdlerAsm {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            next_label: 0,
        }
    }

    fn new_label(&mut self) -> LabelId {
        let id = LabelId(self.next_label);
        self.next_label += 1;
        id
    }

    fn bind(&mut self, label: LabelId) {
        self.items.push(AsmItem::Label(label));
    }

    fn push(&mut self, inst: AdlerInst) {
        self.items.push(AsmItem::Inst(inst));
    }

    fn align32(&mut self) {
        self.items.push(AsmItem::Align32);
    }

    fn emit_rex(buf: &mut Vec<u8>, w: bool, r: bool, x: bool, b: bool) {
        if w || r || x || b {
            let rex = 0x40
                | (u8::from(w) << 3)
                | (u8::from(r) << 2)
                | (u8::from(x) << 1)
                | u8::from(b);
            buf.push(rex);
        }
    }

    /// Encode EVEX 4-byte prefix for `zmm0..zmm15` (no opmask, no broadcast, L'L=10 = 512-bit).
    /// - `map`: 1 = `0F`, 2 = `0F38`, 3 = `0F3A`
    /// - `pp`:  0 = none, 1 = `66`, 2 = `F3`, 3 = `F2`
    /// - `w`:   0 or 1
    /// - `reg`: ModRM.reg register index (`0..=15`)
    /// - `vvvv`: EVEX.vvvv register index (`0..=15`, or `0` when unused)
    /// - `rm`:  ModRM.rm register index (`0..=15`)
    fn emit_evex512(
        buf: &mut Vec<u8>,
        map: u8,
        pp: u8,
        w: bool,
        reg: u8,
        vvvv: u8,
        rm: u8,
    ) {
        let r_inv = u8::from((reg & 8) == 0);
        let x_inv = 1u8; // no SIB index register >= 8
        let b_inv = u8::from((rm & 8) == 0);
        let r_prime_inv = 1u8; // reg < 16
        let p0 = (r_inv << 7) | (x_inv << 6) | (b_inv << 5) | (r_prime_inv << 4) | (map & 0x03);
        let vvvv_inv = (!vvvv) & 0x0F;
        let p1 = (u8::from(w) << 7) | (vvvv_inv << 3) | 0x04 | (pp & 0x03);
        // z=0, L'L=10 (512-bit), b=0, V'=1 (vvvv < 16), aaa=000
        let p2 = 0x48u8;
        buf.extend_from_slice(&[0x62, p0, p1, p2]);
    }

    fn encode_inst(
        inst: AdlerInst,
        buf: &mut Vec<u8>,
        fixups: &mut Vec<(usize, LabelId)>,
    ) -> Result<(), CallError> {
        match inst {
            AdlerInst::Nop => buf.push(0x90),
            AdlerInst::Ret => buf.push(0xC3),
            AdlerInst::Vzeroupper => buf.extend_from_slice(&[0xC5, 0xF8, 0x77]),
            AdlerInst::MovImm32 { dst, imm } => {
                Self::emit_rex(buf, false, false, false, dst.is_ext());
                buf.push(0xB8 + dst.low3());
                buf.extend_from_slice(&imm.to_le_bytes());
            }
            AdlerInst::MovImm64 { dst, imm } => {
                Self::emit_rex(buf, true, false, false, dst.is_ext());
                buf.push(0xB8 + dst.low3());
                buf.extend_from_slice(&imm.to_le_bytes());
            }
            AdlerInst::MovImm64Sext32 { dst, imm } => {
                Self::emit_rex(buf, true, false, false, dst.is_ext());
                buf.push(0xC7);
                buf.push(0xC0 | dst.low3());
                buf.extend_from_slice(&imm.to_le_bytes());
            }
            AdlerInst::Mov32RR { dst, src } => {
                Self::emit_rex(buf, false, src.is_ext(), false, dst.is_ext());
                buf.push(0x89);
                buf.push(0xC0 | (src.low3() << 3) | dst.low3());
            }
            AdlerInst::Mov64RR { dst, src } => {
                Self::emit_rex(buf, true, src.is_ext(), false, dst.is_ext());
                buf.push(0x89);
                buf.push(0xC0 | (src.low3() << 3) | dst.low3());
            }
            AdlerInst::MovzxU8Mem { dst, base } => {
                Self::emit_rex(buf, false, dst.is_ext(), false, base.is_ext());
                buf.extend_from_slice(&[0x0F, 0xB6, (dst.low3() << 3) | base.low3()]);
            }
            AdlerInst::And32Imm32 { dst, imm } => {
                Self::emit_rex(buf, false, false, false, dst.is_ext());
                buf.push(0x81);
                buf.push(0xE0 | dst.low3());
                buf.extend_from_slice(&imm.to_le_bytes());
            }
            AdlerInst::Shr32Imm8 { dst, imm } => {
                Self::emit_rex(buf, false, false, false, dst.is_ext());
                buf.extend_from_slice(&[0xC1, 0xE8 | dst.low3(), imm]);
            }
            AdlerInst::Shl32Imm8 { dst, imm } => {
                Self::emit_rex(buf, false, false, false, dst.is_ext());
                buf.extend_from_slice(&[0xC1, 0xE0 | dst.low3(), imm]);
            }
            AdlerInst::Shr64Imm8 { dst, imm } => {
                Self::emit_rex(buf, true, false, false, dst.is_ext());
                buf.extend_from_slice(&[0xC1, 0xE8 | dst.low3(), imm]);
            }
            AdlerInst::Shl64Imm8 { dst, imm } => {
                Self::emit_rex(buf, true, false, false, dst.is_ext());
                buf.extend_from_slice(&[0xC1, 0xE0 | dst.low3(), imm]);
            }
            AdlerInst::Add32RR { dst, src } => {
                Self::emit_rex(buf, false, src.is_ext(), false, dst.is_ext());
                buf.extend_from_slice(&[0x01, 0xC0 | (src.low3() << 3) | dst.low3()]);
            }
            AdlerInst::Add64RR { dst, src } => {
                Self::emit_rex(buf, true, src.is_ext(), false, dst.is_ext());
                buf.extend_from_slice(&[0x01, 0xC0 | (src.low3() << 3) | dst.low3()]);
            }
            AdlerInst::Add64Imm8 { dst, imm } => {
                Self::emit_rex(buf, true, false, false, dst.is_ext());
                buf.extend_from_slice(&[0x83, 0xC0 | dst.low3(), imm as u8]);
            }
            AdlerInst::Add64Imm32 { dst, imm } => {
                Self::emit_rex(buf, true, false, false, dst.is_ext());
                buf.push(0x81);
                buf.push(0xC0 | dst.low3());
                buf.extend_from_slice(&imm.to_le_bytes());
            }
            AdlerInst::Sub64RR { dst, src } => {
                Self::emit_rex(buf, true, src.is_ext(), false, dst.is_ext());
                buf.extend_from_slice(&[0x29, 0xC0 | (src.low3() << 3) | dst.low3()]);
            }
            AdlerInst::Sub64Imm8 { dst, imm } => {
                Self::emit_rex(buf, true, false, false, dst.is_ext());
                buf.extend_from_slice(&[0x83, 0xE8 | dst.low3(), imm as u8]);
            }
            AdlerInst::Or32RR { dst, src } => {
                Self::emit_rex(buf, false, src.is_ext(), false, dst.is_ext());
                buf.extend_from_slice(&[0x09, 0xC0 | (src.low3() << 3) | dst.low3()]);
            }
            AdlerInst::Imul32Imm8 { dst, src, imm } => {
                Self::emit_rex(buf, false, dst.is_ext(), false, src.is_ext());
                buf.extend_from_slice(&[0x6B, 0xC0 | (dst.low3() << 3) | src.low3(), imm as u8]);
            }
            AdlerInst::Imul64RR { dst, src } => {
                Self::emit_rex(buf, true, dst.is_ext(), false, src.is_ext());
                buf.extend_from_slice(&[0x0F, 0xAF, 0xC0 | (dst.low3() << 3) | src.low3()]);
            }
            AdlerInst::Lea32Disp32 { dst, base, disp } => {
                Self::emit_rex(buf, false, dst.is_ext(), false, base.is_ext());
                buf.push(0x8D);
                buf.push(0x80 | (dst.low3() << 3) | base.low3());
                buf.extend_from_slice(&disp.to_le_bytes());
            }
            AdlerInst::Cmp32Imm32 { lhs, imm } => {
                Self::emit_rex(buf, false, false, false, lhs.is_ext());
                buf.push(0x81);
                buf.push(0xF8 | lhs.low3());
                buf.extend_from_slice(&imm.to_le_bytes());
            }
            AdlerInst::Cmp64RR { lhs, rhs } => {
                Self::emit_rex(buf, true, rhs.is_ext(), false, lhs.is_ext());
                buf.extend_from_slice(&[0x39, 0xC0 | (rhs.low3() << 3) | lhs.low3()]);
            }
            AdlerInst::Cmp64Imm8 { lhs, imm } => {
                Self::emit_rex(buf, true, false, false, lhs.is_ext());
                buf.extend_from_slice(&[0x83, 0xF8 | lhs.low3(), imm as u8]);
            }
            AdlerInst::Cmp64Imm32 { lhs, imm } => {
                Self::emit_rex(buf, true, false, false, lhs.is_ext());
                buf.push(0x81);
                buf.push(0xF8 | lhs.low3());
                buf.extend_from_slice(&imm.to_le_bytes());
            }
            AdlerInst::Test64RR { lhs, rhs } => {
                Self::emit_rex(buf, true, rhs.is_ext(), false, lhs.is_ext());
                buf.extend_from_slice(&[0x85, 0xC0 | (rhs.low3() << 3) | lhs.low3()]);
            }
            AdlerInst::Cmov32RR { cond, dst, src } => {
                Self::emit_rex(buf, false, dst.is_ext(), false, src.is_ext());
                buf.extend_from_slice(&[
                    0x0F,
                    0x40 | cond.cc(),
                    0xC0 | (dst.low3() << 3) | src.low3(),
                ]);
            }
            AdlerInst::Cmov64RR { cond, dst, src } => {
                Self::emit_rex(buf, true, dst.is_ext(), false, src.is_ext());
                buf.extend_from_slice(&[
                    0x0F,
                    0x40 | cond.cc(),
                    0xC0 | (dst.low3() << 3) | src.low3(),
                ]);
            }
            AdlerInst::JccRel32 { cond, target } => {
                buf.push(0x0F);
                buf.push(0x80 | cond.cc());
                let patch_at = buf.len();
                buf.extend_from_slice(&[0, 0, 0, 0]);
                fixups.push((patch_at, target));
            }
            AdlerInst::VmovqXmmFromGpr { dst, src } => {
                // 3-byte VEX: C4 [RXB mmmmm] [W vvvv L pp] 6E /r
                // map=0F (1), W=1, vvvv=1111, L=0, pp=66 (1)
                let r_inv = u8::from(!dst.is_ext());
                let b_inv = u8::from(!src.is_ext());
                let p0 = (r_inv << 7) | (1 << 6) | (b_inv << 5) | 0x01;
                buf.extend_from_slice(&[
                    0xC4,
                    p0,
                    0xF9,
                    0x6E,
                    0xC0 | (dst.low3() << 3) | src.low3(),
                ]);
            }
            AdlerInst::VmovdGprFromXmm { dst, src } => {
                if dst.is_ext() || src.is_ext() {
                    return Err(CallError::new(
                        "E_ADLER_ENCODE",
                        "vmovd requires low registers (< 8)",
                    ));
                }
                buf.extend_from_slice(&[
                    0xC5,
                    0xF9,
                    0x7E,
                    0xC0 | (src.low3() << 3) | dst.low3(),
                ]);
            }
            AdlerInst::VpunpcklqdqXmm { dst, src1, src2 } => {
                if dst.is_ext() || src1.is_ext() || src2.is_ext() {
                    return Err(CallError::new(
                        "E_ADLER_ENCODE",
                        "vpunpcklqdq requires xmm0..xmm7",
                    ));
                }
                let p = 0x80 | (((!src1.code()) & 0x0F) << 3) | 0x01;
                buf.extend_from_slice(&[
                    0xC5,
                    p,
                    0x6C,
                    0xC0 | (dst.low3() << 3) | src2.low3(),
                ]);
            }
            AdlerInst::VpsubbXmm { dst, src1, src2 } => {
                if dst.is_ext() || src1.is_ext() || src2.is_ext() {
                    return Err(CallError::new(
                        "E_ADLER_ENCODE",
                        "vpsubb requires xmm0..xmm7",
                    ));
                }
                let p = 0x80 | (((!src1.code()) & 0x0F) << 3) | 0x01;
                buf.extend_from_slice(&[
                    0xC5,
                    p,
                    0xF8,
                    0xC0 | (dst.low3() << 3) | src2.low3(),
                ]);
            }
            AdlerInst::Vinserti64x2Zmm {
                dst,
                src1,
                src2,
                imm8,
            } => {
                Self::emit_evex512(buf, 3, 1, true, dst.code(), src1.code(), src2.code());
                buf.extend_from_slice(&[0x38, 0xC0 | (dst.low3() << 3) | src2.low3(), imm8]);
            }
            AdlerInst::VpxordZmm { dst, src1, src2 } => {
                Self::emit_evex512(buf, 1, 1, false, dst.code(), src1.code(), src2.code());
                buf.extend_from_slice(&[0xEF, 0xC0 | (dst.low3() << 3) | src2.low3()]);
            }
            AdlerInst::Vmovdqu8ZmmLoad {
                dst,
                base,
                disp64_units,
            } => {
                Self::emit_evex512(buf, 1, 3, false, dst.code(), 0, base.code());
                buf.push(0x6F);
                if disp64_units == 0 {
                    buf.push((dst.low3() << 3) | base.low3());
                } else {
                    buf.push(0x40 | (dst.low3() << 3) | base.low3());
                    buf.push(disp64_units);
                }
            }
            AdlerInst::VpsadbwZmm { dst, src1, src2 } => {
                Self::emit_evex512(buf, 1, 1, false, dst.code(), src1.code(), src2.code());
                buf.extend_from_slice(&[0xF6, 0xC0 | (dst.low3() << 3) | src2.low3()]);
            }
            AdlerInst::VpdpbusdZmm { dst, src1, src2 } => {
                Self::emit_evex512(buf, 2, 1, false, dst.code(), src1.code(), src2.code());
                buf.extend_from_slice(&[0x50, 0xC0 | (dst.low3() << 3) | src2.low3()]);
            }
            AdlerInst::VpadddZmm { dst, src1, src2 } => {
                Self::emit_evex512(buf, 1, 1, false, dst.code(), src1.code(), src2.code());
                buf.extend_from_slice(&[0xFE, 0xC0 | (dst.low3() << 3) | src2.low3()]);
            }
            AdlerInst::VpslldZmmImm8 { dst, src, imm8 } => {
                // EVEX.512.66.0F.W0 72 /6 ib: vvvv = dst, rm = src
                Self::emit_evex512(buf, 1, 1, false, 6, dst.code(), src.code());
                buf.extend_from_slice(&[0x72, 0xF0 | src.low3(), imm8]);
            }
            AdlerInst::Vextracti64x4Ymm { dst, src, imm8 } => {
                // EVEX.512.66.0F3A.W1 3B /r ib: reg = src, rm = dst
                Self::emit_evex512(buf, 3, 1, true, src.code(), 0, dst.code());
                buf.extend_from_slice(&[0x3B, 0xC0 | (src.low3() << 3) | dst.low3(), imm8]);
            }
            AdlerInst::VpadddYmm { dst, src1, src2 } => {
                if dst.is_ext() || src1.is_ext() || src2.is_ext() {
                    return Err(CallError::new(
                        "E_ADLER_ENCODE",
                        "vpaddd ymm requires ymm0..ymm7",
                    ));
                }
                let p = 0x80 | (((!src1.code()) & 0x0F) << 3) | 0x05;
                buf.extend_from_slice(&[
                    0xC5,
                    p,
                    0xFE,
                    0xC0 | (dst.low3() << 3) | src2.low3(),
                ]);
            }
            AdlerInst::Vextracti128Xmm { dst, src, imm8 } => {
                if dst.is_ext() || src.is_ext() {
                    return Err(CallError::new(
                        "E_ADLER_ENCODE",
                        "vextracti128 requires ymm0..ymm7",
                    ));
                }
                buf.extend_from_slice(&[
                    0xC4,
                    0xE3,
                    0x7D,
                    0x39,
                    0xC0 | (src.low3() << 3) | dst.low3(),
                    imm8,
                ]);
            }
            AdlerInst::VpadddXmm { dst, src1, src2 } => {
                if dst.is_ext() || src1.is_ext() || src2.is_ext() {
                    return Err(CallError::new(
                        "E_ADLER_ENCODE",
                        "vpaddd xmm requires xmm0..xmm7",
                    ));
                }
                let p = 0x80 | (((!src1.code()) & 0x0F) << 3) | 0x01;
                buf.extend_from_slice(&[
                    0xC5,
                    p,
                    0xFE,
                    0xC0 | (dst.low3() << 3) | src2.low3(),
                ]);
            }
            AdlerInst::VpshufdXmm { dst, src, imm8 } => {
                if dst.is_ext() || src.is_ext() {
                    return Err(CallError::new(
                        "E_ADLER_ENCODE",
                        "vpshufd requires xmm0..xmm7",
                    ));
                }
                buf.extend_from_slice(&[
                    0xC5,
                    0xF9,
                    0x70,
                    0xC0 | (dst.low3() << 3) | src.low3(),
                    imm8,
                ]);
            }
        }
        Ok(())
    }

    fn assemble(self) -> Result<Vec<u8>, CallError> {
        let mut buf = Vec::with_capacity(1024);
        let mut label_offsets: Vec<Option<usize>> = vec![None; self.next_label];
        let mut fixups: Vec<(usize, LabelId)> = Vec::new();

        for item in self.items {
            match item {
                AsmItem::Inst(inst) => Self::encode_inst(inst, &mut buf, &mut fixups)?,
                AsmItem::Label(id) => {
                    if label_offsets[id.0].is_some() {
                        return Err(CallError::new(
                            "E_ADLER_LABEL",
                            format!("duplicate label {}", id.0),
                        ));
                    }
                    label_offsets[id.0] = Some(buf.len());
                }
                AsmItem::Align32 => {
                    while (buf.len() & 31) != 0 {
                        buf.push(0x90);
                    }
                }
            }
        }

        for (patch_at, target) in fixups {
            let target_off = label_offsets[target.0].ok_or_else(|| {
                CallError::new("E_ADLER_LABEL", format!("unbound label {}", target.0))
            })?;
            let next_ip = patch_at + 4;
            let rel = (target_off as isize) - (next_ip as isize);
            let rel32 = i32::try_from(rel).map_err(|_| {
                CallError::new("E_ADLER_REL32", format!("branch offset {rel} out of i32"))
            })?;
            buf[patch_at..patch_at + 4].copy_from_slice(&rel32.to_le_bytes());
        }

        Ok(buf)
    }
}

/// Emit horizontal sum of all 16 `u32` lanes of `src` into 32-bit `dst_gpr` (clobbers `src`, `V5`).
fn emit_hsum16_u32(asm: &mut AdlerAsm, src: VReg, dst_gpr: CallerGpr) {
    use AdlerInst as I;
    use VReg as V;
    asm.push(I::Vextracti64x4Ymm {
        dst: V::V5,
        src,
        imm8: 1,
    });
    asm.push(I::VpadddYmm {
        dst: src,
        src1: src,
        src2: V::V5,
    });
    asm.push(I::Vextracti128Xmm {
        dst: V::V5,
        src,
        imm8: 1,
    });
    asm.push(I::VpadddXmm {
        dst: src,
        src1: src,
        src2: V::V5,
    });
    asm.push(I::VpshufdXmm {
        dst: V::V5,
        src,
        imm8: 0xEE,
    });
    asm.push(I::VpadddXmm {
        dst: src,
        src1: src,
        src2: V::V5,
    });
    asm.push(I::VpshufdXmm {
        dst: V::V5,
        src,
        imm8: 0x55,
    });
    asm.push(I::VpadddXmm {
        dst: src,
        src1: src,
        src2: V::V5,
    });
    asm.push(I::VmovdGprFromXmm { dst: dst_gpr, src });
}

/// Emit horizontal sum of the 8 even `u32` lanes of `src` (output of `vpsadbw` accumulation)
/// into 32-bit `dst_gpr` (clobbers `src`, `V5`).
fn emit_hsum8_even_u32(asm: &mut AdlerAsm, src: VReg, dst_gpr: CallerGpr) {
    use AdlerInst as I;
    use VReg as V;
    asm.push(I::Vextracti64x4Ymm {
        dst: V::V5,
        src,
        imm8: 1,
    });
    asm.push(I::VpadddYmm {
        dst: src,
        src1: src,
        src2: V::V5,
    });
    asm.push(I::Vextracti128Xmm {
        dst: V::V5,
        src,
        imm8: 1,
    });
    asm.push(I::VpadddXmm {
        dst: src,
        src1: src,
        src2: V::V5,
    });
    asm.push(I::VpshufdXmm {
        dst: V::V5,
        src,
        imm8: 0xEE,
    });
    asm.push(I::VpadddXmm {
        dst: src,
        src1: src,
        src2: V::V5,
    });
    asm.push(I::VmovdGprFromXmm { dst: dst_gpr, src });
}

/// Emit division-free base-`2^16` modulo-65521 reduction on `reg`:
/// - 1 fold + conditional subtract (exact for all `reg < 2^21`) when `two_stage == false`
/// - 2 folds + conditional subtract (exact for all `reg < 2^32`) when `two_stage == true`
/// Uses `scratch` (`Rdi`) as temporary.
fn emit_mod65521_fold(asm: &mut AdlerAsm, reg: CallerGpr, scratch: CallerGpr, two_stage: bool) {
    use AdlerInst as I;
    let stages = if two_stage { 2 } else { 1 };
    for _ in 0..stages {
        asm.push(I::Mov32RR {
            dst: scratch,
            src: reg,
        });
        asm.push(I::And32Imm32 {
            dst: scratch,
            imm: 0xFFFF,
        });
        asm.push(I::Shr32Imm8 { dst: reg, imm: 16 });
        asm.push(I::Imul32Imm8 {
            dst: reg,
            src: reg,
            imm: 15,
        });
        asm.push(I::Add32RR {
            dst: reg,
            src: scratch,
        });
    }
    asm.push(I::Lea32Disp32 {
        dst: scratch,
        base: reg,
        disp: -65_521,
    });
    asm.push(I::Cmp32Imm32 {
        lhs: reg,
        imm: 65_521,
    });
    asm.push(I::Cmov32RR {
        cond: Cond::Ae,
        dst: reg,
        src: scratch,
    });
}

/// Emit standalone PIC x86-64 AVX-512 VNNI/BW machine code for `noble_adler32`.
pub fn emit_adler32_avx512_text() -> Result<Vec<u8>, CallError> {
    use AdlerInst as I;
    use CallerGpr as R;
    use Cond as CC;
    use VReg as V;

    let mut asm = AdlerAsm::new();
    let l_bad_len = asm.new_label();
    let l_scalar_only = asm.new_label();
    let l_chunk256 = asm.new_label();
    let l_loop256 = asm.new_label();
    let l_tail64 = asm.new_label();
    let l_loop64 = asm.new_label();
    let l_tail_bytes_avx = asm.new_label();
    let l_byte_loop = asm.new_label();
    let l_final_mod = asm.new_label();

    // 1. Fail-closed entry length check: (uint64_t)len > 2^30 => return -1.
    asm.push(I::MovImm32 {
        dst: R::Rax,
        imm: 0x4000_0000,
    });
    asm.push(I::Cmp64RR {
        lhs: R::Rcx,
        rhs: R::Rax,
    });
    asm.push(I::JccRel32 {
        cond: CC::A,
        target: l_bad_len,
    });

    // 2. Unpack and normalize initial s1 (r8) and s2 (r9) into [0, 65520].
    asm.push(I::Mov32RR {
        dst: R::R8,
        src: R::Rdx,
    });
    asm.push(I::And32Imm32 {
        dst: R::R8,
        imm: 0xFFFF,
    });
    asm.push(I::Lea32Disp32 {
        dst: R::Rax,
        base: R::R8,
        disp: -65_521,
    });
    asm.push(I::Cmp32Imm32 {
        lhs: R::R8,
        imm: 65_521,
    });
    asm.push(I::Cmov32RR {
        cond: CC::Ae,
        dst: R::R8,
        src: R::Rax,
    });

    asm.push(I::Mov32RR {
        dst: R::R9,
        src: R::Rdx,
    });
    asm.push(I::Shr32Imm8 {
        dst: R::R9,
        imm: 16,
    });
    asm.push(I::And32Imm32 {
        dst: R::R9,
        imm: 0xFFFF,
    });
    asm.push(I::Lea32Disp32 {
        dst: R::Rax,
        base: R::R9,
        disp: -65_521,
    });
    asm.push(I::Cmp32Imm32 {
        lhs: R::R9,
        imm: 65_521,
    });
    asm.push(I::Cmov32RR {
        cond: CC::Ae,
        dst: R::R9,
        src: R::Rax,
    });

    // 3. Short inputs (< 64 bytes) skip AVX-512 setup entirely.
    asm.push(I::Cmp64Imm8 {
        lhs: R::Rcx,
        imm: 64,
    });
    asm.push(I::JccRel32 {
        cond: CC::B,
        target: l_scalar_only,
    });

    // 4. Register-only PIC constant setup:
    //    zmm0 = [0; 64]
    //    zmm1 = [64, 63, 62, ..., 1]
    asm.push(I::VpxordZmm {
        dst: V::V0,
        src1: V::V0,
        src2: V::V0,
    });
    asm.push(I::MovImm64 {
        dst: R::Rax,
        imm: 0x393A_3B3C_3D3E_3F40,
    });
    asm.push(I::MovImm64 {
        dst: R::Rdx,
        imm: 0x3132_3334_3536_3738,
    });
    asm.push(I::VmovqXmmFromGpr {
        dst: V::V1,
        src: R::Rax,
    });
    asm.push(I::VmovqXmmFromGpr {
        dst: V::V2,
        src: R::Rdx,
    });
    asm.push(I::VpunpcklqdqXmm {
        dst: V::V1,
        src1: V::V1,
        src2: V::V2,
    });
    asm.push(I::MovImm64 {
        dst: R::Rax,
        imm: 0x1010_1010_1010_1010,
    });
    asm.push(I::VmovqXmmFromGpr {
        dst: V::V2,
        src: R::Rax,
    });
    asm.push(I::VpunpcklqdqXmm {
        dst: V::V2,
        src1: V::V2,
        src2: V::V2,
    });
    asm.push(I::VpsubbXmm {
        dst: V::V3,
        src1: V::V1,
        src2: V::V2,
    });
    asm.push(I::VpsubbXmm {
        dst: V::V4,
        src1: V::V3,
        src2: V::V2,
    });
    asm.push(I::VpsubbXmm {
        dst: V::V5,
        src1: V::V4,
        src2: V::V2,
    });
    asm.push(I::Vinserti64x2Zmm {
        dst: V::V1,
        src1: V::V1,
        src2: V::V3,
        imm8: 1,
    });
    asm.push(I::Vinserti64x2Zmm {
        dst: V::V1,
        src1: V::V1,
        src2: V::V4,
        imm8: 2,
    });
    asm.push(I::Vinserti64x2Zmm {
        dst: V::V1,
        src1: V::V1,
        src2: V::V5,
        imm8: 3,
    });

    // 5. Outer 256-byte chunk loop (up to 21 * 256 = 5376 <= NMAX = 5552 bytes per reduction).
    asm.push(I::Cmp64Imm32 {
        lhs: R::Rcx,
        imm: 256,
    });
    asm.push(I::JccRel32 {
        cond: CC::B,
        target: l_tail64,
    });

    asm.bind(l_chunk256);
    asm.push(I::Mov64RR {
        dst: R::Rax,
        src: R::Rcx,
    });
    asm.push(I::Shr64Imm8 {
        dst: R::Rax,
        imm: 8,
    });
    asm.push(I::MovImm32 {
        dst: R::Rdx,
        imm: ADLER32_MAX_BLOCKS_256,
    });
    asm.push(I::Cmp64RR {
        lhs: R::Rax,
        rhs: R::Rdx,
    });
    asm.push(I::Cmov64RR {
        cond: CC::A,
        dst: R::Rax,
        src: R::Rdx,
    });
    asm.push(I::Mov64RR {
        dst: R::R10,
        src: R::Rax,
    });

    // Zero the 7 vector accumulators: vs1(zmm2), vs1_acc(zmm3), vs2_0..3(zmm4..7), vs_0(zmm8).
    for acc in [V::V2, V::V3, V::V4, V::V5, V::V6, V::V7, V::V8] {
        asm.push(I::VpxordZmm {
            dst: acc,
            src1: acc,
            src2: acc,
        });
    }

    // Align the 256-byte hot loop to 32 bytes for Zen 5 op-cache throughput.
    asm.align32();
    asm.bind(l_loop256);

    // First 128 bytes: [rsi + 0..63] and [rsi + 64..127]
    asm.push(I::Vmovdqu8ZmmLoad {
        dst: V::V12,
        base: R::Rsi,
        disp64_units: 0,
    });
    asm.push(I::Vmovdqu8ZmmLoad {
        dst: V::V13,
        base: R::Rsi,
        disp64_units: 1,
    });
    asm.push(I::VpadddZmm {
        dst: V::V3,
        src1: V::V3,
        src2: V::V2,
    });
    asm.push(I::VpsadbwZmm {
        dst: V::V14,
        src1: V::V12,
        src2: V::V0,
    });
    asm.push(I::VpsadbwZmm {
        dst: V::V15,
        src1: V::V13,
        src2: V::V0,
    });
    asm.push(I::VpdpbusdZmm {
        dst: V::V4,
        src1: V::V12,
        src2: V::V1,
    });
    asm.push(I::VpdpbusdZmm {
        dst: V::V5,
        src1: V::V13,
        src2: V::V1,
    });
    asm.push(I::VpadddZmm {
        dst: V::V8,
        src1: V::V8,
        src2: V::V14,
    });
    asm.push(I::VpadddZmm {
        dst: V::V14,
        src1: V::V14,
        src2: V::V15,
    });
    asm.push(I::VpadddZmm {
        dst: V::V2,
        src1: V::V2,
        src2: V::V14,
    });

    // Second 128 bytes: [rsi + 128..191] and [rsi + 192..255]
    asm.push(I::Vmovdqu8ZmmLoad {
        dst: V::V12,
        base: R::Rsi,
        disp64_units: 2,
    });
    asm.push(I::Vmovdqu8ZmmLoad {
        dst: V::V13,
        base: R::Rsi,
        disp64_units: 3,
    });
    asm.push(I::VpadddZmm {
        dst: V::V3,
        src1: V::V3,
        src2: V::V2,
    });
    asm.push(I::VpsadbwZmm {
        dst: V::V14,
        src1: V::V12,
        src2: V::V0,
    });
    asm.push(I::VpsadbwZmm {
        dst: V::V15,
        src1: V::V13,
        src2: V::V0,
    });
    asm.push(I::VpdpbusdZmm {
        dst: V::V6,
        src1: V::V12,
        src2: V::V1,
    });
    asm.push(I::VpdpbusdZmm {
        dst: V::V7,
        src1: V::V13,
        src2: V::V1,
    });
    asm.push(I::VpadddZmm {
        dst: V::V8,
        src1: V::V8,
        src2: V::V14,
    });
    asm.push(I::VpadddZmm {
        dst: V::V14,
        src1: V::V14,
        src2: V::V15,
    });
    asm.push(I::VpadddZmm {
        dst: V::V2,
        src1: V::V2,
        src2: V::V14,
    });

    asm.push(I::Add64Imm32 {
        dst: R::Rsi,
        imm: 256,
    });
    asm.push(I::Sub64Imm8 {
        dst: R::Rax,
        imm: 1,
    });
    asm.push(I::JccRel32 {
        cond: CC::Ne,
        target: l_loop256,
    });

    // Combine s2 vector contributions: zmm4 = 128*zmm3 + 64*zmm8 + (zmm4+zmm5+zmm6+zmm7).
    asm.push(I::VpslldZmmImm8 {
        dst: V::V3,
        src: V::V3,
        imm8: 7,
    });
    asm.push(I::VpslldZmmImm8 {
        dst: V::V8,
        src: V::V8,
        imm8: 6,
    });
    asm.push(I::VpadddZmm {
        dst: V::V4,
        src1: V::V4,
        src2: V::V5,
    });
    asm.push(I::VpadddZmm {
        dst: V::V6,
        src1: V::V6,
        src2: V::V7,
    });
    asm.push(I::VpadddZmm {
        dst: V::V4,
        src1: V::V4,
        src2: V::V6,
    });
    asm.push(I::VpadddZmm {
        dst: V::V3,
        src1: V::V3,
        src2: V::V8,
    });
    asm.push(I::VpadddZmm {
        dst: V::V4,
        src1: V::V4,
        src2: V::V3,
    });

    emit_hsum16_u32(&mut asm, V::V4, R::Rdx);
    emit_hsum8_even_u32(&mut asm, V::V2, R::Rax);

    // Update scalar s2 (r9), s1 (r8), rem (rcx), and fold mod 65521.
    asm.push(I::Shl64Imm8 {
        dst: R::R10,
        imm: 8,
    });
    asm.push(I::Sub64RR {
        dst: R::Rcx,
        src: R::R10,
    });
    asm.push(I::Imul64RR {
        dst: R::R10,
        src: R::R8,
    });
    asm.push(I::Add64RR {
        dst: R::R9,
        src: R::R10,
    });
    asm.push(I::Add64RR {
        dst: R::R9,
        src: R::Rdx,
    });
    asm.push(I::Add64RR {
        dst: R::R8,
        src: R::Rax,
    });

    emit_mod65521_fold(&mut asm, R::R8, R::Rdi, false);
    emit_mod65521_fold(&mut asm, R::R9, R::Rdi, true);

    asm.push(I::Cmp64Imm32 {
        lhs: R::Rcx,
        imm: 256,
    });
    asm.push(I::JccRel32 {
        cond: CC::Ae,
        target: l_chunk256,
    });

    // 6. Remaining 64-byte blocks (at most 3 blocks: 64, 128, or 192 bytes).
    asm.bind(l_tail64);
    asm.push(I::Cmp64Imm8 {
        lhs: R::Rcx,
        imm: 64,
    });
    asm.push(I::JccRel32 {
        cond: CC::B,
        target: l_tail_bytes_avx,
    });

    asm.push(I::Mov64RR {
        dst: R::Rax,
        src: R::Rcx,
    });
    asm.push(I::Shr64Imm8 {
        dst: R::Rax,
        imm: 6,
    });
    asm.push(I::Mov64RR {
        dst: R::R10,
        src: R::Rax,
    });
    for acc in [V::V2, V::V3, V::V4] {
        asm.push(I::VpxordZmm {
            dst: acc,
            src1: acc,
            src2: acc,
        });
    }

    asm.bind(l_loop64);
    asm.push(I::Vmovdqu8ZmmLoad {
        dst: V::V12,
        base: R::Rsi,
        disp64_units: 0,
    });
    asm.push(I::VpadddZmm {
        dst: V::V3,
        src1: V::V3,
        src2: V::V2,
    });
    asm.push(I::VpsadbwZmm {
        dst: V::V14,
        src1: V::V12,
        src2: V::V0,
    });
    asm.push(I::VpdpbusdZmm {
        dst: V::V4,
        src1: V::V12,
        src2: V::V1,
    });
    asm.push(I::VpadddZmm {
        dst: V::V2,
        src1: V::V2,
        src2: V::V14,
    });
    asm.push(I::Add64Imm8 {
        dst: R::Rsi,
        imm: 64,
    });
    asm.push(I::Sub64Imm8 {
        dst: R::Rax,
        imm: 1,
    });
    asm.push(I::JccRel32 {
        cond: CC::Ne,
        target: l_loop64,
    });

    asm.push(I::VpslldZmmImm8 {
        dst: V::V3,
        src: V::V3,
        imm8: 6,
    });
    asm.push(I::VpadddZmm {
        dst: V::V4,
        src1: V::V4,
        src2: V::V3,
    });

    emit_hsum16_u32(&mut asm, V::V4, R::Rdx);
    emit_hsum8_even_u32(&mut asm, V::V2, R::Rax);

    asm.push(I::Shl64Imm8 {
        dst: R::R10,
        imm: 6,
    });
    asm.push(I::Sub64RR {
        dst: R::Rcx,
        src: R::R10,
    });
    asm.push(I::Imul64RR {
        dst: R::R10,
        src: R::R8,
    });
    asm.push(I::Add64RR {
        dst: R::R9,
        src: R::R10,
    });
    asm.push(I::Add64RR {
        dst: R::R9,
        src: R::Rdx,
    });
    asm.push(I::Add64RR {
        dst: R::R8,
        src: R::Rax,
    });

    // 7. Clean AVX-512 upper-lane teardown + scalar 0..63 byte tail.
    asm.bind(l_tail_bytes_avx);
    asm.push(I::Vzeroupper);

    asm.bind(l_scalar_only);
    asm.push(I::Test64RR {
        lhs: R::Rcx,
        rhs: R::Rcx,
    });
    asm.push(I::JccRel32 {
        cond: CC::E,
        target: l_final_mod,
    });

    asm.bind(l_byte_loop);
    asm.push(I::MovzxU8Mem {
        dst: R::Rax,
        base: R::Rsi,
    });
    asm.push(I::Add32RR {
        dst: R::R8,
        src: R::Rax,
    });
    asm.push(I::Add32RR {
        dst: R::R9,
        src: R::R8,
    });
    asm.push(I::Add64Imm8 {
        dst: R::Rsi,
        imm: 1,
    });
    asm.push(I::Sub64Imm8 {
        dst: R::Rcx,
        imm: 1,
    });
    asm.push(I::JccRel32 {
        cond: CC::Ne,
        target: l_byte_loop,
    });

    // 8. Final mod-65521 fold and pack (s2 << 16) | s1 into rax.
    asm.bind(l_final_mod);
    emit_mod65521_fold(&mut asm, R::R8, R::Rdi, false);
    emit_mod65521_fold(&mut asm, R::R9, R::Rdi, true);

    asm.push(I::Mov32RR {
        dst: R::Rax,
        src: R::R9,
    });
    asm.push(I::Shl32Imm8 {
        dst: R::Rax,
        imm: 16,
    });
    asm.push(I::Or32RR {
        dst: R::Rax,
        src: R::R8,
    });
    asm.push(I::Ret);

    // 9. Fail-closed refusal exit for (uint64_t)len > 2^30.
    asm.bind(l_bad_len);
    asm.push(I::MovImm64Sext32 {
        dst: R::Rax,
        imm: -1,
    });
    asm.push(I::Ret);

    asm.assemble()
}

/// Package the emitted AVX-512 VNNI Adler-32 `.text` image into a standalone, loader-view-clean
/// W^X ELF64 `ET_DYN` shared object exporting `noble_adler32` (zero relocations, zero `DT_NEEDED`).
pub fn package_adler32_avx512_so() -> Result<Vec<u8>, CallError> {
    let text = emit_adler32_avx512_text()?;
    package_linked_pic_elf64_so("noble_adler32", &text, &[])
}

/// Compute the canonical BLAKE3 hex digest of the emitted AVX-512 VNNI Adler-32 `.text` bytes.
pub fn adler32_avx512_text_blake3() -> Result<String, CallError> {
    let text = emit_adler32_avx512_text()?;
    Ok(hash_pcc_text_bytes(&text))
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only;

    #[test]
    fn emitted_text_has_stable_length_and_hash() {
        let text = emit_adler32_avx512_text().expect("emit adler32 avx512");
        let hash = hash_pcc_text_bytes(&text);
        eprintln!("LEN={} BLAKE3={}", text.len(), hash);
        assert_eq!(text.len(), ADLER32_AVX512_TEXT_LEN, "text len mismatch");
        assert_eq!(hash, ADLER32_AVX512_TEXT_BLAKE3, "text blake3 mismatch");
    }

    #[test]
    fn packaged_so_passes_loader_view_extraction() {
        let text = emit_adler32_avx512_text().expect("emit adler32 avx512");
        let elf = package_adler32_avx512_so().expect("package so");
        let extracted =
            extract_elf_dynamic_symbol_text_loader_view_only(&elf, "noble_adler32", 262_144)
                .expect("loader-view extraction must succeed");
        assert_eq!(extracted.bytes, text);
    }

    #[test]
    fn reference_matches_rfc1950_kats() {
        assert_eq!(adler32_reference(1, b""), 0x0000_0001);
        assert_eq!(adler32_reference(1, b"Wikipedia"), 0x11e6_0398);
        let p1 = adler32_reference(1, b"Wiki");
        let p2 = adler32_reference(p1, b"pedia");
        assert_eq!(p2, 0x11e6_0398);
        assert_eq!(adler32_reference_checked(1, -1, b""), -1);
        assert_eq!(
            adler32_reference_checked(1, (ADLER32_MAX_LEN + 1) as i64, b""),
            -1
        );
    }
}
