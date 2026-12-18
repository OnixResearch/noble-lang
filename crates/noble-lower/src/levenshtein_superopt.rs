#![forbid(unsafe_code)]
//! Superoptimized native x86-64 + BMI1 Myers bit-parallel Levenshtein distance kernel
//! (`noble_levenshtein`), matching the exact System V AMD64 4-argument ABI of
//! `kernels/search/levenshtein.nssa`:
//!
//! ```c
//! int64_t noble_levenshtein(uint64_t *ctx, const uint8_t *io, uint64_t m, uint64_t n);
//! ```
//!
//! Architecture (pure scalar x86-64 + BMI1 `andn`, zero vector arithmetic; AVX2 `vpxor`/`vmovdqu`
//! used strictly for bulk zero-initialization of `PEQ` when `n >= 48` or `m > 64`):
//! 1. **Zero-frame fast admission + `m == 0` / `m == 1`:** Returns `-1` on `n > 1073741823 || m > n`,
//!    `n` on `m == 0`, and scalar scan on `m == 1` with zero callee-saved pushes and zero stack frame.
//! 2. **1-word register-resident fast path (`2 <= m <= 64`, `W == 1`):** Keeps `vp`, `vn`, `score`,
//!    `tpos` 100% in GPRs with zero inner-loop memory stores, zero stack frame (only 3 callee-saved
//!    pushes), algebraic BMI1 `andn` critical-path reduction (`~(xh | vp) = ~u & ~(vp | eq)`,
//!    `mh = (~u & vp) | t`, `~(sp | xv) = ~sp & ~xv`), and off-critical-path `bt`/`adc`/`sbb` score
//!    updates. Uses sparse `PEQ` clearing for `n < 48` and AVX2 128 B/iter zeroing for `n >= 48`.
//! 3. **4-word register-resident fast path (`193 <= m <= 256`, `W == 4`):** Holds all 4 `(pv, mv)`
//!    pairs directly in `r8..r15` (zero DP-array memory traffic), chains all 4 word carries back-to-back
//!    via hardware `add`/`adc`/`adc`/`adc` (`carryOut == mh[63]`), and propagates shift carries with
//!    full-width `shr 63` (zero partial-register stalls) + BMI1 `andn`.
//! 4. **General multi-word path (`W >= 2`, `W != 4`, including `1024x1024` `W == 16`):** 4-word
//!    unrolled chained-`adc` inner loop extracting `mhc_out` immediately via dependency-breaking
//!    `mov r12d, 0; adc r12, 0` after the 4th `adc` (1.5 cycles/word horizontal carry), full-width
//!    `shr 63` shift-carry propagation, 1-word tail loop (`W % 4` words), and a single post-loop
//!    `bt`/`adc`/`sbb` score probe on `(ph_{W-1}, mh_{W-1})`.

use crate::nssa_call_emit::package_linked_pic_elf64_so;
use noble_ssa::nssa_call_ir::CallError;

/// Exact ABI symbol exported by packaged shared objects.
pub const LEVENSHTEIN_SUPEROPT_SYMBOL: &str = "noble_levenshtein";

/// Maximum admitted length `n` (`2^30 - 1`), matching `kernels/search/levenshtein.nssa`.
pub const LEVENSHTEIN_MAX_LEN: u64 = 1_073_741_823;

/// ISA features required by the emitted machine code.
pub const LEVENSHTEIN_SUPEROPT_ISA_REQUIRED: &str = "x86_64+bmi1+avx2";

/// Static stack bound beyond the 8-byte return address (6 pushes = 48 B + 72 B frame = 120 B).
pub const LEVENSHTEIN_SUPEROPT_STATIC_STACK_BYTES: usize = 120;

/// 64-bit architectural general-purpose registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Reg {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}

impl Reg {
    #[inline]
    const fn enc(self) -> u8 {
        self as u8
    }

    #[inline]
    const fn low3(self) -> u8 {
        self.enc() & 7
    }

    #[inline]
    const fn is_ext(self) -> bool {
        self.enc() >= 8
    }

    #[inline]
    const fn hi_bit(self) -> u8 {
        if self.is_ext() { 1 } else { 0 }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Cond {
    E = 0x84,
    Ne = 0x85,
    B = 0x82,
    Ae = 0x83,
    A = 0x87,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Label(usize);

#[derive(Clone, Copy, Debug)]
struct Fixup {
    imm_off: usize,
    next_pc: usize,
    target: Label,
}

/// Self-contained `#![forbid(unsafe_code)]` x86-64 + BMI1 + AVX2 zero-init emitter.
struct Asm {
    code: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<Fixup>,
}

impl Asm {
    fn new() -> Self {
        Self {
            code: Vec::with_capacity(2048),
            labels: Vec::new(),
            fixups: Vec::new(),
        }
    }

    fn label(&mut self) -> Label {
        let id = self.labels.len();
        self.labels.push(None);
        Label(id)
    }

    fn bind(&mut self, l: Label) {
        self.labels[l.0] = Some(self.code.len());
    }

    fn align16(&mut self) {
        while (self.code.len() & 15) != 0 {
            self.b(0x90);
        }
    }

    #[inline]
    fn b(&mut self, byte: u8) {
        self.code.push(byte);
    }

    #[inline]
    fn u32_le(&mut self, v: u32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn rex(&mut self, w: bool, r: bool, x: bool, b: bool) {
        let val = 0x40
            | (u8::from(w) << 3)
            | (u8::from(r) << 2)
            | (u8::from(x) << 1)
            | u8::from(b);
        self.b(val);
    }

    #[inline]
    fn modrm(&mut self, mode: u8, reg: u8, rm: u8) {
        self.b(((mode & 3) << 6) | ((reg & 7) << 3) | (rm & 7));
    }

    #[inline]
    fn sib(&mut self, scale_bits: u8, idx: u8, base: u8) {
        self.b(((scale_bits & 3) << 6) | ((idx & 7) << 3) | (base & 7));
    }

    fn emit_mem_disp(&mut self, reg_field: u8, base: Reg, disp: i32) {
        let needs_sib = base.low3() == 4;
        let needs_disp8 = disp != 0 || base.low3() == 5;
        if !needs_disp8 {
            self.modrm(0, reg_field, base.low3());
            if needs_sib {
                self.sib(0, 4, base.low3());
            }
        } else if (-128..=127).contains(&disp) {
            self.modrm(1, reg_field, base.low3());
            if needs_sib {
                self.sib(0, 4, base.low3());
            }
            self.b(disp as i8 as u8);
        } else {
            self.modrm(2, reg_field, base.low3());
            if needs_sib {
                self.sib(0, 4, base.low3());
            }
            self.u32_le(disp as u32);
        }
    }

    fn emit_mem_sib(&mut self, reg_field: u8, base: Reg, idx: Reg, scale_bits: u8, disp: i32) {
        debug_assert_ne!(idx, Reg::Rsp);
        let needs_disp8 = disp != 0 || base.low3() == 5;
        if !needs_disp8 {
            self.modrm(0, reg_field, 4);
            self.sib(scale_bits, idx.low3(), base.low3());
        } else if (-128..=127).contains(&disp) {
            self.modrm(1, reg_field, 4);
            self.sib(scale_bits, idx.low3(), base.low3());
            self.b(disp as i8 as u8);
        } else {
            self.modrm(2, reg_field, 4);
            self.sib(scale_bits, idx.low3(), base.low3());
            self.u32_le(disp as u32);
        }
    }

    fn push(&mut self, r: Reg) {
        if r.is_ext() {
            self.b(0x41);
        }
        self.b(0x50 + r.low3());
    }

    fn pop(&mut self, r: Reg) {
        if r.is_ext() {
            self.b(0x41);
        }
        self.b(0x58 + r.low3());
    }

    fn ret(&mut self) {
        self.b(0xC3);
    }

    fn mov_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(true, src.is_ext(), false, dst.is_ext());
        self.b(0x89);
        self.modrm(3, src.low3(), dst.low3());
    }

    fn mov_r32_imm32(&mut self, dst: Reg, imm: u32) {
        if dst.is_ext() {
            self.b(0x41);
        }
        self.b(0xB8 + dst.low3());
        self.u32_le(imm);
    }

    fn mov_r64_imm32s(&mut self, dst: Reg, imm: i32) {
        self.rex(true, false, false, dst.is_ext());
        self.b(0xC7);
        self.modrm(3, 0, dst.low3());
        self.u32_le(imm as u32);
    }

    fn xor_zero(&mut self, r: Reg) {
        if r.is_ext() {
            self.b(0x45);
        }
        self.b(0x31);
        self.modrm(3, r.low3(), r.low3());
    }

    fn mov_load64(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.is_ext(), false, base.is_ext());
        self.b(0x8B);
        self.emit_mem_disp(dst.low3(), base, disp);
    }

    fn mov_store64(&mut self, base: Reg, disp: i32, src: Reg) {
        self.rex(true, src.is_ext(), false, base.is_ext());
        self.b(0x89);
        self.emit_mem_disp(src.low3(), base, disp);
    }

    fn mov_load64_sib(&mut self, dst: Reg, base: Reg, idx: Reg, scale_bits: u8, disp: i32) {
        self.rex(true, dst.is_ext(), idx.is_ext(), base.is_ext());
        self.b(0x8B);
        self.emit_mem_sib(dst.low3(), base, idx, scale_bits, disp);
    }

    fn mov_store64_sib(&mut self, base: Reg, idx: Reg, scale_bits: u8, disp: i32, src: Reg) {
        self.rex(true, src.is_ext(), idx.is_ext(), base.is_ext());
        self.b(0x89);
        self.emit_mem_sib(src.low3(), base, idx, scale_bits, disp);
    }

    fn movzx_u8_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        if dst.is_ext() || base.is_ext() {
            self.rex(false, dst.is_ext(), false, base.is_ext());
        }
        self.b(0x0F);
        self.b(0xB6);
        self.emit_mem_disp(dst.low3(), base, disp);
    }

    fn movzx_u8_sib(&mut self, dst: Reg, base: Reg, idx: Reg) {
        if dst.is_ext() || idx.is_ext() || base.is_ext() {
            self.rex(false, dst.is_ext(), idx.is_ext(), base.is_ext());
        }
        self.b(0x0F);
        self.b(0xB6);
        self.emit_mem_sib(dst.low3(), base, idx, 0, 0);
    }

    fn lea_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.is_ext(), false, base.is_ext());
        self.b(0x8D);
        self.emit_mem_disp(dst.low3(), base, disp);
    }

    fn lea_sib(&mut self, dst: Reg, base: Reg, idx: Reg, scale_bits: u8, disp: i32) {
        self.rex(true, dst.is_ext(), idx.is_ext(), base.is_ext());
        self.b(0x8D);
        self.emit_mem_sib(dst.low3(), base, idx, scale_bits, disp);
    }

    fn alu_rr(&mut self, opcode: u8, dst: Reg, src: Reg) {
        self.rex(true, src.is_ext(), false, dst.is_ext());
        self.b(opcode);
        self.modrm(3, src.low3(), dst.low3());
    }

    fn add_rr(&mut self, dst: Reg, src: Reg) {
        self.alu_rr(0x01, dst, src);
    }
    fn adc_rr(&mut self, dst: Reg, src: Reg) {
        self.alu_rr(0x11, dst, src);
    }
    fn or_rr(&mut self, dst: Reg, src: Reg) {
        self.alu_rr(0x09, dst, src);
    }
    fn and_rr(&mut self, dst: Reg, src: Reg) {
        self.alu_rr(0x21, dst, src);
    }
    fn sub_rr(&mut self, dst: Reg, src: Reg) {
        self.alu_rr(0x29, dst, src);
    }
    fn xor_rr(&mut self, dst: Reg, src: Reg) {
        self.alu_rr(0x31, dst, src);
    }
    fn cmp_rr(&mut self, lhs: Reg, rhs: Reg) {
        self.alu_rr(0x39, lhs, rhs);
    }
    fn test_rr(&mut self, lhs: Reg, rhs: Reg) {
        self.alu_rr(0x85, lhs, rhs);
    }

    fn or_r_mem(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.is_ext(), false, base.is_ext());
        self.b(0x0B);
        self.emit_mem_disp(dst.low3(), base, disp);
    }

    fn or_mem_sib_r(&mut self, base: Reg, idx: Reg, scale_bits: u8, disp: i32, src: Reg) {
        self.rex(true, src.is_ext(), idx.is_ext(), base.is_ext());
        self.b(0x09);
        self.emit_mem_sib(src.low3(), base, idx, scale_bits, disp);
    }

    fn alu_ri8(&mut self, ext: u8, dst: Reg, imm8: i8) {
        self.rex(true, false, false, dst.is_ext());
        self.b(0x83);
        self.modrm(3, ext, dst.low3());
        self.b(imm8 as u8);
    }

    fn add_ri8(&mut self, dst: Reg, imm8: i8) {
        self.alu_ri8(0, dst, imm8);
    }
    fn adc_ri8(&mut self, dst: Reg, imm8: i8) {
        self.alu_ri8(2, dst, imm8);
    }
    fn sbb_ri8(&mut self, dst: Reg, imm8: i8) {
        self.alu_ri8(3, dst, imm8);
    }
    fn and_ri8(&mut self, dst: Reg, imm8: i8) {
        self.alu_ri8(4, dst, imm8);
    }
    fn sub_ri8(&mut self, dst: Reg, imm8: i8) {
        self.alu_ri8(5, dst, imm8);
    }
    fn cmp_ri8(&mut self, dst: Reg, imm8: i8) {
        self.alu_ri8(7, dst, imm8);
    }

    fn add_ri32(&mut self, dst: Reg, imm32: i32) {
        self.rex(true, false, false, dst.is_ext());
        self.b(0x81);
        self.modrm(3, 0, dst.low3());
        self.u32_le(imm32 as u32);
    }

    fn not_r(&mut self, dst: Reg) {
        self.rex(true, false, false, dst.is_ext());
        self.b(0xF7);
        self.modrm(3, 2, dst.low3());
    }

    fn inc_r(&mut self, dst: Reg) {
        self.rex(true, false, false, dst.is_ext());
        self.b(0xFF);
        self.modrm(3, 0, dst.low3());
    }

    fn dec_r(&mut self, dst: Reg) {
        self.rex(true, false, false, dst.is_ext());
        self.b(0xFF);
        self.modrm(3, 1, dst.low3());
    }

    fn shl_ri8(&mut self, dst: Reg, imm8: u8) {
        self.rex(true, false, false, dst.is_ext());
        self.b(0xC1);
        self.modrm(3, 4, dst.low3());
        self.b(imm8);
    }

    fn shr_ri8(&mut self, dst: Reg, imm8: u8) {
        self.rex(true, false, false, dst.is_ext());
        self.b(0xC1);
        self.modrm(3, 5, dst.low3());
        self.b(imm8);
    }

    fn imul_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(true, dst.is_ext(), false, src.is_ext());
        self.b(0x0F);
        self.b(0xAF);
        self.modrm(3, dst.low3(), src.low3());
    }

    fn bt_rr(&mut self, val: Reg, bit_idx: Reg) {
        self.rex(true, bit_idx.is_ext(), false, val.is_ext());
        self.b(0x0F);
        self.b(0xA3);
        self.modrm(3, bit_idx.low3(), val.low3());
    }

    fn bt_ri8(&mut self, val: Reg, imm8: u8) {
        self.rex(true, false, false, val.is_ext());
        self.b(0x0F);
        self.b(0xBA);
        self.modrm(3, 4, val.low3());
        self.b(imm8);
    }

    /// BMI1 `andn dst, src1, src2`: computes `dst = (~src1) & src2` (64-bit).
    fn andn_rrr(&mut self, dst: Reg, src1: Reg, src2: Reg) {
        let r_inv = 1u8 ^ dst.hi_bit();
        let x_inv = 1u8;
        let b_inv = 1u8 ^ src2.hi_bit();
        let b1 = (r_inv << 7) | (x_inv << 6) | (b_inv << 5) | 0x02;
        let vvvv_inv = (!src1.enc()) & 0x0F;
        let b2 = 0x80 | (vvvv_inv << 3);
        self.b(0xC4);
        self.b(b1);
        self.b(b2);
        self.b(0xF2);
        self.modrm(3, dst.low3(), src2.low3());
    }

    fn vpxor_ymm0_zero(&mut self) {
        self.code.extend_from_slice(&[0xC5, 0xFD, 0xEF, 0xC0]);
    }

    fn vmovdqu_store_ymm0(&mut self, base: Reg, disp: i32) {
        if base.is_ext() {
            self.code.extend_from_slice(&[0xC4, 0xC1, 0x7E, 0x7F]);
        } else {
            self.code.extend_from_slice(&[0xC5, 0xFE, 0x7F]);
        }
        self.emit_mem_disp(0, base, disp);
    }

    fn vzeroupper(&mut self) {
        self.code.extend_from_slice(&[0xC5, 0xF8, 0x77]);
    }

    fn jmp(&mut self, target: Label) {
        self.b(0xE9);
        let imm_off = self.code.len();
        self.u32_le(0);
        let next_pc = self.code.len();
        self.fixups.push(Fixup {
            imm_off,
            next_pc,
            target,
        });
    }

    fn jcc(&mut self, cc: Cond, target: Label) {
        self.b(0x0F);
        self.b(cc as u8);
        let imm_off = self.code.len();
        self.u32_le(0);
        let next_pc = self.code.len();
        self.fixups.push(Fixup {
            imm_off,
            next_pc,
            target,
        });
    }

    fn finish(mut self) -> Result<Vec<u8>, CallError> {
        for f in &self.fixups {
            let Some(target_pc) = self.labels[f.target.0] else {
                return Err(CallError::new(
                    "E_LEV_SUPEROPT_UNBOUND_LABEL",
                    format!("unbound label {}", f.target.0),
                ));
            };
            let rel = (target_pc as isize) - (f.next_pc as isize);
            let rel32 = i32::try_from(rel).map_err(|_| {
                CallError::new(
                    "E_LEV_SUPEROPT_REL32_RANGE",
                    format!("branch displacement out of i32 range: {rel}"),
                )
            })?;
            self.code[f.imm_off..f.imm_off + 4].copy_from_slice(&rel32.to_le_bytes());
        }
        Ok(self.code)
    }
}

/// Emit one Myers word update for the general 4-word unrolled loop (`r11 = phc_in`, `r13 = mhc_in`,
/// `r14` free scratch). Uses full 64-bit `shr 63` (zero partial-register stalls!) and BMI1 `andn`.
fn emit_gen_word_from_v(
    a: &mut Asm,
    v_reg: Reg,
    pv_reg: Reg,
    eq_disp: i32,
    st_disp: i32,
    word_idx: u8,
) {
    if word_idx == 0 {
        a.mov_load64(Reg::R14, Reg::R8, eq_disp); // eq
        a.xor_rr(v_reg, pv_reg); // v ^ pv
        a.or_rr(v_reg, Reg::R14); // xh
        a.xor_rr(pv_reg, v_reg); // d = pv ^ xh
        a.andn_rrr(v_reg, pv_reg, v_reg); // mh = pv & xh
        a.or_rr(pv_reg, v_reg); // pv | xh
        a.not_r(pv_reg); // ~(pv | xh)
        a.or_r_mem(pv_reg, Reg::R9, st_disp + 8); // ph
        a.or_r_mem(Reg::R14, Reg::R9, st_disp + 8); // xv = eq | mv

        // sp = (ph << 1) | phc_in; r11 = phc_out (full 64-bit write!)
        a.add_rr(pv_reg, pv_reg);
        a.lea_sib(pv_reg, pv_reg, Reg::R11, 0, 0);
        a.mov_r32_imm32(Reg::R11, 0);
        a.adc_ri8(Reg::R11, 0);

        // sm = (mh << 1) | mhc_in; r13 = mhc_out (full 64-bit write!)
        a.add_rr(v_reg, v_reg);
        a.lea_sib(v_reg, v_reg, Reg::R13, 0, 0);
        a.mov_r32_imm32(Reg::R13, 0);
        a.adc_ri8(Reg::R13, 0);

        // mv' = sp & xv, pv' = sm | ~(sp | xv)
        a.xor_rr(Reg::R14, pv_reg);
        a.andn_rrr(pv_reg, Reg::R14, pv_reg);
        a.mov_store64(Reg::R9, st_disp + 8, pv_reg);
        a.or_rr(Reg::R14, pv_reg);
        a.not_r(Reg::R14);
        a.or_rr(v_reg, Reg::R14);
        a.mov_store64(Reg::R9, st_disp, v_reg);
    } else if word_idx < 3 {
        // Words 1 & 2: rax and rsi are FREE! Full-width parallel `lea + or` + `shr 63`!
        a.mov_load64(Reg::R14, Reg::R8, eq_disp); // eq
        a.mov_load64(Reg::Rsi, Reg::R9, st_disp + 8); // mv
        a.xor_rr(v_reg, pv_reg);
        a.or_rr(v_reg, Reg::R14); // v_reg = xh
        a.or_rr(Reg::R14, Reg::Rsi); // r14 = xv = eq | mv
        a.mov_rr(Reg::Rax, v_reg);
        a.or_rr(Reg::Rax, pv_reg);
        a.not_r(Reg::Rax);
        a.or_rr(Reg::Rax, Reg::Rsi); // rax = ph
        a.and_rr(v_reg, pv_reg); // v_reg = mh

        // sp -> pv_reg, phc_out -> r11 (parallel shr 63, zero partial-reg dep!)
        a.lea_sib(pv_reg, Reg::Rax, Reg::Rax, 0, 0);
        a.or_rr(pv_reg, Reg::R11); // pv_reg = sp
        a.shr_ri8(Reg::Rax, 63);
        a.mov_rr(Reg::R11, Reg::Rax); // r11 = phc_out

        // sm -> rax, mhc_out -> r13 (parallel shr 63!)
        a.lea_sib(Reg::Rax, v_reg, v_reg, 0, 0);
        a.or_rr(Reg::Rax, Reg::R13); // rax = sm
        a.shr_ri8(v_reg, 63);
        a.mov_rr(Reg::R13, v_reg); // r13 = mhc_out

        // pv' = sm | ~(sp | xv), mv' = sp & xv
        a.mov_rr(Reg::Rsi, Reg::R14);
        a.not_r(Reg::Rsi);
        a.andn_rrr(Reg::Rsi, pv_reg, Reg::Rsi);
        a.or_rr(Reg::Rax, Reg::Rsi); // rax = pv'
        a.and_rr(pv_reg, Reg::R14); // pv_reg = mv'
        a.mov_store64(Reg::R9, st_disp, Reg::Rax);
        a.mov_store64(Reg::R9, st_disp + 8, pv_reg);
    } else {
        // Word 3: rax, rbx, rcx, rsi, rdi, rbp are ALL FREE!
        a.mov_load64(Reg::R14, Reg::R8, eq_disp); // eq3
        a.mov_load64(Reg::Rsi, Reg::R9, st_disp + 8); // mv3
        a.xor_rr(v_reg, pv_reg);
        a.or_rr(v_reg, Reg::R14); // xh3
        a.or_rr(Reg::R14, Reg::Rsi); // xv3
        a.mov_rr(Reg::Rax, v_reg);
        a.or_rr(Reg::Rax, pv_reg);
        a.not_r(Reg::Rax);
        a.or_rr(Reg::Rax, Reg::Rsi); // rax = ph3
        a.and_rr(v_reg, pv_reg); // v_reg = mh3

        // Save ph3 -> rbx, mh3 -> rcx for post-loop score probe
        a.mov_rr(Reg::Rbx, Reg::Rax);
        a.mov_rr(Reg::Rcx, v_reg);

        // sp3 -> pv_reg, phc4 -> r11
        a.lea_sib(pv_reg, Reg::Rax, Reg::Rax, 0, 0);
        a.or_rr(pv_reg, Reg::R11);
        a.shr_ri8(Reg::Rax, 63);
        a.mov_rr(Reg::R11, Reg::Rax);

        // sm3 -> v_reg (r12 ALREADY holds mhc4 from the 4-word adc chain!)
        a.lea_sib(v_reg, v_reg, v_reg, 0, 0);
        a.or_rr(v_reg, Reg::R13);

        // pv3' = sm3 | ~(sp3 | xv3), mv3' = sp3 & xv3
        a.mov_rr(Reg::Rsi, Reg::R14);
        a.not_r(Reg::Rsi);
        a.andn_rrr(Reg::Rsi, pv_reg, Reg::Rsi);
        a.or_rr(v_reg, Reg::Rsi); // pv3'
        a.and_rr(pv_reg, Reg::R14); // mv3'
        a.mov_store64(Reg::R9, st_disp, v_reg);
        a.mov_store64(Reg::R9, st_disp + 8, pv_reg);

        a.mov_rr(Reg::R13, Reg::Rbx);
        a.mov_rr(Reg::R14, Reg::Rcx);
    }
}

/// Emit one register-resident word update for `W == 4` (Words 1 & 2) using full-width `shr 63`.
fn emit_w4_mid_word(a: &mut Asm, v_reg: Reg, pv_reg: Reg, mv_reg: Reg, eq_disp: i32) {
    a.mov_load64(Reg::Rdi, Reg::Rbp, eq_disp); // eq
    a.xor_rr(v_reg, pv_reg);
    a.or_rr(v_reg, Reg::Rdi); // xh
    a.or_rr(Reg::Rdi, mv_reg); // xv
    a.xor_rr(pv_reg, v_reg); // d = pv ^ xh
    a.andn_rrr(v_reg, pv_reg, v_reg); // mh = pv & xh
    a.or_rr(pv_reg, v_reg); // pv | xh
    a.not_r(pv_reg);
    a.or_rr(pv_reg, mv_reg); // ph
    a.lea_sib(mv_reg, pv_reg, pv_reg, 0, 0);
    a.or_rr(mv_reg, Reg::Rsi); // sp
    a.shr_ri8(pv_reg, 63);
    a.mov_rr(Reg::Rsi, pv_reg); // phc_out
    a.mov_rr(pv_reg, Reg::Rdi);
    a.not_r(pv_reg);
    a.andn_rrr(pv_reg, mv_reg, pv_reg); // ~(sp | xv)
    a.and_rr(mv_reg, Reg::Rdi); // mv'
    a.lea_sib(Reg::Rdi, v_reg, v_reg, 0, 0);
    a.or_rr(Reg::Rdi, Reg::Rax); // sm
    a.or_rr(pv_reg, Reg::Rdi); // pv'
    a.shr_ri8(v_reg, 63);
    a.mov_rr(Reg::Rax, v_reg); // mhc_out
}

/// Emit the standalone position-independent x86-64 + BMI1 machine code for `noble_levenshtein`.
pub fn emit_levenshtein_superopt_text() -> Result<Vec<u8>, CallError> {
    let mut a = Asm::new();

    let l_ret_neg1 = a.label();
    let l_ret_n = a.label();
    let l_m_ge_2 = a.label();
    let l_m1_loop = a.label();
    let l_m1_hit = a.label();

    let l_multi_word = a.label();
    let l_w1_full_zero = a.label();
    let l_w1_zero_avx = a.label();
    let l_w1_zero_x = a.label();
    let l_w1_zero_y = a.label();
    let l_w1_pop_start = a.label();
    let l_w1_pop = a.label();
    let l_w1_loop = a.label();

    let l_mw_zero_avx = a.label();
    let l_gen_path = a.label();

    let l_w4_pop_outer = a.label();
    let l_w4_pop_full = a.label();
    let l_w4_pop_inner = a.label();
    let l_w4_pop_done = a.label();
    let l_w4_row_loop = a.label();
    let l_w4_done = a.label();

    let l_gen_pop_outer = a.label();
    let l_gen_pop_full = a.label();
    let l_gen_pop_inner = a.label();
    let l_gen_pop_done = a.label();
    let l_gen_st_init = a.label();
    let l_gen_row_loop = a.label();
    let l_gen_loop4 = a.label();
    let l_gen_tail_check = a.label();
    let l_gen_tail = a.label();
    let l_gen_score = a.label();
    let l_gen_done = a.label();

    // =========================================================================
    // 1. Entry admission & m == 0 / m == 1 (ZERO pushes, ZERO stack frame)
    // =========================================================================
    a.mov_r32_imm32(Reg::Rax, LEVENSHTEIN_MAX_LEN as u32);
    a.cmp_rr(Reg::Rcx, Reg::Rax);
    a.jcc(Cond::A, l_ret_neg1);
    a.cmp_rr(Reg::Rdx, Reg::Rcx);
    a.jcc(Cond::A, l_ret_neg1);
    a.test_rr(Reg::Rdx, Reg::Rdx);
    a.jcc(Cond::E, l_ret_n);

    a.mov_load64(Reg::R8, Reg::Rdi, 0);
    a.mov_load64(Reg::R9, Reg::Rdi, 8);
    a.add_rr(Reg::R8, Reg::Rsi);
    a.add_rr(Reg::R9, Reg::Rsi);

    a.cmp_ri8(Reg::Rdx, 1);
    a.jcc(Cond::Ne, l_m_ge_2);

    a.movzx_u8_disp(Reg::R10, Reg::R8, 0);
    a.mov_rr(Reg::Rax, Reg::Rcx);
    a.xor_zero(Reg::R11);
    a.bind(l_m1_loop);
    a.movzx_u8_sib(Reg::Rsi, Reg::R9, Reg::R11);
    a.cmp_rr(Reg::Rsi, Reg::R10);
    a.jcc(Cond::E, l_m1_hit);
    a.inc_r(Reg::R11);
    a.cmp_rr(Reg::R11, Reg::Rcx);
    a.jcc(Cond::B, l_m1_loop);
    a.ret();

    a.bind(l_m1_hit);
    a.dec_r(Reg::Rax);
    a.ret();

    a.bind(l_ret_n);
    a.mov_rr(Reg::Rax, Reg::Rcx);
    a.ret();

    a.bind(l_ret_neg1);
    a.mov_r64_imm32s(Reg::Rax, -1);
    a.ret();

    // =========================================================================
    // 2. m >= 2: scr = ctx + 16, dispatch W == 1 (m <= 64) vs W >= 2 (m > 64)
    // =========================================================================
    a.bind(l_m_ge_2);
    a.add_ri8(Reg::Rdi, 16);
    a.cmp_ri8(Reg::Rdx, 64);
    a.jcc(Cond::A, l_multi_word);

    // =========================================================================
    // 3. Fast Path A: W == 1 (2 <= m <= 64) — 3 pushes, ZERO stack frame
    // =========================================================================
    a.push(Reg::Rbx);
    a.push(Reg::Rbp);
    a.push(Reg::R12);

    a.cmp_ri8(Reg::Rcx, 48);
    a.jcc(Cond::Ae, l_w1_full_zero);

    // Sparse PEQ clear for n < 48 (corpus64 fast path)
    a.xor_zero(Reg::R10);
    a.xor_zero(Reg::R11);
    a.bind(l_w1_zero_x);
    a.movzx_u8_sib(Reg::Rbx, Reg::R8, Reg::R10);
    a.mov_store64_sib(Reg::Rdi, Reg::Rbx, 3, 0, Reg::R11);
    a.inc_r(Reg::R10);
    a.cmp_rr(Reg::R10, Reg::Rdx);
    a.jcc(Cond::B, l_w1_zero_x);

    a.xor_zero(Reg::R10);
    a.bind(l_w1_zero_y);
    a.movzx_u8_sib(Reg::Rbx, Reg::R9, Reg::R10);
    a.mov_store64_sib(Reg::Rdi, Reg::Rbx, 3, 0, Reg::R11);
    a.inc_r(Reg::R10);
    a.cmp_rr(Reg::R10, Reg::Rcx);
    a.jcc(Cond::B, l_w1_zero_y);
    a.jmp(l_w1_pop_start);

    // Bulk 2048 B zero-init for n >= 48 (64x64 fast path)
    a.bind(l_w1_full_zero);
    a.vpxor_ymm0_zero();
    a.mov_rr(Reg::R10, Reg::Rdi);
    a.lea_disp(Reg::R11, Reg::Rdi, 2048);
    a.bind(l_w1_zero_avx);
    a.vmovdqu_store_ymm0(Reg::R10, 0);
    a.vmovdqu_store_ymm0(Reg::R10, 32);
    a.vmovdqu_store_ymm0(Reg::R10, 64);
    a.vmovdqu_store_ymm0(Reg::R10, 96);
    a.add_ri32(Reg::R10, 128);
    a.cmp_rr(Reg::R10, Reg::R11);
    a.jcc(Cond::B, l_w1_zero_avx);
    a.vzeroupper();

    // Populate PEQ[x[j]] |= (1 << j)
    a.bind(l_w1_pop_start);
    a.mov_r32_imm32(Reg::R10, 1);
    a.xor_zero(Reg::R11);
    a.bind(l_w1_pop);
    a.movzx_u8_sib(Reg::Rbx, Reg::R8, Reg::R11);
    a.or_mem_sib_r(Reg::Rdi, Reg::Rbx, 3, 0, Reg::R10);
    a.add_rr(Reg::R10, Reg::R10);
    a.inc_r(Reg::R11);
    a.cmp_rr(Reg::R11, Reg::Rdx);
    a.jcc(Cond::B, l_w1_pop);

    // Setup 1-word register-resident Myers loop (16-byte aligned!)
    a.mov_rr(Reg::Rax, Reg::Rdx); // score = m
    a.dec_r(Reg::Rdx); // tpos = m - 1
    a.add_rr(Reg::Rcx, Reg::R9); // y_end = y_base + n
    a.mov_r64_imm32s(Reg::R8, -1); // vp = ~0
    a.xor_zero(Reg::Rsi); // vn = 0

    a.align16();
    a.bind(l_w1_loop);
    a.movzx_u8_disp(Reg::R10, Reg::R9, 0);
    a.mov_load64_sib(Reg::R10, Reg::Rdi, Reg::R10, 3, 0); // r10 = eq
    a.mov_rr(Reg::R11, Reg::R10);
    a.not_r(Reg::R11); // r11 = ~eq
    a.mov_rr(Reg::Rbx, Reg::R10);
    a.and_rr(Reg::Rbx, Reg::R8); // rbx = t = eq & vp
    a.andn_rrr(Reg::Rbp, Reg::R8, Reg::R11); // rbp = ~(vp | eq)
    a.or_rr(Reg::R10, Reg::Rsi); // r10 = xv = eq | vn
    a.andn_rrr(Reg::R11, Reg::Rsi, Reg::R11); // r11 = ~xv
    a.lea_sib(Reg::R12, Reg::Rbx, Reg::R8, 0, 0); // r12 = u = t + vp
    a.andn_rrr(Reg::Rbp, Reg::R12, Reg::Rbp); // rbp = ~(xh | vp)
    a.andn_rrr(Reg::R12, Reg::R12, Reg::R8); // r12 = ~u & vp
    a.or_rr(Reg::Rbp, Reg::Rsi); // rbp = ph
    a.or_rr(Reg::R12, Reg::Rbx); // r12 = mh
    a.lea_sib(Reg::Rbx, Reg::Rbp, Reg::Rbp, 0, 1); // rbx = sp = (ph << 1) | 1
    a.lea_sib(Reg::R8, Reg::R12, Reg::R12, 0, 0); // r8 = sm = mh << 1
    a.mov_rr(Reg::Rsi, Reg::Rbx);
    a.and_rr(Reg::Rsi, Reg::R10); // rsi = vn'
    a.andn_rrr(Reg::Rbx, Reg::Rbx, Reg::R11); // rbx = ~(sp | xv)
    a.or_rr(Reg::R8, Reg::Rbx); // r8 = vp'
    a.bt_rr(Reg::Rbp, Reg::Rdx);
    a.adc_ri8(Reg::Rax, 0);
    a.bt_rr(Reg::R12, Reg::Rdx);
    a.sbb_ri8(Reg::Rax, 0);
    a.inc_r(Reg::R9);
    a.cmp_rr(Reg::R9, Reg::Rcx);
    a.jcc(Cond::B, l_w1_loop);

    a.pop(Reg::R12);
    a.pop(Reg::Rbp);
    a.pop(Reg::Rbx);
    a.ret();

    // =========================================================================
    // 4. Multi-word paths (m > 64, W >= 2)
    // =========================================================================
    a.bind(l_multi_word);
    a.push(Reg::Rbx);
    a.push(Reg::Rbp);
    a.push(Reg::R12);
    a.push(Reg::R13);
    a.push(Reg::R14);
    a.push(Reg::R15);
    a.sub_ri8(Reg::Rsp, 72);

    a.lea_disp(Reg::R10, Reg::Rdx, 63);
    a.shr_ri8(Reg::R10, 6);
    a.lea_disp(Reg::R11, Reg::Rdx, -1);
    a.and_ri8(Reg::R11, 63);

    a.mov_rr(Reg::R12, Reg::R10);
    a.shl_ri8(Reg::R12, 11);
    a.vpxor_ymm0_zero();
    a.mov_rr(Reg::Rax, Reg::Rdi);
    a.lea_sib(Reg::Rbx, Reg::Rdi, Reg::R12, 0, 0);
    a.bind(l_mw_zero_avx);
    a.vmovdqu_store_ymm0(Reg::Rax, 0);
    a.vmovdqu_store_ymm0(Reg::Rax, 32);
    a.vmovdqu_store_ymm0(Reg::Rax, 64);
    a.vmovdqu_store_ymm0(Reg::Rax, 96);
    a.add_ri32(Reg::Rax, 128);
    a.cmp_rr(Reg::Rax, Reg::Rbx);
    a.jcc(Cond::B, l_mw_zero_avx);
    a.vzeroupper();

    a.cmp_ri8(Reg::R10, 4);
    a.jcc(Cond::Ne, l_gen_path);

    // =========================================================================
    // 5. Fast Path B: W == 4 (193 <= m <= 256) — 4-Word Register-Resident!
    // =========================================================================
    a.mov_store64(Reg::Rsp, 0, Reg::Rdi);
    a.mov_store64(Reg::Rsp, 8, Reg::R9);
    a.lea_sib(Reg::Rax, Reg::R9, Reg::Rcx, 0, 0);
    a.mov_store64(Reg::Rsp, 16, Reg::Rax);
    a.mov_store64(Reg::Rsp, 24, Reg::R11);
    a.mov_store64(Reg::Rsp, 32, Reg::Rdx);

    a.bind(l_w4_pop_outer);
    a.test_rr(Reg::Rdx, Reg::Rdx);
    a.jcc(Cond::E, l_w4_pop_done);
    a.mov_r32_imm32(Reg::Rcx, 64);
    a.cmp_rr(Reg::Rdx, Reg::Rcx);
    a.jcc(Cond::Ae, l_w4_pop_full);
    a.mov_rr(Reg::Rcx, Reg::Rdx);
    a.bind(l_w4_pop_full);
    a.sub_rr(Reg::Rdx, Reg::Rcx);
    a.mov_r32_imm32(Reg::R10, 1);
    a.bind(l_w4_pop_inner);
    a.movzx_u8_disp(Reg::Rax, Reg::R8, 0);
    a.shl_ri8(Reg::Rax, 5);
    a.or_mem_sib_r(Reg::Rdi, Reg::Rax, 0, 0, Reg::R10);
    a.add_rr(Reg::R10, Reg::R10);
    a.inc_r(Reg::R8);
    a.dec_r(Reg::Rcx);
    a.jcc(Cond::Ne, l_w4_pop_inner);
    a.add_ri8(Reg::Rdi, 8);
    a.jmp(l_w4_pop_outer);

    a.bind(l_w4_pop_done);
    a.mov_r64_imm32s(Reg::R8, -1);
    a.xor_zero(Reg::R9);
    a.mov_r64_imm32s(Reg::R10, -1);
    a.xor_zero(Reg::R11);
    a.mov_r64_imm32s(Reg::R12, -1);
    a.xor_zero(Reg::R13);
    a.mov_r64_imm32s(Reg::R14, -1);
    a.xor_zero(Reg::R15);

    a.align16();
    a.bind(l_w4_row_loop);
    a.mov_load64(Reg::Rsi, Reg::Rsp, 8);
    a.mov_load64(Reg::Rdi, Reg::Rsp, 16);
    a.cmp_rr(Reg::Rsi, Reg::Rdi);
    a.jcc(Cond::Ae, l_w4_done);

    a.movzx_u8_disp(Reg::Rbp, Reg::Rsi, 0);
    a.inc_r(Reg::Rsi);
    a.mov_store64(Reg::Rsp, 8, Reg::Rsi);
    a.shl_ri8(Reg::Rbp, 5);
    a.mov_load64(Reg::Rdi, Reg::Rsp, 0);
    a.add_rr(Reg::Rbp, Reg::Rdi);

    // Chained 4-word hardware carry (v0..v3 in rax, rbx, rcx, rdx)
    a.mov_load64(Reg::Rax, Reg::Rbp, 0);
    a.mov_load64(Reg::Rbx, Reg::Rbp, 8);
    a.mov_load64(Reg::Rcx, Reg::Rbp, 16);
    a.mov_load64(Reg::Rdx, Reg::Rbp, 24);
    a.and_rr(Reg::Rax, Reg::R8);
    a.and_rr(Reg::Rbx, Reg::R10);
    a.and_rr(Reg::Rcx, Reg::R12);
    a.and_rr(Reg::Rdx, Reg::R14);
    a.add_rr(Reg::Rax, Reg::R8);
    a.adc_rr(Reg::Rbx, Reg::R10);
    a.adc_rr(Reg::Rcx, Reg::R12);
    a.adc_rr(Reg::Rdx, Reg::R14);

    // Word 0 (r8=pv0, r9=mv0, rax=v0) -> rsi=phc1, rax=mhc1
    a.mov_load64(Reg::Rdi, Reg::Rbp, 0);
    a.xor_rr(Reg::Rax, Reg::R8);
    a.or_rr(Reg::Rax, Reg::Rdi);
    a.mov_rr(Reg::Rsi, Reg::Rax);
    a.or_rr(Reg::Rsi, Reg::R8);
    a.not_r(Reg::Rsi);
    a.or_rr(Reg::Rsi, Reg::R9); // ph0
    a.and_rr(Reg::Rax, Reg::R8); // mh0
    a.or_rr(Reg::R9, Reg::Rdi); // xv0
    a.lea_sib(Reg::Rdi, Reg::Rsi, Reg::Rsi, 0, 1); // sp0
    a.shr_ri8(Reg::Rsi, 63); // phc1
    a.mov_rr(Reg::R8, Reg::R9);
    a.not_r(Reg::R8);
    a.andn_rrr(Reg::R8, Reg::Rdi, Reg::R8);
    a.and_rr(Reg::R9, Reg::Rdi); // mv0'
    a.lea_sib(Reg::Rdi, Reg::Rax, Reg::Rax, 0, 0); // sm0
    a.or_rr(Reg::R8, Reg::Rdi); // pv0'
    a.shr_ri8(Reg::Rax, 63); // mhc1

    // Words 1 & 2
    emit_w4_mid_word(&mut a, Reg::Rbx, Reg::R10, Reg::R11, 8);
    emit_w4_mid_word(&mut a, Reg::Rcx, Reg::R12, Reg::R13, 16);

    // Word 3 (r14=pv3, r15=mv3, rdx=v3; rbx & rcx FREE!)
    a.mov_load64(Reg::Rdi, Reg::Rbp, 24);
    a.xor_rr(Reg::Rdx, Reg::R14);
    a.or_rr(Reg::Rdx, Reg::Rdi);
    a.mov_rr(Reg::Rbx, Reg::Rdx);
    a.or_rr(Reg::Rbx, Reg::R14);
    a.not_r(Reg::Rbx);
    a.or_rr(Reg::Rbx, Reg::R15); // ph3
    a.and_rr(Reg::Rdx, Reg::R14); // mh3
    a.or_rr(Reg::R15, Reg::Rdi); // xv3
    a.lea_sib(Reg::Rdi, Reg::Rbx, Reg::Rbx, 0, 0);
    a.or_rr(Reg::Rdi, Reg::Rsi); // sp3
    a.lea_sib(Reg::Rcx, Reg::Rdx, Reg::Rdx, 0, 0);
    a.or_rr(Reg::Rcx, Reg::Rax); // sm3
    a.mov_rr(Reg::R14, Reg::R15);
    a.not_r(Reg::R14);
    a.andn_rrr(Reg::R14, Reg::Rdi, Reg::R14);
    a.or_rr(Reg::R14, Reg::Rcx); // pv3'
    a.and_rr(Reg::R15, Reg::Rdi); // mv3'
    a.mov_load64(Reg::Rcx, Reg::Rsp, 24);
    a.mov_load64(Reg::Rax, Reg::Rsp, 32);
    a.bt_rr(Reg::Rbx, Reg::Rcx);
    a.adc_ri8(Reg::Rax, 0);
    a.bt_rr(Reg::Rdx, Reg::Rcx);
    a.sbb_ri8(Reg::Rax, 0);
    a.mov_store64(Reg::Rsp, 32, Reg::Rax);
    a.jmp(l_w4_row_loop);

    a.bind(l_w4_done);
    a.mov_load64(Reg::Rax, Reg::Rsp, 32);
    a.add_ri8(Reg::Rsp, 72);
    a.pop(Reg::R15);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbp);
    a.pop(Reg::Rbx);
    a.ret();

    // =========================================================================
    // 6. Fast Path C: General W >= 2 (W != 4, incl. 1024x1024 W == 16)
    // =========================================================================
    a.bind(l_gen_path);
    a.mov_store64(Reg::Rsp, 0, Reg::Rdi);
    a.lea_sib(Reg::R13, Reg::Rdi, Reg::R12, 0, 0);
    a.mov_store64(Reg::Rsp, 8, Reg::R13);
    a.mov_store64(Reg::Rsp, 16, Reg::R9);
    a.lea_sib(Reg::Rax, Reg::R9, Reg::Rcx, 0, 0);
    a.mov_store64(Reg::Rsp, 24, Reg::Rax);
    a.lea_sib(Reg::R14, Reg::R10, Reg::R10, 0, 0);
    a.shl_ri8(Reg::R14, 2);
    a.mov_store64(Reg::Rsp, 32, Reg::R14);
    a.mov_store64(Reg::Rsp, 40, Reg::R10);
    a.mov_store64(Reg::Rsp, 48, Reg::R11);
    a.mov_store64(Reg::Rsp, 56, Reg::Rdx);

    a.bind(l_gen_pop_outer);
    a.test_rr(Reg::Rdx, Reg::Rdx);
    a.jcc(Cond::E, l_gen_pop_done);
    a.mov_r32_imm32(Reg::Rcx, 64);
    a.cmp_rr(Reg::Rdx, Reg::Rcx);
    a.jcc(Cond::Ae, l_gen_pop_full);
    a.mov_rr(Reg::Rcx, Reg::Rdx);
    a.bind(l_gen_pop_full);
    a.sub_rr(Reg::Rdx, Reg::Rcx);
    a.mov_r32_imm32(Reg::R15, 1);
    a.bind(l_gen_pop_inner);
    a.movzx_u8_disp(Reg::Rax, Reg::R8, 0);
    a.imul_rr(Reg::Rax, Reg::R14);
    a.or_mem_sib_r(Reg::Rdi, Reg::Rax, 0, 0, Reg::R15);
    a.add_rr(Reg::R15, Reg::R15);
    a.inc_r(Reg::R8);
    a.dec_r(Reg::Rcx);
    a.jcc(Cond::Ne, l_gen_pop_inner);
    a.add_ri8(Reg::Rdi, 8);
    a.jmp(l_gen_pop_outer);

    a.bind(l_gen_pop_done);
    a.mov_r64_imm32s(Reg::Rax, -1);
    a.xor_zero(Reg::Rbx);
    a.mov_rr(Reg::Rcx, Reg::R10);
    a.mov_rr(Reg::Rdx, Reg::R13);
    a.bind(l_gen_st_init);
    a.mov_store64(Reg::Rdx, 0, Reg::Rax);
    a.mov_store64(Reg::Rdx, 8, Reg::Rbx);
    a.add_ri8(Reg::Rdx, 16);
    a.dec_r(Reg::Rcx);
    a.jcc(Cond::Ne, l_gen_st_init);

    a.bind(l_gen_row_loop);
    a.mov_load64(Reg::Rax, Reg::Rsp, 16);
    a.mov_load64(Reg::Rbx, Reg::Rsp, 24);
    a.cmp_rr(Reg::Rax, Reg::Rbx);
    a.jcc(Cond::Ae, l_gen_done);

    a.movzx_u8_disp(Reg::R8, Reg::Rax, 0);
    a.inc_r(Reg::Rax);
    a.mov_store64(Reg::Rsp, 16, Reg::Rax);
    a.mov_load64(Reg::Rcx, Reg::Rsp, 32);
    a.imul_rr(Reg::R8, Reg::Rcx);
    a.mov_load64(Reg::Rdx, Reg::Rsp, 0);
    a.add_rr(Reg::R8, Reg::Rdx);
    a.mov_load64(Reg::R9, Reg::Rsp, 8);
    a.mov_r32_imm32(Reg::R11, 1);
    a.xor_zero(Reg::R12);

    a.mov_load64(Reg::R10, Reg::Rsp, 40);
    a.shr_ri8(Reg::R10, 2);
    a.test_rr(Reg::R10, Reg::R10);
    a.jcc(Cond::E, l_gen_tail_check);

    a.align16();
    a.bind(l_gen_loop4);
    a.mov_load64(Reg::Rsi, Reg::R9, 0);
    a.mov_load64(Reg::Rdi, Reg::R9, 16);
    a.mov_load64(Reg::Rbp, Reg::R9, 32);
    a.mov_load64(Reg::R15, Reg::R9, 48);
    a.mov_load64(Reg::Rax, Reg::R8, 0);
    a.mov_load64(Reg::Rbx, Reg::R8, 8);
    a.mov_load64(Reg::Rcx, Reg::R8, 16);
    a.mov_load64(Reg::Rdx, Reg::R8, 24);
    a.and_rr(Reg::Rax, Reg::Rsi);
    a.and_rr(Reg::Rbx, Reg::Rdi);
    a.and_rr(Reg::Rcx, Reg::Rbp);
    a.and_rr(Reg::Rdx, Reg::R15);
    a.mov_rr(Reg::R13, Reg::R12);
    a.bt_ri8(Reg::R12, 0);
    a.adc_rr(Reg::Rax, Reg::Rsi);
    a.adc_rr(Reg::Rbx, Reg::Rdi);
    a.adc_rr(Reg::Rcx, Reg::Rbp);
    a.adc_rr(Reg::Rdx, Reg::R15);
    a.mov_r32_imm32(Reg::R12, 0); // breaks dep on old r12, preserves CF!
    a.adc_ri8(Reg::R12, 0); // r12 = mhc4 (full 64-bit write!)

    emit_gen_word_from_v(&mut a, Reg::Rax, Reg::Rsi, 0, 0, 0);
    emit_gen_word_from_v(&mut a, Reg::Rbx, Reg::Rdi, 8, 16, 1);
    emit_gen_word_from_v(&mut a, Reg::Rcx, Reg::Rbp, 16, 32, 2);
    emit_gen_word_from_v(&mut a, Reg::Rdx, Reg::R15, 24, 48, 3);

    a.add_ri8(Reg::R8, 32);
    a.add_ri8(Reg::R9, 64);
    a.dec_r(Reg::R10);
    a.jcc(Cond::Ne, l_gen_loop4);

    a.bind(l_gen_tail_check);
    a.mov_load64(Reg::R10, Reg::Rsp, 40);
    a.and_ri8(Reg::R10, 3);
    a.test_rr(Reg::R10, Reg::R10);
    a.jcc(Cond::E, l_gen_score);

    a.bind(l_gen_tail);
    a.mov_load64(Reg::Rax, Reg::R8, 0);
    a.mov_load64(Reg::Rsi, Reg::R9, 0);
    a.mov_load64(Reg::Rdi, Reg::R9, 8);
    a.mov_rr(Reg::Rbx, Reg::Rax);
    a.and_rr(Reg::Rbx, Reg::Rsi);
    a.mov_rr(Reg::Rcx, Reg::R12);
    a.bt_ri8(Reg::R12, 0);
    a.adc_rr(Reg::Rbx, Reg::Rsi);
    a.mov_r32_imm32(Reg::R12, 0);
    a.adc_ri8(Reg::R12, 0);
    a.xor_rr(Reg::Rbx, Reg::Rsi);
    a.or_rr(Reg::Rbx, Reg::Rax);
    a.mov_rr(Reg::R13, Reg::Rbx);
    a.or_rr(Reg::R13, Reg::Rsi);
    a.not_r(Reg::R13);
    a.or_rr(Reg::R13, Reg::Rdi);
    a.mov_rr(Reg::R14, Reg::Rbx);
    a.and_rr(Reg::R14, Reg::Rsi);
    a.or_rr(Reg::Rdi, Reg::Rax);
    a.lea_sib(Reg::Rdx, Reg::R13, Reg::R13, 0, 0);
    a.or_rr(Reg::Rdx, Reg::R11);
    a.mov_rr(Reg::R11, Reg::R13);
    a.shr_ri8(Reg::R11, 63);
    a.lea_sib(Reg::Rbp, Reg::R14, Reg::R14, 0, 0);
    a.or_rr(Reg::Rbp, Reg::Rcx);
    a.mov_rr(Reg::Rsi, Reg::Rdi);
    a.not_r(Reg::Rsi);
    a.andn_rrr(Reg::Rsi, Reg::Rdx, Reg::Rsi);
    a.or_rr(Reg::Rsi, Reg::Rbp);
    a.and_rr(Reg::Rdx, Reg::Rdi);
    a.mov_store64(Reg::R9, 0, Reg::Rsi);
    a.mov_store64(Reg::R9, 8, Reg::Rdx);
    a.add_ri8(Reg::R8, 8);
    a.add_ri8(Reg::R9, 16);
    a.dec_r(Reg::R10);
    a.jcc(Cond::Ne, l_gen_tail);

    a.bind(l_gen_score);
    a.mov_load64(Reg::Rcx, Reg::Rsp, 48);
    a.mov_load64(Reg::Rax, Reg::Rsp, 56);
    a.bt_rr(Reg::R13, Reg::Rcx);
    a.adc_ri8(Reg::Rax, 0);
    a.bt_rr(Reg::R14, Reg::Rcx);
    a.sbb_ri8(Reg::Rax, 0);
    a.mov_store64(Reg::Rsp, 56, Reg::Rax);
    a.jmp(l_gen_row_loop);

    a.bind(l_gen_done);
    a.mov_load64(Reg::Rax, Reg::Rsp, 56);
    a.add_ri8(Reg::Rsp, 72);
    a.pop(Reg::R15);
    a.pop(Reg::R14);
    a.pop(Reg::R13);
    a.pop(Reg::R12);
    a.pop(Reg::Rbp);
    a.pop(Reg::Rbx);
    a.ret();

    a.finish()
}

/// Package the superoptimized x86-64 `noble_levenshtein` kernel into a standalone PIC ELF64 `.so`.
pub fn package_levenshtein_superopt_so() -> Result<Vec<u8>, CallError> {
    let text = emit_levenshtein_superopt_text()?;
    package_linked_pic_elf64_so(LEVENSHTEIN_SUPEROPT_SYMBOL, &text, &[])
}

/// Independent pure-Rust 2-row Wagner-Fischer unit-cost Levenshtein reference.
pub fn reference_levenshtein(x: &[u8], y: &[u8]) -> usize {
    let m = x.len();
    let n = y.len();
    if m == 0 {
        return n;
    }
    if n == 0 {
        return m;
    }
    let mut prev: Vec<usize> = (0..=m).collect();
    let mut curr: Vec<usize> = vec![0; m + 1];
    for &by in y {
        curr[0] = prev[0] + 1;
        for (i, &bx) in x.iter().enumerate() {
            let cost = usize::from(bx != by);
            let del = prev[i + 1] + 1;
            let ins = curr[i] + 1;
            let sub = prev[i] + cost;
            curr[i + 1] = del.min(ins).min(sub);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[m]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_deterministic_pic_bytes_and_so() {
        let b1 = emit_levenshtein_superopt_text().expect("emit text");
        let b2 = emit_levenshtein_superopt_text().expect("emit text repeat");
        assert_eq!(b1, b2);
        assert!(b1.len() > 256 && b1.len() < 4096, "unexpected text len {}", b1.len());
        let so = package_levenshtein_superopt_so().expect("package .so");
        assert_eq!(&so[0..4], b"\x7fELF");
    }

    #[test]
    fn reference_dp_kats() {
        assert_eq!(reference_levenshtein(b"", b""), 0);
        assert_eq!(reference_levenshtein(b"", b"abcdefg"), 7);
        assert_eq!(reference_levenshtein(b"a", b"bcdef"), 5);
        assert_eq!(reference_levenshtein(b"a", b"bcadf"), 4);
        assert_eq!(reference_levenshtein(b"kitten", b"sitting"), 3);
    }
}
