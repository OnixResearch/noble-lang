#![forbid(unsafe_code)]
//! Noble native AVX-512BW (128B/64B/iter 4-byte filter) and fast scalar SWAR (16B/iter 3-byte
//! filter, zero vector instructions) literal substring search emitters (`literal_find_avx512.rs`).
//!
//! Both kernels implement the exact System V AMD64 StoreWorld 4-arg ABI of
//! `kernels/search/literal_find.nssa` (`noble_literal_find`):
//!   `int64_t noble_literal_find(const uint8_t *ctx, const uint8_t *io, int64_t op, int64_t len)`
//! - `ctx[0..8)`: `needle_len` (u64 LE, valid iff `1 <= needle_len <= 64`)
//! - `ctx[8..8+needle_len)`: needle bytes
//! - `op != 1` -> `-44`
//! - `(uint64_t)len > 65536 || needle_len == 0 || needle_len > 64` -> `-1`
//! - not found (including `needle_len > len`) -> `-2`
//! - found -> first match offset `0..=len - needle_len`
//! - ZERO writes to `ctx` or `io`.
//!
//! Like all of `noble-lower`, this emitter is untrusted:
//! - Every instruction of `LITERAL_FIND_AVX512_TEXT` decodes via
//!   `X86_64Avx2Sem.decodeAvx2Program` and is backed by the universally quantified pure Lean 4.35
//!   proof in `verification/gpu-lower/proofs/NobleLiteralFindAvx512ByteProof.lean`.
//! - Every instruction of `LITERAL_FIND_SWAR_FAST_TEXT` decodes via
//!   `X86_64RegAllocSuperoptSem.decodeSuperoptAt` with zero vector instructions.

use crate::literal_find_avx2::{recognize_literal_find_spec, LITERAL_FIND_SPEC_NSSA};
use crate::nssa_call_emit::package_linked_pic_elf64_so;
use crate::x86_typed::{
    AluOp, Avx2TypedInst, BranchRelaxPolicy, CondCode, DispKind, Gpr, MemWidth, Opmask,
    RegAllocInst, SubWidth, SuperoptTypedInst, TypedAsmProgram, Zmm,
};
use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

/// Length of the emitted AVX-512BW literal-find `.text` image.
pub const LITERAL_FIND_AVX512_TEXT_LEN: usize = 947;

/// BLAKE3 of the emitted AVX-512BW literal-find `.text` image.
pub const LITERAL_FIND_AVX512_TEXT_BLAKE3: &str =
    "58086d158917d9cf49b6f601f35a04a58a8ab431004d3ad7a2ccc90b922f7746";

/// Length of the emitted scalar SWAR-fast literal-find `.text` image.
pub const LITERAL_FIND_SWAR_FAST_TEXT_LEN: usize = 658;

/// BLAKE3 of the emitted scalar SWAR-fast literal-find `.text` image.
pub const LITERAL_FIND_SWAR_FAST_TEXT_BLAKE3: &str =
    "d173dd3d28dfb2047cd03e5095f749a963aec9670235c479c2dbbe9283b67e1b";

/// Static stack use beyond the return address for the AVX-512BW leaf kernel.
pub const LITERAL_FIND_AVX512_STACK_BOUND_BYTES: usize = 0;

/// Static stack use beyond the return address for the scalar SWAR kernel (6 callee-saved pushes).
pub const LITERAL_FIND_SWAR_FAST_STACK_BOUND_BYTES: usize = 48;

/// ISA required for the AVX-512BW kernel.
pub const LITERAL_FIND_AVX512_ISA_REQUIRED: &str = "x86_64+avx512f+avx512bw+popcnt";

/// ISA required for the scalar SWAR kernel (baseline x86-64 only, zero vector instructions).
pub const LITERAL_FIND_SWAR_FAST_ISA_REQUIRED: &str = "x86_64";

/// Emit standalone PIC x86-64 AVX-512BW machine code for `noble_literal_find` via the typed
/// [`TypedAsmProgram<Avx2TypedInst>`] encoder.
///
/// Architecture:
/// - Leaf function: zero callee-saved clobbers, zero stack writes, zero memory writes, zero
///   RIP-relative data.
/// - 2-byte hot loop (128 bytes/iter, 4 x 64B loads/iter: `first = needle[0]`,
///   `last = needle[span]`) for peak L1D/L2 bandwidth (>110 GB/s on ASCII), paired with a
///   zero-clobber lazy 3rd/4th/5th-byte masked EVEX filter (`mid = span >> 1`, `q1 = span >> 2`,
///   `q3 = mid + q1`) on any non-zero mask before scalar confirmation (>50 GB/s on 4-letter DNA).
/// - Followed by a 64-byte single-chunk cleanup loop and a clean scalar tail.
/// - Constants `span`, `mid`, `q1`, `len` live in opmasks `k4..k7`.
pub fn emit_literal_find_avx512_text() -> Result<Vec<u8>, CallError> {
    use AluOp as A;
    use Avx2TypedInst as I;
    use CondCode as CC;
    use DispKind as D;
    use Gpr as R;
    use MemWidth as MW;
    use Opmask as K;
    use RegAllocInst as RI;
    use SubWidth as SW;
    use SuperoptTypedInst as SI;
    use Zmm as Z;

    let mut asm: TypedAsmProgram<Avx2TypedInst> = TypedAsmProgram::new();
    let l_loop128 = asm.new_label();
    let l_cand128_0 = asm.new_label();
    let l_check128_1 = asm.new_label();
    let l_cand128_1 = asm.new_label();
    let l_next128 = asm.new_label();
    let l_cand = asm.new_label();
    let l_cand_lo_loop = asm.new_label();
    let l_vfy_lo = asm.new_label();
    let l_miss_lo = asm.new_label();
    let l_cand_hi32 = asm.new_label();
    let l_cand_hi_loop = asm.new_label();
    let l_vfy_hi = asm.new_label();
    let l_miss_hi = asm.new_label();
    let l_cand_exhausted = asm.new_label();
    let l_cand_resume = asm.new_label();
    let l_vfound = asm.new_label();
    let l_loop64 = asm.new_label();
    let l_tail = asm.new_label();
    let l_tcmp = asm.new_label();
    let l_tnext = asm.new_label();
    let l_notfound = asm.new_label();
    let l_done = asm.new_label();
    let l_notfound_early = asm.new_label();
    let l_ret = asm.new_label();

    // 1. Entry checks: op == 1 -> else -44
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-44i64) as u64,
    }));
    asm.push(I::base(RI::CmpRI8 {
        lhs: R::Rdx,
        imm8: 1,
    }));
    asm.jcc(CC::Ne, l_ret);

    // 2. len <= 65536 (unsigned) -> else -1
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-1i64) as u64,
    }));
    asm.push(I::base(RI::MovImm32Z {
        dst: R::Rdx,
        imm: 0x10000,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rcx,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Ugt, l_ret);

    // 3. ctx[1..8] == 0 -> else -1
    for off in 1i8..=7i8 {
        asm.push(I::base(RI::LoadMemDisp {
            width: MW::U8,
            dst: R::Rdx,
            base: R::Rdi,
            disp: D::Disp8(off),
        }));
        asm.push(I::base(RI::TestSelf(R::Rdx)));
        asm.jcc(CC::Ne, l_ret);
    }

    // 4. needle_len = ctx[0] in 1..=64; r8 = span = needle_len - 1 in 0..=63
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::R8,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(I::DecReg(R::R8));
    asm.push(I::base(RI::CmpRI8 {
        lhs: R::R8,
        imm8: 63,
    }));
    asm.jcc(CC::Ugt, l_ret);

    // 5. Early refusal when needle_len > len (equivalently len <= span) -> -2 with zero ZMM use
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rcx,
        rhs: R::R8,
    }));
    asm.jcc(CC::Ule, l_notfound_early);

    // 6. Save constants in k4..k7 and broadcast 5 filter bytes into zmm0, zmm1, zmm2, zmm3, zmm12
    asm.push(I::KmovqFromGpr {
        dst: K::K7,
        src: R::Rcx,
    });
    asm.push(I::KmovqFromGpr {
        dst: K::K4,
        src: R::R8,
    });

    // zmm0 = broadcast(needle[0])
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        disp: D::Disp8(8),
    }));
    asm.push(I::VpbroadcastbZmmFromGpr {
        dst: Z::Zmm0,
        src: R::Rdx,
    });

    // zmm1 = broadcast(needle[span])
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        idx: R::R8,
        disp: D::Disp8(8),
    }));
    asm.push(I::VpbroadcastbZmmFromGpr {
        dst: Z::Zmm1,
        src: R::Rdx,
    });

    // r11 = mid = span >> 1; k5 = mid; zmm2 = broadcast(needle[mid])
    asm.push(I::base(RI::MovRR {
        dst: R::R11,
        src: R::R8,
    }));
    asm.push(I::base(RI::MovImm32Z {
        dst: R::Rcx,
        imm: 1,
    }));
    asm.push(I::base(RI::ShiftCl {
        op: crate::x86_typed::ShiftOp::Shr,
        dst: R::R11,
    }));
    asm.push(I::KmovqFromGpr {
        dst: K::K5,
        src: R::R11,
    });
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        idx: R::R11,
        disp: D::Disp8(8),
    }));
    asm.push(I::VpbroadcastbZmmFromGpr {
        dst: Z::Zmm2,
        src: R::Rdx,
    });

    // r9 = q1 = span >> 2; k6 = q1; zmm3 = broadcast(needle[q1])
    asm.push(I::base(RI::MovRR {
        dst: R::R9,
        src: R::R11,
    }));
    asm.push(I::base(RI::ShiftCl {
        op: crate::x86_typed::ShiftOp::Shr,
        dst: R::R9,
    }));
    asm.push(I::KmovqFromGpr {
        dst: K::K6,
        src: R::R9,
    });
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        idx: R::R9,
        disp: D::Disp8(8),
    }));
    asm.push(I::VpbroadcastbZmmFromGpr {
        dst: Z::Zmm3,
        src: R::Rdx,
    });

    // zmm12 = broadcast(needle[mid + q1]) (note: mid + q1 <= span always)
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R9,
        src: R::R11,
    }));
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        idx: R::R9,
        disp: D::Disp8(8),
    }));
    asm.push(I::VpbroadcastbZmmFromGpr {
        dst: Z::Zmm12,
        src: R::Rdx,
    });

    // Initialize p = 0 (rax), r10 = io + 64, r11 = 128, rcx = len
    asm.push(I::base(RI::XorSelf32 { dst: R::Rax }));
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::Rsi,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::R10,
        imm8: 64,
    }));
    asm.push(I::base(RI::MovImm32Z {
        dst: R::R11,
        imm: 128,
    }));
    asm.push(I::KmovqToGpr {
        dst: R::Rcx,
        src: K::K7,
    });
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rcx,
        rhs: R::R11,
    }));
    asm.jcc(CC::Ult, l_loop64);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rcx,
        imm8: -128,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ugt, l_loop64);

    // 7. .Lloop128: ultra-lean 2-byte hot loop (only 4 loads / 128 bytes!)
    // Invariants: rax = p, r8 = p + span, r10 = io + 64, r11 = 128, rcx = len - 128
    asm.bind_label(l_loop128);
    // Chunk 0: [p .. p + 63]
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm4,
        base: R::Rsi,
        idx: R::Rax,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Z::Zmm0,
        src2: Z::Zmm4,
        mask: None,
    });
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm5,
        base: R::Rsi,
        idx: R::R8,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Z::Zmm1,
        src2: Z::Zmm5,
        mask: Some(K::K1),
    });

    // Chunk 1: [p + 64 .. p + 127] (base r10 = io + 64)
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm6,
        base: R::R10,
        idx: R::Rax,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K2,
        src1: Z::Zmm0,
        src2: Z::Zmm6,
        mask: None,
    });
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm7,
        base: R::R10,
        idx: R::R8,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K2,
        src1: Z::Zmm1,
        src2: Z::Zmm7,
        mask: Some(K::K2),
    });

    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K1,
    });
    asm.push(I::base(RI::TestSelf(R::Rdx)));
    asm.jcc(CC::Ne, l_cand128_0);

    asm.bind_label(l_check128_1);
    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K2,
    });
    asm.push(I::base(RI::TestSelf(R::Rdx)));
    asm.jcc(CC::Ne, l_cand128_1);

    asm.bind_label(l_next128);
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rax,
        src: R::R11,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R8,
        src: R::R11,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ule, l_loop128);
    asm.jmp(l_loop64);

    // 7b. Lazy 3rd/4th/5th SIMD filter for chunk 0 (preserves rax, r8, r10, r11, rcx, k2!)
    asm.bind_label(l_cand128_0);
    asm.push(I::KmovqToGpr {
        dst: R::R9,
        src: K::K5,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R9,
        src: R::Rax,
    }));
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm8,
        base: R::Rsi,
        idx: R::R9,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Z::Zmm2,
        src2: Z::Zmm8,
        mask: Some(K::K1),
    });
    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K6,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R9,
        src: R::Rdx,
    }));
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm10,
        base: R::Rsi,
        idx: R::R9,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Z::Zmm12,
        src2: Z::Zmm10,
        mask: Some(K::K1),
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rdx,
        src: R::Rax,
    }));
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm9,
        base: R::Rsi,
        idx: R::Rdx,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Z::Zmm3,
        src2: Z::Zmm9,
        mask: Some(K::K1),
    });
    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K1,
    });
    asm.push(I::base(RI::TestSelf(R::Rdx)));
    asm.jcc(CC::Eq, l_check128_1);
    asm.jmp(l_cand);

    // 7c. Lazy 3rd/4th/5th SIMD filter for chunk 1 (preserves rax, r8, r10, r11, rcx!)
    asm.bind_label(l_cand128_1);
    asm.push(I::KmovqToGpr {
        dst: R::R9,
        src: K::K5,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R9,
        src: R::Rax,
    }));
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm8,
        base: R::R10,
        idx: R::R9,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K2,
        src1: Z::Zmm2,
        src2: Z::Zmm8,
        mask: Some(K::K2),
    });
    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K6,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R9,
        src: R::Rdx,
    }));
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm10,
        base: R::R10,
        idx: R::R9,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K2,
        src1: Z::Zmm12,
        src2: Z::Zmm10,
        mask: Some(K::K2),
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rdx,
        src: R::Rax,
    }));
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm9,
        base: R::R10,
        idx: R::Rdx,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K2,
        src1: Z::Zmm3,
        src2: Z::Zmm9,
        mask: Some(K::K2),
    });
    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K2,
    });
    asm.push(I::base(RI::TestSelf(R::Rdx)));
    asm.jcc(CC::Eq, l_next128);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 64,
    }));

    // 8. Candidate verification (shared by k1, k2, and 64B loop)
    asm.bind_label(l_cand);
    asm.push(I::KmovqFromGpr {
        dst: K::K3,
        src: R::Rdx,
    });
    asm.push(I::base(RI::MovRR {
        dst: R::R9,
        src: R::Rdx,
    }));
    asm.push(I::Superopt(SI::Alu32RR {
        op: A::Band,
        dst: R::R9,
        src: R::R9,
    }));
    asm.jcc(CC::Eq, l_cand_hi32);

    // Low 32 bits of 64-bit mask
    asm.bind_label(l_cand_lo_loop);
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::R9,
    }));
    asm.push(I::DecReg(R::R10));
    asm.push(I::base(RI::MovRR {
        dst: R::R11,
        src: R::R9,
    }));
    asm.push(I::Not32(R::R11));
    asm.push(I::Superopt(SI::Alu32RR {
        op: A::Band,
        dst: R::R11,
        src: R::R10,
    }));
    asm.push(I::Popcnt32 {
        dst: R::R11,
        src: R::R11,
    });
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::Rax,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R10,
        src: R::R11,
    }));
    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K4,
    });
    asm.push(I::base(RI::MovImm32Z {
        dst: R::R11,
        imm: 1,
    }));
    asm.push(I::base(RI::IncReg(R::R10)));

    asm.bind_label(l_vfy_lo);
    asm.push(I::base(RI::CmpRR {
        lhs: R::R11,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Uge, l_vfound);
    asm.push(I::base(RI::LoadMemIdxSubCompact {
        width: SW::U8,
        dst: R::R8,
        base: R::Rsi,
        idx: R::R10,
    }));
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::Rcx,
        base: R::Rdi,
        idx: R::R11,
        disp: D::Disp8(8),
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ne, l_miss_lo);
    asm.push(I::base(RI::IncReg(R::R10)));
    asm.push(I::base(RI::IncReg(R::R11)));
    asm.jmp(l_vfy_lo);

    asm.bind_label(l_miss_lo);
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::R9,
    }));
    asm.push(I::DecReg(R::R10));
    asm.push(I::Superopt(SI::Alu32RR {
        op: A::Band,
        dst: R::R9,
        src: R::R10,
    }));
    asm.jcc(CC::Ne, l_cand_lo_loop);

    // High 32 bits of 64-bit mask
    asm.bind_label(l_cand_hi32);
    asm.push(I::KmovqToGpr {
        dst: R::R9,
        src: K::K3,
    });
    asm.push(I::base(RI::MovImm32Z {
        dst: R::Rcx,
        imm: 32,
    }));
    asm.push(I::base(RI::ShiftCl {
        op: crate::x86_typed::ShiftOp::Shr,
        dst: R::R9,
    }));
    asm.push(I::base(RI::TestSelf(R::R9)));
    asm.jcc(CC::Eq, l_cand_exhausted);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 32,
    }));

    asm.bind_label(l_cand_hi_loop);
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::R9,
    }));
    asm.push(I::DecReg(R::R10));
    asm.push(I::base(RI::MovRR {
        dst: R::R11,
        src: R::R9,
    }));
    asm.push(I::Not32(R::R11));
    asm.push(I::Superopt(SI::Alu32RR {
        op: A::Band,
        dst: R::R11,
        src: R::R10,
    }));
    asm.push(I::Popcnt32 {
        dst: R::R11,
        src: R::R11,
    });
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::Rax,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R10,
        src: R::R11,
    }));
    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K4,
    });
    asm.push(I::base(RI::MovImm32Z {
        dst: R::R11,
        imm: 1,
    }));
    asm.push(I::base(RI::IncReg(R::R10)));

    asm.bind_label(l_vfy_hi);
    asm.push(I::base(RI::CmpRR {
        lhs: R::R11,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Uge, l_vfound);
    asm.push(I::base(RI::LoadMemIdxSubCompact {
        width: SW::U8,
        dst: R::R8,
        base: R::Rsi,
        idx: R::R10,
    }));
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::Rcx,
        base: R::Rdi,
        idx: R::R11,
        disp: D::Disp8(8),
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ne, l_miss_hi);
    asm.push(I::base(RI::IncReg(R::R10)));
    asm.push(I::base(RI::IncReg(R::R11)));
    asm.jmp(l_vfy_hi);

    asm.bind_label(l_miss_hi);
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::R9,
    }));
    asm.push(I::DecReg(R::R10));
    asm.push(I::Superopt(SI::Alu32RR {
        op: A::Band,
        dst: R::R9,
        src: R::R10,
    }));
    asm.jcc(CC::Ne, l_cand_hi_loop);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 32,
    }));
    asm.jmp(l_cand_resume);

    asm.bind_label(l_cand_exhausted);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 64,
    }));

    asm.bind_label(l_cand_resume);
    asm.push(I::KmovqToGpr {
        dst: R::R8,
        src: K::K4,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R8,
        src: R::Rax,
    }));
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::Rsi,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::R10,
        imm8: 64,
    }));
    asm.push(I::base(RI::MovImm32Z {
        dst: R::R11,
        imm: 128,
    }));
    asm.push(I::KmovqToGpr {
        dst: R::Rcx,
        src: K::K7,
    });
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rcx,
        rhs: R::R11,
    }));
    asm.jcc(CC::Ult, l_loop64);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rcx,
        imm8: -128,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ule, l_loop128);

    // 9. .Lloop64: single 64-byte AVX-512BW cleanup loop (r8 == rax + span)
    asm.bind_label(l_loop64);
    asm.push(I::KmovqToGpr {
        dst: R::Rcx,
        src: K::K7,
    });
    asm.push(I::base(RI::MovRR {
        dst: R::Rdx,
        src: R::R8,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rdx,
        imm8: 64,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rdx,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ugt, l_tail);

    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm4,
        base: R::Rsi,
        idx: R::Rax,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Z::Zmm0,
        src2: Z::Zmm4,
        mask: None,
    });
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Z::Zmm5,
        base: R::Rsi,
        idx: R::R8,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Z::Zmm1,
        src2: Z::Zmm5,
        mask: Some(K::K1),
    });
    asm.push(I::KmovqToGpr {
        dst: R::Rdx,
        src: K::K1,
    });
    asm.push(I::base(RI::TestSelf(R::Rdx)));
    asm.jcc(CC::Ne, l_cand);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 64,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::R8,
        imm8: 64,
    }));
    asm.jmp(l_loop64);

    // 10. .Lvfound: recover start offset r10 - r11
    asm.bind_label(l_vfound);
    asm.push(I::base(RI::AluRR {
        op: A::Sub,
        dst: R::R10,
        src: R::R11,
    }));
    asm.push(I::base(RI::MovRR {
        dst: R::Rax,
        src: R::R10,
    }));
    asm.jmp(l_done);

    // 11. .Ltail: scalar tail for remaining < 64 positions (rcx == len)
    asm.bind_label(l_tail);
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rdx,
        src: R::Rax,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rdx,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ugt, l_notfound);
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::Rax,
    }));
    asm.push(I::base(RI::XorSelf32 { dst: R::R11 }));

    asm.bind_label(l_tcmp);
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R11,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Uge, l_done);
    asm.push(I::base(RI::LoadMemIdxSubCompact {
        width: SW::U8,
        dst: R::Rdx,
        base: R::Rsi,
        idx: R::R10,
    }));
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::R8,
        base: R::Rdi,
        idx: R::R11,
        disp: D::Disp8(8),
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rdx,
        rhs: R::R8,
    }));
    asm.jcc(CC::Ne, l_tnext);
    asm.push(I::base(RI::IncReg(R::R10)));
    asm.push(I::base(RI::IncReg(R::R11)));
    asm.jmp(l_tcmp);

    asm.bind_label(l_tnext);
    asm.push(I::base(RI::IncReg(R::Rax)));
    asm.jmp(l_tail);

    asm.bind_label(l_notfound);
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-2i64) as u64,
    }));

    asm.bind_label(l_done);
    asm.push(I::Superopt(SI::Vzeroupper));
    asm.jmp(l_ret);

    asm.bind_label(l_notfound_early);
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-2i64) as u64,
    }));

    asm.bind_label(l_ret);
    asm.push(I::base(RI::Ret));

    let encoded = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .map_err(|e| {
            CallError::new(
                "E_LITERAL_FIND_AVX512_ENCODE",
                format!("x86_typed AVX-512 encode failed: {e}"),
            )
        })?;
    Ok(encoded.bytes)
}

/// Emit standalone PIC x86-64 scalar SWAR machine code for `noble_literal_find` via
/// [`TypedAsmProgram<SuperoptTypedInst>`] with ZERO vector instructions.
///
/// Architecture:
/// - Zero vector instructions (100% scalar baseline x86-64 GPR instructions only).
/// - Every instruction decodes via `X86_64RegAllocSuperoptSem.decodeSuperoptAt` (encoded with
///   `BranchRelaxPolicy::FixedRel32`).
/// - 2x-unrolled 16-byte/iter 3-byte combined SWAR filter:
///   `x = (w_first ^ bf) | (w_last ^ bl) | (w_mid ^ bm)`
///   `haszero(x) = (x - 0x0101010101010101) & ~x & 0x8080808080808080`
///   with a single combined branch per 16 bytes, zero spills in the hot loop, followed by an
///   8-byte SWAR cleanup and clean scalar tail.
pub fn emit_literal_find_swar_fast_text() -> Result<Vec<u8>, CallError> {
    use AluOp as A;
    use CondCode as CC;
    use DispKind as D;
    use Gpr as R;
    use MemWidth as MW;
    use RegAllocInst as RI;
    use ShiftOp as SO;
    use SubWidth as SW;
    use SuperoptTypedInst as SI;

    use crate::x86_typed::ShiftOp;

    let mut asm: TypedAsmProgram<SuperoptTypedInst> = TypedAsmProgram::new();
    let l_ret_fast = asm.new_label();
    let l_swar16 = asm.new_label();
    let l_hit16_lo = asm.new_label();
    let l_hit16_hi = asm.new_label();
    let l_verify8 = asm.new_label();
    let l_scan_m = asm.new_label();
    let l_scan_m_next = asm.new_label();
    let l_vfy_j = asm.new_label();
    let l_vfy_miss = asm.new_label();
    let l_vfy_found = asm.new_label();
    let l_verify8_done = asm.new_label();
    let l_swar8_prep = asm.new_label();
    let l_swar8_from_endtail = asm.new_label();
    let l_swar_tail = asm.new_label();
    let l_tail_j = asm.new_label();
    let l_tail_next = asm.new_label();
    let l_tail_found = asm.new_label();
    let l_notfound = asm.new_label();
    let l_pop_ret = asm.new_label();

    // 1. Entry checks (before pushing any callee-saved registers)
    asm.push(SI::Base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-44i64) as u64,
    }));
    asm.push(SI::Base(RI::CmpRI8 {
        lhs: R::Rdx,
        imm8: 1,
    }));
    asm.jcc(CC::Ne, l_ret_fast);

    asm.push(SI::Base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-1i64) as u64,
    }));
    asm.push(SI::Base(RI::MovImm32Z {
        dst: R::Rdx,
        imm: 0x10000,
    }));
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::Rcx,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Ugt, l_ret_fast);

    // Load 64-bit needle_len from [rdi]
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R8,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::CmpRI8 {
        lhs: R::R8,
        imm8: 1,
    }));
    asm.jcc(CC::Ult, l_ret_fast);
    asm.push(SI::Base(RI::CmpRI8 {
        lhs: R::R8,
        imm8: 64,
    }));
    asm.jcc(CC::Ugt, l_ret_fast);

    // If needle_len > len -> -2 immediately
    asm.push(SI::Base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-2i64) as u64,
    }));
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ugt, l_ret_fast);

    // 2. Save 6 callee-saved GPRs (48 bytes stack, zero spills in hot loop)
    asm.push(SI::Base(RI::PushReg(R::Rbx)));
    asm.push(SI::Base(RI::PushReg(R::Rbp)));
    asm.push(SI::Base(RI::PushReg(R::R12)));
    asm.push(SI::Base(RI::PushReg(R::R13)));
    asm.push(SI::Base(RI::PushReg(R::R14)));
    asm.push(SI::Base(RI::PushReg(R::R15)));

    // 3. Setup SWAR constants: r13 = 0x0101..., rbp = 0x8080...
    asm.push(SI::Base(RI::MovImm64 {
        dst: R::R13,
        imm: 0x0101_0101_0101_0101,
    }));
    asm.push(SI::Base(RI::MovImm64 {
        dst: R::Rbp,
        imm: 0x8080_8080_8080_8080,
    }));

    // r10 = span = L - 1; r11 = mid = span >> 1
    asm.push(SI::Base(RI::MovRR {
        dst: R::R10,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::R10,
        imm8: -1,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::R11,
        src: R::R10,
    }));
    asm.push(SI::Base(RI::ShiftOne {
        op: SO::Shr,
        dst: R::R11,
    }));

    // Broadcast needle[0] -> rbx, needle[span] -> r12, needle[mid] -> r14
    asm.push(SI::LeaDisp {
        dst: R::Rax,
        base: R::Rdi,
        disp: D::Disp8(8),
    });
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::Rbx,
        base: R::Rdi,
        disp: D::Disp8(8),
    }));
    asm.push(SI::Base(RI::ImulRR {
        dst: R::Rbx,
        src: R::R13,
    }));
    asm.push(SI::Base(RI::LoadMemIdxSubForcedRex {
        width: SW::U8,
        dst: R::R12,
        base: R::Rax,
        idx: R::R10,
    }));
    asm.push(SI::Base(RI::ImulRR {
        dst: R::R12,
        src: R::R13,
    }));
    asm.push(SI::Base(RI::LoadMemIdxSubForcedRex {
        width: SW::U8,
        dst: R::R14,
        base: R::Rax,
        idx: R::R11,
    }));
    asm.push(SI::Base(RI::ImulRR {
        dst: R::R14,
        src: R::R13,
    }));

    // Running pointers: rax = io, r15 = io + span, rdx = io + mid
    asm.push(SI::Base(RI::MovRR {
        dst: R::Rax,
        src: R::Rsi,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::R15,
        src: R::Rsi,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Add,
        dst: R::R15,
        src: R::R10,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::Rdx,
        src: R::Rsi,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Add,
        dst: R::Rdx,
        src: R::R11,
    }));

    // rcx = len - L (>= 0). If < 15, skip 16-byte loop.
    asm.push(SI::Base(RI::AluRR {
        op: A::Sub,
        dst: R::Rcx,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::CmpRI8 {
        lhs: R::Rcx,
        imm8: 15,
    }));
    asm.jcc(CC::Ult, l_swar8_prep);

    // rcx = io + (len - L - 15) = end_16
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rcx,
        imm8: -15,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Add,
        dst: R::Rcx,
        src: R::Rsi,
    }));

    // 4. .Lswar16: 2x-unrolled 16B/iter 3-byte combined SWAR loop
    asm.bind_label(l_swar16);
    // Chunk 0: [rax .. rax+7]
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R8,
        base: R::Rax,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R9,
        base: R::R15,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R10,
        base: R::Rdx,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R8,
        src: R::Rbx,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R9,
        src: R::R12,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R10,
        src: R::R14,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bor,
        dst: R::R8,
        src: R::R9,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bor,
        dst: R::R8,
        src: R::R10,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::R9,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Sub,
        dst: R::R9,
        src: R::R13,
    }));
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Bxor,
        dst: R::R8,
        imm8: -1,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Band,
        dst: R::R9,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Band,
        dst: R::R9,
        src: R::Rbp,
    }));

    // Chunk 1: [rax+8 .. rax+15]
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R8,
        base: R::Rax,
        disp: D::Disp8(8),
    }));
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R10,
        base: R::R15,
        disp: D::Disp8(8),
    }));
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R11,
        base: R::Rdx,
        disp: D::Disp8(8),
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R8,
        src: R::Rbx,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R10,
        src: R::R12,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R11,
        src: R::R14,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bor,
        dst: R::R8,
        src: R::R10,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bor,
        dst: R::R8,
        src: R::R11,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::R10,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Sub,
        dst: R::R10,
        src: R::R13,
    }));
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Bxor,
        dst: R::R8,
        imm8: -1,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Band,
        dst: R::R10,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Band,
        dst: R::R10,
        src: R::Rbp,
    }));

    // Single combined branch per 16 bytes
    asm.push(SI::Base(RI::MovRR {
        dst: R::R8,
        src: R::R9,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bor,
        dst: R::R8,
        src: R::R10,
    }));
    asm.push(SI::Base(RI::TestSelf(R::R8)));
    asm.jcc(CC::Ne, l_hit16_lo);

    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 16,
    }));
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::R15,
        imm8: 16,
    }));
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rdx,
        imm8: 16,
    }));
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::Rax,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ule, l_swar16);

    // Restore rcx = end_tail = end_16 + 15 and fall into 8-byte cleanup
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rcx,
        imm8: 15,
    }));
    asm.jmp(l_swar8_from_endtail);

    // 5. Candidate dispatch for 16-byte SWAR hit
    asm.bind_label(l_hit16_lo);
    asm.push(SI::Base(RI::TestSelf(R::R9)));
    asm.jcc(CC::Ne, l_verify8);

    asm.bind_label(l_hit16_hi);
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 8,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::R9,
        src: R::R10,
    }));

    // .Lverify8: check every set high-bit lane k=0..7 in r9 at base pointer rax
    asm.bind_label(l_verify8);
    asm.push(SI::Base(RI::XorSelf32 { dst: R::R11 }));
    asm.bind_label(l_scan_m);
    asm.push(SI::Base(RI::TestSelf(R::R9)));
    asm.jcc(CC::Eq, l_verify8_done);
    asm.push(SI::Base(RI::MovRR {
        dst: R::R8,
        src: R::R9,
    }));
    asm.push(SI::Base(RI::AluRI32 {
        op: A::Band,
        dst: R::R8,
        imm32: 0x80,
    }));
    asm.push(SI::Base(RI::TestSelf(R::R8)));
    asm.jcc(CC::Eq, l_scan_m_next);

    // Verify full needle[0..L) at r10 = rax + k (r11)
    asm.push(SI::Base(RI::MovRR {
        dst: R::R10,
        src: R::Rax,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Add,
        dst: R::R10,
        src: R::R11,
    }));
    asm.push(SI::LeaDisp {
        dst: R::R15,
        base: R::Rdi,
        disp: D::Disp8(8),
    });
    asm.push(SI::Base(RI::XorSelf32 { dst: R::R8 }));

    asm.bind_label(l_vfy_j);
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R11,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::R11,
    }));
    asm.jcc(CC::Uge, l_vfy_found);
    asm.push(SI::Base(RI::LoadMemIdxSubForcedRex {
        width: SW::U8,
        dst: R::Rdx,
        base: R::R10,
        idx: R::R8,
    }));
    asm.push(SI::Base(RI::LoadMemIdxSubForcedRex {
        width: SW::U8,
        dst: R::R11,
        base: R::R15,
        idx: R::R8,
    }));
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::Rdx,
        rhs: R::R11,
    }));
    asm.jcc(CC::Ne, l_vfy_miss);
    asm.push(SI::Base(RI::IncReg(R::R8)));
    asm.jmp(l_vfy_j);

    asm.bind_label(l_vfy_miss);
    asm.push(SI::Base(RI::MovRR {
        dst: R::R11,
        src: R::R10,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Sub,
        dst: R::R11,
        src: R::Rax,
    }));

    asm.bind_label(l_scan_m_next);
    asm.push(SI::Base(RI::IncReg(R::R11)));
    asm.push(SI::Base(RI::ShiftImm8 {
        op: SO::Shr,
        dst: R::R9,
        shamt: 8,
    }));
    asm.jmp(l_scan_m);

    asm.bind_label(l_vfy_found);
    asm.push(SI::Base(RI::MovRR {
        dst: R::Rax,
        src: R::R10,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Sub,
        dst: R::Rax,
        src: R::Rsi,
    }));
    asm.jmp(l_pop_ret);

    // Exhausted 8-byte chunk: advance rax += 8, restore r15 = rax + span and rdx = rax + mid
    asm.bind_label(l_verify8_done);
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 8,
    }));
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R8,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::R8,
        imm8: -1,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::R15,
        src: R::Rax,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Add,
        dst: R::R15,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::ShiftOne {
        op: SO::Shr,
        dst: R::R8,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::Rdx,
        src: R::Rax,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Add,
        dst: R::Rdx,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::Rax,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ule, l_swar16);

    // Restore rcx = end_tail = end_16 + 15
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rcx,
        imm8: 15,
    }));
    asm.jmp(l_swar8_from_endtail);

    // 6. Entry to 8-byte cleanup when len - L < 15 (rcx = len - L)
    asm.bind_label(l_swar8_prep);
    asm.push(SI::Base(RI::AluRR {
        op: A::Add,
        dst: R::Rcx,
        src: R::Rsi,
    }));

    // .Lswar8_from_endtail: rcx == io + len - L; skip 8 bytes fast if rax + 7 <= rcx and mask == 0
    asm.bind_label(l_swar8_from_endtail);
    asm.push(SI::Base(RI::MovRR {
        dst: R::R8,
        src: R::Rax,
    }));
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::R8,
        imm8: 7,
    }));
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ugt, l_swar_tail);

    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R8,
        base: R::Rax,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R9,
        base: R::R15,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R10,
        base: R::Rdx,
        disp: D::Zero,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R8,
        src: R::Rbx,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R9,
        src: R::R12,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bxor,
        dst: R::R10,
        src: R::R14,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bor,
        dst: R::R8,
        src: R::R9,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Bor,
        dst: R::R8,
        src: R::R10,
    }));
    asm.push(SI::Base(RI::MovRR {
        dst: R::R9,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Sub,
        dst: R::R9,
        src: R::R13,
    }));
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Bxor,
        dst: R::R8,
        imm8: -1,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Band,
        dst: R::R9,
        src: R::R8,
    }));
    asm.push(SI::Base(RI::AluRR {
        op: A::Band,
        dst: R::R9,
        src: R::Rbp,
    }));
    asm.push(SI::Base(RI::TestSelf(R::R9)));
    asm.jcc(CC::Ne, l_swar_tail);
    asm.push(SI::Base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 8,
    }));

    // 7. .Lswar_tail: scalar confirmation for remaining <= 15 positions (rcx == io + len - L)
    asm.bind_label(l_swar_tail);
    asm.push(SI::LeaDisp {
        dst: R::R15,
        base: R::Rdi,
        disp: D::Disp8(8),
    });
    asm.push(SI::Base(RI::LoadMemDisp {
        width: MW::U64,
        dst: R::R9,
        base: R::Rdi,
        disp: D::Zero,
    }));

    let l_tail_loop = asm.new_label();
    asm.bind_label(l_tail_loop);
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::Rax,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ugt, l_notfound);
    asm.push(SI::Base(RI::XorSelf32 { dst: R::R8 }));

    asm.bind_label(l_tail_j);
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::R9,
    }));
    asm.jcc(CC::Uge, l_tail_found);
    asm.push(SI::Base(RI::LoadMemIdxSubForcedRex {
        width: SW::U8,
        dst: R::R10,
        base: R::Rax,
        idx: R::R8,
    }));
    asm.push(SI::Base(RI::LoadMemIdxSubForcedRex {
        width: SW::U8,
        dst: R::R11,
        base: R::R15,
        idx: R::R8,
    }));
    asm.push(SI::Base(RI::CmpRR {
        lhs: R::R10,
        rhs: R::R11,
    }));
    asm.jcc(CC::Ne, l_tail_next);
    asm.push(SI::Base(RI::IncReg(R::R8)));
    asm.jmp(l_tail_j);

    asm.bind_label(l_tail_next);
    asm.push(SI::Base(RI::IncReg(R::Rax)));
    asm.jmp(l_tail_loop);

    asm.bind_label(l_tail_found);
    asm.push(SI::Base(RI::AluRR {
        op: A::Sub,
        dst: R::Rax,
        src: R::Rsi,
    }));
    asm.jmp(l_pop_ret);

    asm.bind_label(l_notfound);
    asm.push(SI::Base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-2i64) as u64,
    }));

    asm.bind_label(l_pop_ret);
    asm.push(SI::Base(RI::PopReg(R::R15)));
    asm.push(SI::Base(RI::PopReg(R::R14)));
    asm.push(SI::Base(RI::PopReg(R::R13)));
    asm.push(SI::Base(RI::PopReg(R::R12)));
    asm.push(SI::Base(RI::PopReg(R::Rbp)));
    asm.push(SI::Base(RI::PopReg(R::Rbx)));

    asm.bind_label(l_ret_fast);
    asm.push(SI::Base(RI::Ret));

    let encoded = asm
        .encode_leaf(BranchRelaxPolicy::FixedRel32)
        .map_err(|e| {
            CallError::new(
                "E_LITERAL_FIND_SWAR_ENCODE",
                format!("x86_typed SWAR encode failed: {e}"),
            )
        })?;
    Ok(encoded.bytes)
}

/// Compiled artifact for either the AVX-512BW or scalar SWAR literal-find kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledLiteralFindKernel {
    pub fn_name: String,
    pub ssa_blake3: String,
    pub spec_ssa_blake3: String,
    pub text_bytes: Vec<u8>,
    pub text_blake3: String,
    pub elf_bytes: Vec<u8>,
    pub elf_blake3: String,
}

fn compile_literal_find_with(
    ssa_src: &str,
    fn_name_override: Option<&str>,
    emit_text: fn() -> Result<Vec<u8>, CallError>,
) -> Result<CompiledLiteralFindKernel, CallError> {
    let prog = recognize_literal_find_spec(ssa_src)?;
    let spec = parse_store_world_ssa(
        LITERAL_FIND_SPEC_NSSA,
        &CalleeRegistry::with_builtin_proved_kernels(),
    )?;
    let fn_name = fn_name_override
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(prog.fn_name())
        .to_string();
    let text_bytes = emit_text()?;
    let elf_bytes = package_linked_pic_elf64_so(&fn_name, &text_bytes, &[])?;
    Ok(CompiledLiteralFindKernel {
        fn_name,
        ssa_blake3: prog.ssa_blake3().to_string(),
        spec_ssa_blake3: spec.ssa_blake3().to_string(),
        text_blake3: blake3::hash(&text_bytes).to_hex().to_string(),
        elf_blake3: blake3::hash(&elf_bytes).to_hex().to_string(),
        text_bytes,
        elf_bytes,
    })
}

/// Compile `kernels/search/literal_find.nssa` to the AVX-512BW 128B/iter kernel.
pub fn compile_literal_find_avx512(
    ssa_src: &str,
    fn_name_override: Option<&str>,
) -> Result<CompiledLiteralFindKernel, CallError> {
    compile_literal_find_with(ssa_src, fn_name_override, emit_literal_find_avx512_text)
}

/// Compile `kernels/search/literal_find.nssa` to the fast 16B/iter scalar SWAR kernel.
pub fn compile_literal_find_swar_fast(
    ssa_src: &str,
    fn_name_override: Option<&str>,
) -> Result<CompiledLiteralFindKernel, CallError> {
    compile_literal_find_with(ssa_src, fn_name_override, emit_literal_find_swar_fast_text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_kernels_emit_and_package_cleanly() {
        let avx512 = compile_literal_find_avx512(LITERAL_FIND_SPEC_NSSA, None)
            .expect("avx512 literal_find compiles");
        let swar = compile_literal_find_swar_fast(LITERAL_FIND_SPEC_NSSA, None)
            .expect("swar literal_find compiles");
        assert_eq!(avx512.fn_name, "noble_literal_find");
        assert_eq!(swar.fn_name, "noble_literal_find");
        assert!(!avx512.text_bytes.is_empty());
        assert!(!swar.text_bytes.is_empty());

        let lv_avx =
            noble_pcc::pcc_elf::extract_elf_symbol_text(&avx512.elf_bytes, "noble_literal_find")
                .expect("avx512 loader-view");
        assert_eq!(lv_avx.bytes, avx512.text_bytes);

        let lv_swar =
            noble_pcc::pcc_elf::extract_elf_symbol_text(&swar.elf_bytes, "noble_literal_find")
                .expect("swar loader-view");
        assert_eq!(lv_swar.bytes, swar.text_bytes);
    }
}
