//! Native PCC x86_64 / AVX-512BW emitters for the 3 additional formally proved Noble `.nssa`
//! kernels (`NSSA-0`):
//! - `emit-fnv1a-pcc` (`X86_64Fnv1aSem.lean` — 47-byte standalone PIC x86_64 FNV-1a 64-bit hash)
//! - `emit-rfc1071-cksum-pcc` (`X86_64CksumSem.lean` — 215-byte standalone PIC x86_64 RFC 1071 checksum)
//! - `emit-bytes-eq-pcc` (`X86_64MemEqSem.lean` — 134-byte standalone PIC AVX-512BW byte equality)
//!
//! Together with `avx2_emit.rs` (`resp_index_lf_avx512`, `emit-avx512-pcc`, `emit-avx2-pcc`),
//! this wires ALL 4 already-proved Noble kernels cleanly into `noble-lower` + `noble-pcc`.

use std::fs;
use std::path::PathBuf;

use serde::{Deserialize, Serialize};

use noble_pcc::pcc_elf::validate_carrier_fn_name;
use noble_ssa::pcc_ssa::{
    bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, parse_pcc_mem_ssa_function,
    PccElfError, PccMemBinOp, PccMemFunction, PccMemOperand, PccMemParamKind, PccMemStmt,
};

use crate::avx2_emit::package_pic_text_as_elf64_so;
use crate::x86_typed::{
    AluOp, AsmProgram, BranchRelaxPolicy, CondCode, DispKind, Gpr, LapInst, Opmask, RegAllocInst,
    ShiftOp, SubWidth, SuperoptTypedInst, TypedAsmProgram, Zmm,
};

// ============================================================================
// 1. FNV-1a 64-bit Hash (`X86_64Fnv1aSem.lean` — 47 bytes standalone PIC x86_64)
// ============================================================================

pub const FNV1A_STD_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
pub const FNV1A_STD_PRIME: u64 = 0x0000_0100_0000_01b3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fnv1aParams {
    pub offset_basis: u64,
    pub prime: u64,
}

#[derive(Clone, Debug)]
pub struct CompiledFnv1a {
    pub fn_name: String,
    pub params: Fnv1aParams,
    pub text_bytes: Vec<u8>,
    pub text_hex: String,
    pub text_blake3: String,
    pub elf_bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct EmitFnv1aPccArgs {
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub out_elf_path: PathBuf,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EmitFnv1aPccReceipt {
    pub status: String,
    pub compiled: bool,
    pub backend: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub out_elf_path: String,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub offset_basis_hex: String,
    pub prime_hex: String,
}

/// Recognizes a Noble `.nssa` 64-bit FNV-1a kernel matching `X86_64Fnv1aSem.extractFnv1aProg`
/// (supporting both `buf.load.u8` and bounds-checked `slice.load.u8` variants) and extracts
/// `(offset_basis, prime)`.
pub fn extract_fnv1a_params_from_ssa(ssa_fn: &PccMemFunction) -> Result<Fnv1aParams, PccElfError> {
    if ssa_fn.params.len() != 2
        || ssa_fn.params[0].kind != PccMemParamKind::BufU8
        || ssa_fn.params[1].kind != PccMemParamKind::I64
    {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "fnv1a kernel must have signature `(buf.u8 %input, %n: i64) -> i64`",
        ));
    }
    if ssa_fn.stmts.len() != 1 {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "fnv1a kernel must consist of a single top-level `iterate` statement",
        ));
    }
    let PccMemStmt::ForLoop {
        iter_var,
        bound,
        acc_inits,
        body,
        acc_yields,
        final_dsts,
    } = &ssa_fn.stmts[0]
    else {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "fnv1a kernel body must be `iterate %n (%i, %h = <offset_basis>) { ... }`",
        ));
    };
    if *bound != PccMemOperand::Var(1)
        || acc_inits.len() != 1
        || acc_yields.len() != 1
        || final_dsts.len() != 1
        || ssa_fn.ret != PccMemOperand::Var(final_dsts[0])
    {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "fnv1a loop must iterate over %n with 1 accumulator and return its final value",
        ));
    }
    let (acc_var, offset_basis) = match acc_inits[0] {
        (v, PccMemOperand::Imm(imm)) => (v, imm as u64),
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "fnv1a accumulator initial value must be an integer constant offset basis",
            ));
        }
    };
    if body.len() != 3 {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "fnv1a loop body must contain exactly 3 statements (load, xor, mul)",
        ));
    }
    let byte_var = match &body[0] {
        PccMemStmt::BufLoadU8 { dst, base, idx }
            if *base == PccMemOperand::Var(0) && *idx == PccMemOperand::Var(*iter_var) =>
        {
            *dst
        }
        PccMemStmt::SliceLoadU8 {
            dst,
            base,
            len,
            idx,
        } if *base == PccMemOperand::Var(0)
            && *len == PccMemOperand::Var(1)
            && *idx == PccMemOperand::Var(*iter_var) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "fnv1a first loop statement must be `buf.load.u8 %input, %i` or `slice.load.u8`",
            ));
        }
    };
    let xor_var = match &body[1] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Xor,
            lhs,
            rhs,
        } if (*lhs == PccMemOperand::Var(acc_var) && *rhs == PccMemOperand::Var(byte_var))
            || (*lhs == PccMemOperand::Var(byte_var) && *rhs == PccMemOperand::Var(acc_var)) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "fnv1a second loop statement must be `i64.xor %acc, %b`",
            ));
        }
    };
    let (mul_var, prime) = match &body[2] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Mul,
            lhs,
            rhs: PccMemOperand::Imm(p),
        } if *lhs == PccMemOperand::Var(xor_var) => (*dst, *p as u64),
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Mul,
            lhs: PccMemOperand::Imm(p),
            rhs,
        } if *rhs == PccMemOperand::Var(xor_var) => (*dst, *p as u64),
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "fnv1a third loop statement must be `i64.mul %x, <prime>`",
            ));
        }
    };
    if acc_yields[0] != PccMemOperand::Var(mul_var) {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "fnv1a loop must yield the multiplied hash value",
        ));
    }
    Ok(Fnv1aParams {
        offset_basis,
        prime,
    })
}

/// Emits the exact 47-byte standalone PIC x86_64 FNV-1a `.text` matching
/// `X86_64Fnv1aSem.buildFnv1aBytes` byte-for-byte via LAP typed instructions.
pub fn emit_fnv1a_text(params: Fnv1aParams) -> Vec<u8> {
    let mut asm = AsmProgram::new();
    let loop_head = asm.new_label();
    let done = asm.new_label();

    asm.push(RegAllocInst::MovImm64 {
        dst: Gpr::Rax,
        imm: params.offset_basis,
    });
    asm.push(RegAllocInst::TestSelf(Gpr::Rsi));
    asm.jcc(CondCode::Sle, done);
    asm.push(RegAllocInst::MovImm64 {
        dst: Gpr::R8,
        imm: params.prime,
    });
    asm.push(RegAllocInst::XorSelf32 { dst: Gpr::Rcx });

    asm.bind_label(loop_head);
    asm.push(RegAllocInst::LoadMemIdxSubCompact {
        width: SubWidth::U8,
        dst: Gpr::Rdx,
        base: Gpr::Rdi,
        idx: Gpr::Rcx,
    });
    asm.push(RegAllocInst::AluRR {
        op: AluOp::Bxor,
        dst: Gpr::Rax,
        src: Gpr::Rdx,
    });
    asm.push(RegAllocInst::ImulRR {
        dst: Gpr::Rax,
        src: Gpr::R8,
    });
    asm.push(RegAllocInst::IncReg(Gpr::Rcx));
    asm.push(RegAllocInst::CmpRR {
        lhs: Gpr::Rcx,
        rhs: Gpr::Rsi,
    });
    asm.jcc(CondCode::Ult, loop_head);

    asm.bind_label(done);
    asm.push(RegAllocInst::Ret);

    let out = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("FNV-1a LAP program must encode")
        .bytes;
    debug_assert_eq!(out.len(), 47);
    out
}

pub fn compile_ssa_to_fnv1a(ssa_fn: &PccMemFunction) -> Result<CompiledFnv1a, PccElfError> {
    let params = extract_fnv1a_params_from_ssa(ssa_fn)?;
    let text_bytes = emit_fnv1a_text(params);
    let text_hex = bytes_to_hex(&text_bytes);
    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    let elf_bytes = package_pic_text_as_elf64_so(&ssa_fn.name, &text_bytes)?;
    Ok(CompiledFnv1a {
        fn_name: ssa_fn.name.clone(),
        params,
        text_bytes,
        text_hex,
        text_blake3,
        elf_bytes,
    })
}

pub fn run_emit_fnv1a_pcc(args: &EmitFnv1aPccArgs) -> Result<EmitFnv1aPccReceipt, PccElfError> {
    validate_carrier_fn_name(&args.fn_name)?;
    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading SSA {}: {e}", args.ssa_path.display()),
        )
    })?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let ssa_fn = parse_pcc_mem_ssa_function(&ssa_source, &args.fn_name)?;
    let compiled = compile_ssa_to_fnv1a(&ssa_fn)?;
    write_elf_output(&args.out_elf_path, &compiled.elf_bytes, "FNV-1a")?;
    Ok(EmitFnv1aPccReceipt {
        status: "ok".to_string(),
        compiled: true,
        backend: "noble-native-x86_64-fnv1a-u8/v1".to_string(),
        fn_name: compiled.fn_name,
        ssa_blake3,
        out_elf_path: args.out_elf_path.display().to_string(),
        text_size_bytes: compiled.text_bytes.len(),
        text_bytes_hex: compiled.text_hex,
        text_blake3: compiled.text_blake3,
        offset_basis_hex: format!("0x{:016x}", compiled.params.offset_basis),
        prime_hex: format!("0x{:016x}", compiled.params.prime),
    })
}

// ============================================================================
// 2. RFC 1071 Internet Checksum (`X86_64CksumSem.lean` — 215 bytes PIC x86_64)
// ============================================================================

#[derive(Clone, Debug)]
pub struct CompiledRfc1071Cksum {
    pub fn_name: String,
    pub text_bytes: Vec<u8>,
    pub text_hex: String,
    pub text_blake3: String,
    pub elf_bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct EmitRfc1071CksumPccArgs {
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub out_elf_path: PathBuf,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EmitRfc1071CksumPccReceipt {
    pub status: String,
    pub compiled: bool,
    pub backend: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub out_elf_path: String,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub text_blake3: String,
}

fn match_fold16_step(
    stmts: &[PccMemStmt],
    input_var: usize,
) -> Result<usize, PccElfError> {
    if stmts.len() != 3 {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "rfc1071 fold16 step requires 3 statements (and 0xffff, shr 16, add)",
        ));
    }
    let lo_var = match &stmts[0] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::And,
            lhs,
            rhs,
        } if (*lhs == PccMemOperand::Var(input_var) && *rhs == PccMemOperand::Imm(0xffff))
            || (*rhs == PccMemOperand::Var(input_var) && *lhs == PccMemOperand::Imm(0xffff)) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "rfc1071 fold16 step expected `i64.and %x, 65535`",
            ));
        }
    };
    let hi_var = match &stmts[1] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Shr,
            lhs,
            rhs: PccMemOperand::Imm(16),
        } if *lhs == PccMemOperand::Var(input_var) => *dst,
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "rfc1071 fold16 step expected `i64.shr %x, 16`",
            ));
        }
    };
    match &stmts[2] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Add,
            lhs,
            rhs,
        } if (*lhs == PccMemOperand::Var(lo_var) && *rhs == PccMemOperand::Var(hi_var))
            || (*lhs == PccMemOperand::Var(hi_var) && *rhs == PccMemOperand::Var(lo_var)) =>
        {
            Ok(*dst)
        }
        _ => Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "rfc1071 fold16 step expected `i64.add %lo, %hi`",
        )),
    }
}

/// Validates a Noble `.nssa` RFC 1071 checksum kernel matching `X86_64CksumSem.extractRfc1071Prog`
/// (with optional trailing redundant `i64.and %inv, 0xffff`).
pub fn validate_rfc1071_cksum_ssa(ssa_fn: &PccMemFunction) -> Result<(), PccElfError> {
    if ssa_fn.params.len() != 3
        || ssa_fn.params[0].kind != PccMemParamKind::BufU8
        || ssa_fn.params[1].kind != PccMemParamKind::I64
        || ssa_fn.params[2].kind != PccMemParamKind::I64
    {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "rfc1071 kernel must have signature `(buf.u8 %data, %n: i64, %init_sum: i64) -> i64`",
        ));
    }
    if ssa_fn.stmts.len() != 11 && ssa_fn.stmts.len() != 12 {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "rfc1071 kernel must have 1 loop + 3 fold16 steps (9 stmts) + xor 0xffff (+ optional and 0xffff)",
        ));
    }
    let PccMemStmt::ForLoop {
        iter_var,
        bound,
        acc_inits,
        body,
        acc_yields,
        final_dsts,
    } = &ssa_fn.stmts[0]
    else {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "rfc1071 first statement must be `iterate %n (%i, %acc = %init_sum) { ... }`",
        ));
    };
    if *bound != PccMemOperand::Var(1)
        || acc_inits.len() != 1
        || acc_yields.len() != 1
        || final_dsts.len() != 1
        || acc_inits[0].1 != PccMemOperand::Var(2)
    {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "rfc1071 loop must iterate %n with single accumulator initialized from %init_sum",
        ));
    }
    let acc_var = acc_inits[0].0;
    let raw_var = final_dsts[0];
    if body.len() != 4 {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "rfc1071 loop body must have 4 statements (load.u8, and 1, if odd/even, add)",
        ));
    }
    let b_var = match &body[0] {
        PccMemStmt::BufLoadU8 { dst, base, idx }
            if *base == PccMemOperand::Var(0) && *idx == PccMemOperand::Var(*iter_var) =>
        {
            *dst
        }
        PccMemStmt::SliceLoadU8 {
            dst,
            base,
            len,
            idx,
        } if *base == PccMemOperand::Var(0)
            && *len == PccMemOperand::Var(1)
            && *idx == PccMemOperand::Var(*iter_var) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "rfc1071 loop[0] must load `buf.load.u8 %data, %i`",
            ));
        }
    };
    let is_odd_var = match &body[1] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::And,
            lhs,
            rhs,
        } if (*lhs == PccMemOperand::Var(*iter_var) && *rhs == PccMemOperand::Imm(1))
            || (*rhs == PccMemOperand::Var(*iter_var) && *lhs == PccMemOperand::Imm(1)) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "rfc1071 loop[1] must be `i64.and %i, 1`",
            ));
        }
    };
    let term_var = match &body[2] {
        PccMemStmt::Ite {
            dst,
            cond,
            then_stmts,
            then_yield,
            else_stmts,
            else_yield,
        } if *cond == PccMemOperand::Var(is_odd_var)
            && then_stmts.is_empty()
            && *then_yield == PccMemOperand::Var(b_var)
            && else_stmts.len() == 1 =>
        {
            let shl_ok = matches!(
                &else_stmts[0],
                PccMemStmt::Bin {
                    dst: hi_dst,
                    op: PccMemBinOp::Shl,
                    lhs,
                    rhs: PccMemOperand::Imm(8),
                } if *lhs == PccMemOperand::Var(b_var) && *else_yield == PccMemOperand::Var(*hi_dst)
            );
            if !shl_ok {
                return Err(PccElfError::new(
                    "E_KERNEL_UNSUPPORTED_SSA",
                    "rfc1071 else branch must compute `i64.shl %b, 8` and yield it",
                ));
            }
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "rfc1071 loop[2] must be `if %is_odd { yield %b } else { %hi = i64.shl %b, 8; yield %hi }`",
            ));
        }
    };
    match &body[3] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Add,
            lhs,
            rhs,
        } if ((*lhs == PccMemOperand::Var(acc_var) && *rhs == PccMemOperand::Var(term_var))
            || (*rhs == PccMemOperand::Var(acc_var) && *lhs == PccMemOperand::Var(term_var)))
            && acc_yields[0] == PccMemOperand::Var(*dst) => {}
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "rfc1071 loop[3] must be `i64.add %acc, %term` and yield it",
            ));
        }
    }

    let f1 = match_fold16_step(&ssa_fn.stmts[1..4], raw_var)?;
    let f2 = match_fold16_step(&ssa_fn.stmts[4..7], f1)?;
    let f3 = match_fold16_step(&ssa_fn.stmts[7..10], f2)?;

    let xor_var = match &ssa_fn.stmts[10] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Xor,
            lhs,
            rhs,
        } if (*lhs == PccMemOperand::Var(f3) && *rhs == PccMemOperand::Imm(0xffff))
            || (*rhs == PccMemOperand::Var(f3) && *lhs == PccMemOperand::Imm(0xffff)) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_KERNEL_UNSUPPORTED_SSA",
                "rfc1071 post-fold must end with `i64.xor %f3, 65535`",
            ));
        }
    };

    let expected_ret = if ssa_fn.stmts.len() == 12 {
        match &ssa_fn.stmts[11] {
            PccMemStmt::Bin {
                dst,
                op: PccMemBinOp::And,
                lhs,
                rhs,
            } if (*lhs == PccMemOperand::Var(xor_var) && *rhs == PccMemOperand::Imm(0xffff))
                || (*rhs == PccMemOperand::Var(xor_var) && *lhs == PccMemOperand::Imm(0xffff)) =>
            {
                *dst
            }
            _ => {
                return Err(PccElfError::new(
                    "E_KERNEL_UNSUPPORTED_SSA",
                    "rfc1071 optional final statement must be `i64.and %inv, 65535`",
                ));
            }
        }
    } else {
        xor_var
    };

    if ssa_fn.ret != PccMemOperand::Var(expected_ret) {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "rfc1071 kernel must return the complemented 16-bit checksum",
        ));
    }
    Ok(())
}

/// Emits the exact 215-byte standalone PIC x86_64 RFC 1071 checksum `.text` matching
/// `X86_64CksumSem.rfc1071CksumBytes` byte-for-byte via LAP typed instructions.
pub fn emit_rfc1071_cksum_text() -> Vec<u8> {
    let mut asm = TypedAsmProgram::<LapInst>::new();
    let loop32 = asm.new_label();
    let loop8_check = asm.new_label();
    let loop8 = asm.new_label();
    let loop2_check = asm.new_label();
    let loop2 = asm.new_label();
    let tail1_check = asm.new_label();
    let fold = asm.new_label();

    // Segment 0: 32B unrolled 4x8B carry-chain loop
    asm.push(LapInst::base(RegAllocInst::XorSelf32 { dst: Gpr::Rax }));
    asm.push(LapInst::base(RegAllocInst::XorSelf32 { dst: Gpr::R8 }));
    asm.push(LapInst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: Gpr::Rsi,
    }));
    asm.push(LapInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Band,
        dst: Gpr::R9,
        imm8: -32,
    }));
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::R9,
    }));
    asm.jcc(CondCode::Uge, loop8_check);

    asm.bind_label(loop32);
    asm.push(LapInst::Add64FromMemIdxDisp {
        dst: Gpr::Rax,
        base: Gpr::Rdi,
        idx: Gpr::R8,
        disp: DispKind::Zero,
    });
    asm.push(LapInst::Adc64FromMemIdxDisp {
        dst: Gpr::Rax,
        base: Gpr::Rdi,
        idx: Gpr::R8,
        disp: DispKind::Disp8(8),
    });
    asm.push(LapInst::Adc64FromMemIdxDisp {
        dst: Gpr::Rax,
        base: Gpr::Rdi,
        idx: Gpr::R8,
        disp: DispKind::Disp8(16),
    });
    asm.push(LapInst::Adc64FromMemIdxDisp {
        dst: Gpr::Rax,
        base: Gpr::Rdi,
        idx: Gpr::R8,
        disp: DispKind::Disp8(24),
    });
    asm.push(LapInst::Adc64RI8 {
        dst: Gpr::Rax,
        imm8: 0,
    });
    asm.push(LapInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::R8,
        imm8: 32,
    }));
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::R9,
    }));
    asm.jcc(CondCode::Ult, loop32);

    // Segment 1: 8B tail loop + 2B tail loop
    asm.bind_label(loop8_check);
    asm.push(LapInst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: Gpr::Rsi,
    }));
    asm.push(LapInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Band,
        dst: Gpr::R9,
        imm8: -8,
    }));
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::R9,
    }));
    asm.jcc(CondCode::Uge, loop2_check);

    asm.bind_label(loop8);
    asm.push(LapInst::Add64FromMemIdxDisp {
        dst: Gpr::Rax,
        base: Gpr::Rdi,
        idx: Gpr::R8,
        disp: DispKind::Zero,
    });
    asm.push(LapInst::Adc64RI8 {
        dst: Gpr::Rax,
        imm8: 0,
    });
    asm.push(LapInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::R8,
        imm8: 8,
    }));
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::R9,
    }));
    asm.jcc(CondCode::Ult, loop8);

    asm.bind_label(loop2_check);
    asm.push(LapInst::base(RegAllocInst::MovRR {
        dst: Gpr::R9,
        src: Gpr::Rsi,
    }));
    asm.push(LapInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Band,
        dst: Gpr::R9,
        imm8: -2,
    }));
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::R9,
    }));
    asm.jcc(CondCode::Uge, tail1_check);

    asm.bind_label(loop2);
    asm.push(LapInst::base(RegAllocInst::LoadMemIdxSubCompact {
        width: SubWidth::U16,
        dst: Gpr::Rcx,
        base: Gpr::Rdi,
        idx: Gpr::R8,
    }));
    asm.push(LapInst::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::Rax,
        src: Gpr::Rcx,
    }));
    asm.push(LapInst::Adc64RI8 {
        dst: Gpr::Rax,
        imm8: 0,
    });
    asm.push(LapInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::R8,
        imm8: 2,
    }));
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::R9,
    }));
    asm.jcc(CondCode::Ult, loop2);

    // Segment 2: 1B tail + 64->32->16 fold
    asm.bind_label(tail1_check);
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::Rsi,
    }));
    asm.jcc(CondCode::Uge, fold);
    asm.push(LapInst::base(RegAllocInst::LoadMemIdxSubCompact {
        width: SubWidth::U8,
        dst: Gpr::Rcx,
        base: Gpr::Rdi,
        idx: Gpr::R8,
    }));
    asm.push(LapInst::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::Rax,
        src: Gpr::Rcx,
    }));
    asm.push(LapInst::Adc64RI8 {
        dst: Gpr::Rax,
        imm8: 0,
    });

    asm.bind_label(fold);
    asm.push(LapInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rcx,
        src: Gpr::Rax,
    }));
    asm.push(LapInst::base(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shr,
        dst: Gpr::Rcx,
        shamt: 32,
    }));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RR {
        op: AluOp::Add,
        dst: Gpr::Rax,
        src: Gpr::Rcx,
    }));
    asm.push(LapInst::Adc32RI8 {
        dst: Gpr::Rax,
        imm8: 0,
    });
    for _ in 0..2 {
        asm.push(LapInst::Superopt(SuperoptTypedInst::Mov32ZextRR {
            dst: Gpr::Rcx,
            src: Gpr::Rax,
        }));
        asm.push(LapInst::Shift32Imm8 {
            op: ShiftOp::Shr,
            dst: Gpr::Rcx,
            shamt: 16,
        });
        asm.push(LapInst::Alu32EaxImm32 {
            op: AluOp::Band,
            imm32: 0xffff,
        });
        asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RR {
            op: AluOp::Add,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        }));
    }

    // Segment 3: 16-bit byte-swap + init_sum fold + complement
    asm.push(LapInst::Superopt(SuperoptTypedInst::Mov32ZextRR {
        dst: Gpr::Rcx,
        src: Gpr::Rax,
    }));
    asm.push(LapInst::Shift32Imm8 {
        op: ShiftOp::Shr,
        dst: Gpr::Rcx,
        shamt: 8,
    });
    asm.push(LapInst::Shift32Imm8 {
        op: ShiftOp::Shl,
        dst: Gpr::Rax,
        shamt: 8,
    });
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RR {
        op: AluOp::Bor,
        dst: Gpr::Rax,
        src: Gpr::Rcx,
    }));
    asm.push(LapInst::Alu32EaxImm32 {
        op: AluOp::Band,
        imm32: 0xffff,
    });
    asm.push(LapInst::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::Rax,
        src: Gpr::Rdx,
    }));
    asm.push(LapInst::base(RegAllocInst::MovRR {
        dst: Gpr::Rcx,
        src: Gpr::Rax,
    }));
    asm.push(LapInst::base(RegAllocInst::ShiftImm8 {
        op: ShiftOp::Shr,
        dst: Gpr::Rcx,
        shamt: 16,
    }));
    asm.push(LapInst::Alu32EaxImm32 {
        op: AluOp::Band,
        imm32: 0xffff,
    });
    asm.push(LapInst::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::Rax,
        src: Gpr::Rcx,
    }));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Mov32ZextRR {
        dst: Gpr::Rcx,
        src: Gpr::Rax,
    }));
    asm.push(LapInst::Shift32Imm8 {
        op: ShiftOp::Shr,
        dst: Gpr::Rcx,
        shamt: 16,
    });
    asm.push(LapInst::Alu32EaxImm32 {
        op: AluOp::Band,
        imm32: 0xffff,
    });
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RR {
        op: AluOp::Add,
        dst: Gpr::Rax,
        src: Gpr::Rcx,
    }));
    asm.push(LapInst::Alu32EaxImm32 {
        op: AluOp::Bxor,
        imm32: 0xffff,
    });
    asm.push(LapInst::base(RegAllocInst::Ret));

    let out = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("RFC 1071 cksum LAP program must encode")
        .bytes;
    debug_assert_eq!(out.len(), 215);
    out
}

pub fn compile_ssa_to_rfc1071_cksum(
    ssa_fn: &PccMemFunction,
) -> Result<CompiledRfc1071Cksum, PccElfError> {
    validate_rfc1071_cksum_ssa(ssa_fn)?;
    let text_bytes = emit_rfc1071_cksum_text();
    let text_hex = bytes_to_hex(&text_bytes);
    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    let elf_bytes = package_pic_text_as_elf64_so(&ssa_fn.name, &text_bytes)?;
    Ok(CompiledRfc1071Cksum {
        fn_name: ssa_fn.name.clone(),
        text_bytes,
        text_hex,
        text_blake3,
        elf_bytes,
    })
}

pub fn run_emit_rfc1071_cksum_pcc(
    args: &EmitRfc1071CksumPccArgs,
) -> Result<EmitRfc1071CksumPccReceipt, PccElfError> {
    validate_carrier_fn_name(&args.fn_name)?;
    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading SSA {}: {e}", args.ssa_path.display()),
        )
    })?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let ssa_fn = parse_pcc_mem_ssa_function(&ssa_source, &args.fn_name)?;
    let compiled = compile_ssa_to_rfc1071_cksum(&ssa_fn)?;
    write_elf_output(&args.out_elf_path, &compiled.elf_bytes, "RFC 1071 cksum")?;
    Ok(EmitRfc1071CksumPccReceipt {
        status: "ok".to_string(),
        compiled: true,
        backend: "noble-native-x86_64-rfc1071-cksum-32b-carry/v1".to_string(),
        fn_name: compiled.fn_name,
        ssa_blake3,
        out_elf_path: args.out_elf_path.display().to_string(),
        text_size_bytes: compiled.text_bytes.len(),
        text_bytes_hex: compiled.text_hex,
        text_blake3: compiled.text_blake3,
    })
}

// ============================================================================
// 3. AVX-512BW Byte-Slice Equality (`X86_64MemEqSem.lean` — 134 bytes PIC)
// ============================================================================

#[derive(Clone, Debug)]
pub struct CompiledBytesEqAvx512 {
    pub fn_name: String,
    pub text_bytes: Vec<u8>,
    pub text_hex: String,
    pub text_blake3: String,
    pub elf_bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct EmitBytesEqPccArgs {
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub out_elf_path: PathBuf,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EmitBytesEqPccReceipt {
    pub status: String,
    pub compiled: bool,
    pub backend: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub out_elf_path: String,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub requires_avx512bw: bool,
}

fn match_pair_u8_loads(
    s0: &PccMemStmt,
    s1: &PccMemStmt,
    iter_var: usize,
) -> Option<(usize, usize)> {
    let extract = |s: &PccMemStmt| -> Option<(usize, usize)> {
        match s {
            PccMemStmt::BufLoadU8 {
                dst,
                base: PccMemOperand::Var(b),
                idx,
            } if *idx == PccMemOperand::Var(iter_var) => Some((*b, *dst)),
            PccMemStmt::SliceLoadU8 {
                dst,
                base: PccMemOperand::Var(b),
                len,
                idx,
            } if *len == PccMemOperand::Var(2) && *idx == PccMemOperand::Var(iter_var) => {
                Some((*b, *dst))
            }
            _ => None,
        }
    };
    let (b0, d0) = extract(s0)?;
    let (b1, d1) = extract(s1)?;
    if (b0 == 0 && b1 == 1) || (b0 == 1 && b1 == 0) {
        Some((d0, d1))
    } else {
        None
    }
}

/// Validates a Noble `.nssa` byte-slice equality kernel:
/// - Variant A (`X86_64MemEqSem.bytesEqNobleProg`): `acc = 1`, `eq(ba, bb)`, `and(acc, same)`, `ret %eq`
/// - Variant B (`kernels/bytes_eq.nssa`): `acc = 0`, `xor(ba, bb)`, `or(acc, x)`, `%eq = eq(%diff, 0)`, `ret %eq`
pub fn validate_bytes_eq_ssa(ssa_fn: &PccMemFunction) -> Result<(), PccElfError> {
    if ssa_fn.params.len() != 3
        || ssa_fn.params[0].kind != PccMemParamKind::BufU8
        || ssa_fn.params[1].kind != PccMemParamKind::BufU8
        || ssa_fn.params[2].kind != PccMemParamKind::I64
    {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "bytes-eq kernel must have signature `(buf.u8 %a, buf.u8 %b, %n: i64) -> i64`",
        ));
    }
    if ssa_fn.stmts.is_empty() || ssa_fn.stmts.len() > 2 {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "bytes-eq kernel must have a single iterate loop (with optional trailing `i64.eq %diff, 0`)",
        ));
    }
    let PccMemStmt::ForLoop {
        iter_var,
        bound,
        acc_inits,
        body,
        acc_yields,
        final_dsts,
    } = &ssa_fn.stmts[0]
    else {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "bytes-eq first statement must be `iterate %n ...`",
        ));
    };
    if *bound != PccMemOperand::Var(2)
        || acc_inits.len() != 1
        || acc_yields.len() != 1
        || final_dsts.len() != 1
        || body.len() != 4
    {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "bytes-eq loop must iterate %n with 1 accumulator and 4 body statements",
        ));
    }
    let Some((va, vb)) = match_pair_u8_loads(&body[0], &body[1], *iter_var) else {
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "bytes-eq loop must load byte %i from both %a and %b",
        ));
    };
    let (acc_var, init_op) = &acc_inits[0];
    let loop_out = final_dsts[0];

    // Variant A: acc = 1, same = eq(va, vb), next = and(acc, same), ret loop_out
    if *init_op == PccMemOperand::Imm(1) && ssa_fn.stmts.len() == 1 {
        let same_var = match &body[2] {
            PccMemStmt::Bin {
                dst,
                op: PccMemBinOp::Eq,
                lhs,
                rhs,
            } if (*lhs == PccMemOperand::Var(va) && *rhs == PccMemOperand::Var(vb))
                || (*lhs == PccMemOperand::Var(vb) && *rhs == PccMemOperand::Var(va)) =>
            {
                *dst
            }
            _ => {
                return Err(PccElfError::new(
                    "E_KERNEL_UNSUPPORTED_SSA",
                    "bytes-eq (AND variant) loop[2] must be `i64.eq %ba, %bb`",
                ));
            }
        };
        let next_ok = matches!(
            &body[3],
            PccMemStmt::Bin {
                dst,
                op: PccMemBinOp::And,
                lhs,
                rhs,
            } if ((*lhs == PccMemOperand::Var(*acc_var) && *rhs == PccMemOperand::Var(same_var))
                || (*rhs == PccMemOperand::Var(*acc_var) && *lhs == PccMemOperand::Var(same_var)))
                && acc_yields[0] == PccMemOperand::Var(*dst)
        );
        if next_ok && ssa_fn.ret == PccMemOperand::Var(loop_out) {
            return Ok(());
        }
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "bytes-eq (AND variant) must accumulate `i64.and %acc, %same` and return the accumulator",
        ));
    }

    // Variant B: acc = 0, x = xor(va, vb), next = or(acc, x), eq = i64.eq(loop_out, 0), ret eq
    if *init_op == PccMemOperand::Imm(0) && ssa_fn.stmts.len() == 2 {
        let xor_var = match &body[2] {
            PccMemStmt::Bin {
                dst,
                op: PccMemBinOp::Xor,
                lhs,
                rhs,
            } if (*lhs == PccMemOperand::Var(va) && *rhs == PccMemOperand::Var(vb))
                || (*lhs == PccMemOperand::Var(vb) && *rhs == PccMemOperand::Var(va)) =>
            {
                *dst
            }
            _ => {
                return Err(PccElfError::new(
                    "E_KERNEL_UNSUPPORTED_SSA",
                    "bytes-eq (XOR/OR variant) loop[2] must be `i64.xor %va, %vb`",
                ));
            }
        };
        let next_ok = matches!(
            &body[3],
            PccMemStmt::Bin {
                dst,
                op: PccMemBinOp::Or,
                lhs,
                rhs,
            } if ((*lhs == PccMemOperand::Var(*acc_var) && *rhs == PccMemOperand::Var(xor_var))
                || (*rhs == PccMemOperand::Var(*acc_var) && *lhs == PccMemOperand::Var(xor_var)))
                && acc_yields[0] == PccMemOperand::Var(*dst)
        );
        let eq_ret_ok = matches!(
            &ssa_fn.stmts[1],
            PccMemStmt::Bin {
                dst,
                op: PccMemBinOp::Eq,
                lhs,
                rhs,
            } if ((*lhs == PccMemOperand::Var(loop_out) && *rhs == PccMemOperand::Imm(0))
                || (*rhs == PccMemOperand::Var(loop_out) && *lhs == PccMemOperand::Imm(0)))
                && ssa_fn.ret == PccMemOperand::Var(*dst)
        );
        if next_ok && eq_ret_ok {
            return Ok(());
        }
        return Err(PccElfError::new(
            "E_KERNEL_UNSUPPORTED_SSA",
            "bytes-eq (XOR/OR variant) must accumulate `i64.or %acc, %x` and return `i64.eq %diff, 0`",
        ));
    }

    Err(PccElfError::new(
        "E_KERNEL_UNSUPPORTED_SSA",
        "bytes-eq kernel does not match proved AND-of-eq or OR-of-xor equality patterns",
    ))
}

/// Emits the exact 134-byte standalone PIC AVX-512BW byte-slice equality `.text` matching
/// `X86_64MemEqSem.bytesEqAvx512Bytes` byte-for-byte via LAP typed instructions.
pub fn emit_bytes_eq_avx512_text() -> Vec<u8> {
    let mut asm = TypedAsmProgram::<LapInst>::new();
    let loop64 = asm.new_label();
    let tail = asm.new_label();
    let ret_true_vzeroupper = asm.new_label();
    let ret_true = asm.new_label();
    let ret_false = asm.new_label();

    asm.push(LapInst::base(RegAllocInst::TestSelf(Gpr::Rdx)));
    asm.jcc(CondCode::Sle, ret_true);
    asm.push(LapInst::base(RegAllocInst::XorSelf32 { dst: Gpr::R8 }));
    asm.push(LapInst::base(RegAllocInst::MovRR {
        dst: Gpr::R10,
        src: Gpr::Rdx,
    }));
    asm.push(LapInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Band,
        dst: Gpr::R10,
        imm8: -64,
    }));
    asm.jcc(CondCode::Eq, tail);

    asm.bind_label(loop64);
    asm.push(LapInst::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm0,
        base: Gpr::Rdi,
        idx: Gpr::R8,
        mask: None,
    });
    asm.push(LapInst::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm1,
        base: Gpr::Rsi,
        idx: Gpr::R8,
        mask: None,
    });
    asm.push(LapInst::VpcmpeqbZmm {
        dst: Opmask::K1,
        src1: Zmm::Zmm0,
        src2: Zmm::Zmm1,
        mask: None,
    });
    asm.push(LapInst::KmovqToGpr {
        dst: Gpr::R9,
        src: Opmask::K1,
    });
    asm.push(LapInst::base(RegAllocInst::CmpRI8 {
        lhs: Gpr::R9,
        imm8: -1,
    }));
    asm.jcc(CondCode::Ne, ret_false);
    asm.push(LapInst::base(RegAllocInst::AluRI8 {
        op: AluOp::Add,
        dst: Gpr::R8,
        imm8: 64,
    }));
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R8,
        rhs: Gpr::R10,
    }));
    asm.jcc(CondCode::Ult, loop64);

    asm.bind_label(tail);
    asm.push(LapInst::base(RegAllocInst::MovRR {
        dst: Gpr::R10,
        src: Gpr::Rdx,
    }));
    asm.push(LapInst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::R10,
        src: Gpr::R8,
    }));
    asm.jcc(CondCode::Eq, ret_true_vzeroupper);
    asm.push(LapInst::base(RegAllocInst::MovImm32S {
        dst: Gpr::R9,
        imm: -1,
    }));
    asm.push(LapInst::base(RegAllocInst::MovImm32Z {
        dst: Gpr::Rcx,
        imm: 64,
    }));
    asm.push(LapInst::base(RegAllocInst::AluRR {
        op: AluOp::Sub,
        dst: Gpr::Rcx,
        src: Gpr::R10,
    }));
    asm.push(LapInst::base(RegAllocInst::ShiftCl {
        op: ShiftOp::Shr,
        dst: Gpr::R9,
    }));
    asm.push(LapInst::KmovqFromGpr {
        dst: Opmask::K2,
        src: Gpr::R9,
    });
    asm.push(LapInst::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm0,
        base: Gpr::Rdi,
        idx: Gpr::R8,
        mask: Some((Opmask::K2, true)),
    });
    asm.push(LapInst::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm1,
        base: Gpr::Rsi,
        idx: Gpr::R8,
        mask: Some((Opmask::K2, true)),
    });
    asm.push(LapInst::VpcmpeqbZmm {
        dst: Opmask::K1,
        src1: Zmm::Zmm0,
        src2: Zmm::Zmm1,
        mask: None,
    });
    asm.push(LapInst::KmovqToGpr {
        dst: Gpr::R9,
        src: Opmask::K1,
    });
    asm.push(LapInst::base(RegAllocInst::CmpRI8 {
        lhs: Gpr::R9,
        imm8: -1,
    }));
    asm.jcc(CondCode::Ne, ret_false);

    asm.bind_label(ret_true_vzeroupper);
    asm.push(LapInst::Superopt(SuperoptTypedInst::Vzeroupper));
    asm.bind_label(ret_true);
    asm.push(LapInst::base(RegAllocInst::MovImm32Z {
        dst: Gpr::Rax,
        imm: 1,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_false);
    asm.push(LapInst::Superopt(SuperoptTypedInst::Vzeroupper));
    asm.push(LapInst::base(RegAllocInst::XorSelf32 { dst: Gpr::Rax }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    let out = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("bytes_eq AVX-512BW LAP program must encode")
        .bytes;
    debug_assert_eq!(out.len(), 134);
    out
}

pub fn compile_ssa_to_bytes_eq_avx512(
    ssa_fn: &PccMemFunction,
) -> Result<CompiledBytesEqAvx512, PccElfError> {
    validate_bytes_eq_ssa(ssa_fn)?;
    let text_bytes = emit_bytes_eq_avx512_text();
    let text_hex = bytes_to_hex(&text_bytes);
    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    let elf_bytes = package_pic_text_as_elf64_so(&ssa_fn.name, &text_bytes)?;
    Ok(CompiledBytesEqAvx512 {
        fn_name: ssa_fn.name.clone(),
        text_bytes,
        text_hex,
        text_blake3,
        elf_bytes,
    })
}

pub fn run_emit_bytes_eq_pcc(
    args: &EmitBytesEqPccArgs,
) -> Result<EmitBytesEqPccReceipt, PccElfError> {
    validate_carrier_fn_name(&args.fn_name)?;
    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading SSA {}: {e}", args.ssa_path.display()),
        )
    })?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let ssa_fn = parse_pcc_mem_ssa_function(&ssa_source, &args.fn_name)?;
    let compiled = compile_ssa_to_bytes_eq_avx512(&ssa_fn)?;
    write_elf_output(&args.out_elf_path, &compiled.elf_bytes, "bytes-eq AVX-512BW")?;
    Ok(EmitBytesEqPccReceipt {
        status: "ok".to_string(),
        compiled: true,
        backend: "noble-native-avx512bw-bytes-eq/v1".to_string(),
        fn_name: compiled.fn_name,
        ssa_blake3,
        out_elf_path: args.out_elf_path.display().to_string(),
        text_size_bytes: compiled.text_bytes.len(),
        text_bytes_hex: compiled.text_hex,
        text_blake3: compiled.text_blake3,
        requires_avx512bw: true,
    })
}

fn write_elf_output(out_path: &PathBuf, elf_bytes: &[u8], label: &str) -> Result<(), PccElfError> {
    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                PccElfError::new(
                    "E_PCC_IO",
                    format!("failed creating output dir {}: {e}", parent.display()),
                )
            })?;
        }
    }
    fs::write(out_path, elf_bytes).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed writing compiled {label} ELF {}: {e}", out_path.display()),
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc::pcc_elf::extract_elf_symbol_text;

    /// Exact 47 bytes from `X86_64Fnv1aSem.fnv1aHashU8Bytes` (`verification/gpu-lower/proofs/X86_64Fnv1aSem.lean`).
    const EXPECTED_FNV1A_BYTES: [u8; 47] = [
        0x48, 0xB8, 0x25, 0x23, 0x22, 0x84, 0xE4, 0x9C, 0xF2, 0xCB,
        0x48, 0x85, 0xF6,
        0x7E, 0x1F,
        0x49, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
        0x31, 0xC9,
        0x0F, 0xB6, 0x14, 0x0F,
        0x48, 0x31, 0xD0,
        0x49, 0x0F, 0xAF, 0xC0,
        0x48, 0xFF, 0xC1,
        0x48, 0x39, 0xF1,
        0x72, 0xED,
        0xC3,
    ];

    /// Exact 215 bytes from `X86_64CksumSem.rfc1071CksumBytes`.
    const EXPECTED_RFC1071_CKSUM_BYTES: [u8; 215] = [
        0x31, 0xC0, 0x45, 0x31, 0xC0, 0x49, 0x89, 0xF1, 0x49, 0x83, 0xE1, 0xE0, 0x4D, 0x39, 0xC8,
        0x73, 0x20, 0x4A, 0x03, 0x04, 0x07, 0x4A, 0x13, 0x44, 0x07, 0x08, 0x4A, 0x13, 0x44, 0x07,
        0x10, 0x4A, 0x13, 0x44, 0x07, 0x18, 0x48, 0x83, 0xD0, 0x00, 0x49, 0x83, 0xC0, 0x20, 0x4D,
        0x39, 0xC8, 0x72, 0xE0, 0x49, 0x89, 0xF1, 0x49, 0x83, 0xE1, 0xF8, 0x4D, 0x39, 0xC8, 0x73,
        0x11, 0x4A, 0x03, 0x04, 0x07, 0x48, 0x83, 0xD0, 0x00, 0x49, 0x83, 0xC0, 0x08, 0x4D, 0x39,
        0xC8, 0x72, 0xEF, 0x49, 0x89, 0xF1, 0x49, 0x83, 0xE1, 0xFE, 0x4D, 0x39, 0xC8, 0x73, 0x15,
        0x42, 0x0F, 0xB7, 0x0C, 0x07, 0x48, 0x01, 0xC8, 0x48, 0x83, 0xD0, 0x00, 0x49, 0x83, 0xC0,
        0x02, 0x4D, 0x39, 0xC8, 0x72, 0xEB, 0x49, 0x39, 0xF0, 0x73, 0x0C, 0x42, 0x0F, 0xB6, 0x0C,
        0x07, 0x48, 0x01, 0xC8, 0x48, 0x83, 0xD0, 0x00, 0x48, 0x89, 0xC1, 0x48, 0xC1, 0xE9, 0x20,
        0x01, 0xC8, 0x83, 0xD0, 0x00, 0x89, 0xC1, 0xC1, 0xE9, 0x10, 0x25, 0xFF, 0xFF, 0x00, 0x00,
        0x01, 0xC8, 0x89, 0xC1, 0xC1, 0xE9, 0x10, 0x25, 0xFF, 0xFF, 0x00, 0x00, 0x01, 0xC8, 0x89,
        0xC1, 0xC1, 0xE9, 0x08, 0xC1, 0xE0, 0x08, 0x09, 0xC8, 0x25, 0xFF, 0xFF, 0x00, 0x00, 0x48,
        0x01, 0xD0, 0x48, 0x89, 0xC1, 0x48, 0xC1, 0xE9, 0x10, 0x25, 0xFF, 0xFF, 0x00, 0x00, 0x48,
        0x01, 0xC8, 0x89, 0xC1, 0xC1, 0xE9, 0x10, 0x25, 0xFF, 0xFF, 0x00, 0x00, 0x01, 0xC8, 0x35,
        0xFF, 0xFF, 0x00, 0x00, 0xC3,
    ];

    /// Exact 134 bytes from `X86_64MemEqSem.bytesEqAvx512Bytes`.
    const EXPECTED_BYTES_EQ_AVX512_BYTES: [u8; 134] = [
        0x48, 0x85, 0xD2, 0x7E, 0x75, 0x45, 0x31, 0xC0, 0x49, 0x89, 0xD2, 0x49, 0x83, 0xE2, 0xC0,
        0x74, 0x28, 0x62, 0xB1, 0x7F, 0x48, 0x6F, 0x04, 0x07, 0x62, 0xB1, 0x7F, 0x48, 0x6F, 0x0C,
        0x06, 0x62, 0xF1, 0x7D, 0x48, 0x74, 0xC9, 0xC4, 0x61, 0xFB, 0x93, 0xC9, 0x49, 0x83, 0xF9,
        0xFF, 0x75, 0x50, 0x49, 0x83, 0xC0, 0x40, 0x4D, 0x39, 0xD0, 0x72, 0xD8, 0x49, 0x89, 0xD2,
        0x4D, 0x29, 0xC2, 0x74, 0x36, 0x49, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF, 0xB9, 0x40, 0x00,
        0x00, 0x00, 0x4C, 0x29, 0xD1, 0x49, 0xD3, 0xE9, 0xC4, 0xC1, 0xFB, 0x92, 0xD1, 0x62, 0xB1,
        0x7F, 0xCA, 0x6F, 0x04, 0x07, 0x62, 0xB1, 0x7F, 0xCA, 0x6F, 0x0C, 0x06, 0x62, 0xF1, 0x7D,
        0x48, 0x74, 0xC9, 0xC4, 0x61, 0xFB, 0x93, 0xC9, 0x49, 0x83, 0xF9, 0xFF, 0x75, 0x09, 0xC5,
        0xF8, 0x77, 0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3, 0xC5, 0xF8, 0x77, 0x31, 0xC0, 0xC3,
    ];

    #[test]
    fn emit_fnv1a_pcc_matches_proved_47_bytes_and_passes_elf_extraction() {
        let ssa = r#"
fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {
  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {
    %b = buf.load.u8 %input, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 0x100000001b3
    yield %m
  }
  ret %h_fin
}
"#;
        let parsed = parse_pcc_mem_ssa_function(ssa, "fnv1a_hash_u8").unwrap();
        let compiled = compile_ssa_to_fnv1a(&parsed).unwrap();
        assert_eq!(compiled.text_bytes.len(), 47);
        assert_eq!(compiled.text_bytes.as_slice(), &EXPECTED_FNV1A_BYTES);
        let extracted = extract_elf_symbol_text(&compiled.elf_bytes, "fnv1a_hash_u8").unwrap();
        assert_eq!(extracted.bytes.as_slice(), &EXPECTED_FNV1A_BYTES);
        assert_eq!(extracted.blake3, compiled.text_blake3);
    }

    #[test]
    fn emit_fnv1a_pcc_supports_slice_variant_and_cli_roundtrip() {
        let ssa = r#"
fn fnv1a_hash_u8_slice(buf.u8 %input, %n: i64) -> i64 {
  %in_s = slice.view.u8 %input, 0, %n
  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {
    %b = slice.load.u8 %in_s, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 0x100000001b3
    yield %m
  }
  ret %h_fin
}
"#;
        let tmp = std::env::temp_dir().join(format!("noble-emit-fnv1a-{}", std::process::id()));
        fs::create_dir_all(&tmp).unwrap();
        let ssa_path = tmp.join("fnv1a.nssa");
        let elf_path = tmp.join("fnv1a.pcc.so");
        fs::write(&ssa_path, ssa).unwrap();
        let receipt = run_emit_fnv1a_pcc(&EmitFnv1aPccArgs {
            ssa_path,
            fn_name: "fnv1a_hash_u8_slice".to_string(),
            out_elf_path: elf_path.clone(),
        })
        .unwrap();
        assert_eq!(receipt.text_size_bytes, 47);
        assert_eq!(receipt.offset_basis_hex, "0xcbf29ce484222325");
        assert_eq!(receipt.prime_hex, "0x00000100000001b3");
        let elf_bytes = fs::read(&elf_path).unwrap();
        let extracted = extract_elf_symbol_text(&elf_bytes, "fnv1a_hash_u8_slice").unwrap();
        assert_eq!(extracted.bytes.as_slice(), &EXPECTED_FNV1A_BYTES);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn emit_rfc1071_cksum_pcc_matches_proved_215_bytes_both_variants() {
        let lean_ssa = r#"
fn rfc1071_cksum_u8(buf.u8 %data, %n : i64, %init_sum : i64) -> i64 {
  %raw = iterate %n (%i, %acc = %init_sum) {
    %b = buf.load.u8 %data, %i
    %is_odd = i64.and %i, 1
    %term = if %is_odd {
      yield %b
    } else {
      %b_hi = i64.shl %b, 8
      yield %b_hi
    }
    %acc1 = i64.add %acc, %term
    yield %acc1
  }
  %lo1 = i64.and %raw, 65535
  %hi1 = i64.shr %raw, 16
  %f1 = i64.add %lo1, %hi1
  %lo2 = i64.and %f1, 65535
  %hi2 = i64.shr %f1, 16
  %f2 = i64.add %lo2, %hi2
  %lo3 = i64.and %f2, 65535
  %hi3 = i64.shr %f2, 16
  %f3 = i64.add %lo3, %hi3
  %res = i64.xor %f3, 65535
  ret %res
}
"#;
        let kernel_ssa = r#"
fn rfc1071_cksum_u8(buf.u8 %data, %n: i64, %init_sum: i64) -> i64 {
  %raw = iterate %n (%i, %acc = %init_sum) {
    %b = buf.load.u8 %data, %i
    %is_odd = i64.and %i, 1
    %contrib = if %is_odd {
      yield %b
    } else {
      %hi = i64.shl %b, 8
      yield %hi
    }
    %next = i64.add %acc, %contrib
    yield %next
  }
  %lo1 = i64.and %raw, 0xffff
  %hi1 = i64.shr %raw, 16
  %s1 = i64.add %lo1, %hi1
  %lo2 = i64.and %s1, 0xffff
  %hi2 = i64.shr %s1, 16
  %s2 = i64.add %lo2, %hi2
  %lo3 = i64.and %s2, 0xffff
  %hi3 = i64.shr %s2, 16
  %s3 = i64.add %lo3, %hi3
  %inv = i64.xor %s3, 0xffff
  %res = i64.and %inv, 0xffff
  ret %res
}
"#;
        for src in [lean_ssa, kernel_ssa] {
            let parsed = parse_pcc_mem_ssa_function(src, "rfc1071_cksum_u8").unwrap();
            let compiled = compile_ssa_to_rfc1071_cksum(&parsed).unwrap();
            assert_eq!(compiled.text_bytes.len(), 215);
            assert_eq!(compiled.text_bytes.as_slice(), &EXPECTED_RFC1071_CKSUM_BYTES);
            let extracted =
                extract_elf_symbol_text(&compiled.elf_bytes, "rfc1071_cksum_u8").unwrap();
            assert_eq!(extracted.bytes.as_slice(), &EXPECTED_RFC1071_CKSUM_BYTES);
            assert_eq!(extracted.blake3, compiled.text_blake3);
        }
    }

    #[test]
    fn emit_bytes_eq_pcc_matches_proved_134_bytes_both_variants() {
        let lean_ssa = r#"
fn noble_bytes_eq_avx512(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {
  %eq = iterate %n (%i, %acc = 1) {
    %ba = buf.load.u8 %a, %i
    %bb = buf.load.u8 %b, %i
    %same = i64.eq %ba, %bb
    %next = i64.and %acc, %same
    yield %next
  }
  ret %eq
}
"#;
        let kernel_ssa = r#"
fn bytes_eq(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {
  %diff = iterate %n (%i, %acc = 0) {
    %va = buf.load.u8 %a, %i
    %vb = buf.load.u8 %b, %i
    %x = i64.xor %va, %vb
    %next = i64.or %acc, %x
    yield %next
  }
  %eq = i64.eq %diff, 0
  ret %eq
}
"#;
        for (src, fn_name) in [
            (lean_ssa, "noble_bytes_eq_avx512"),
            (kernel_ssa, "bytes_eq"),
        ] {
            let parsed = parse_pcc_mem_ssa_function(src, fn_name).unwrap();
            let compiled = compile_ssa_to_bytes_eq_avx512(&parsed).unwrap();
            assert_eq!(compiled.text_bytes.len(), 134);
            assert_eq!(compiled.text_bytes.as_slice(), &EXPECTED_BYTES_EQ_AVX512_BYTES);
            let extracted = extract_elf_symbol_text(&compiled.elf_bytes, fn_name).unwrap();
            assert_eq!(extracted.bytes.as_slice(), &EXPECTED_BYTES_EQ_AVX512_BYTES);
            assert_eq!(extracted.blake3, compiled.text_blake3);
        }
    }

    #[test]
    fn emit_kernels_reject_malformed_ssa_fail_closed() {
        let bad_ssa = r#"
fn not_a_kernel(buf.u8 %a, %n: i64) -> i64 {
  %r = i64.add %n, 1
  ret %r
}
"#;
        let parsed = parse_pcc_mem_ssa_function(bad_ssa, "not_a_kernel").unwrap();
        assert_eq!(
            compile_ssa_to_fnv1a(&parsed).unwrap_err().code,
            "E_KERNEL_UNSUPPORTED_SSA"
        );
        assert_eq!(
            compile_ssa_to_rfc1071_cksum(&parsed).unwrap_err().code,
            "E_KERNEL_UNSUPPORTED_SSA"
        );
        assert_eq!(
            compile_ssa_to_bytes_eq_avx512(&parsed).unwrap_err().code,
            "E_KERNEL_UNSUPPORTED_SSA"
        );
    }
}
