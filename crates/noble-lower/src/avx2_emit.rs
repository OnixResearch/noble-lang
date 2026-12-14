#![forbid(unsafe_code)]
//! GPU-HW-50B: Noble Native AVX2 Byte-Class Compiler Backend (`avx2_emit.rs`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, zero external deps) backend that:
//! 1. Accepts ANY parsed Noble SSA counted byte-class scanner function (`PccMemFunction` —
//!    both equality-tree SSA and AI bitmask-shift SSA!).
//! 2. Evaluates its pure loop-body byte predicate across all 256 `u8` values under exact
//!    `NobleMemSem` 64-bit two's-complement semantics (failing closed if any matched byte `>= 64`
//!    or if the function is not a pure 0/1 byte-class counter).
//! 3. Automatically synthesizes the exact 2-nibble `vpshufb` lookup tables (`lo_tbl[16]`,
//!    `hi_tbl[4]`, and 64-bit `scalar_mask`) and exhaustively self-verifies them on all 256 bytes.
//! 4. Emits the exact 231-byte standalone PIC x86_64 AVX2 `.text` machine code (matching
//!    `X86_64Avx2Sem.lean`'s verified template byte offsets) and packages it into a standalone
//!    `-nostdlib` ELF64 `ET_DYN` shared object passing 100% of `pcc_elf::extract_elf_symbol_text`
//!    loader-view hardening checks — ready for `prove-mem-btv --proof-mode avx2-unbounded` and
//!    zero-trust `verify-mem-pcc --proof-mode avx2-unbounded`!

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use serde::{Deserialize, Serialize};

use crate::x86_typed::{
    AluOp, Avx2TypedInst, BranchRelaxPolicy, CondCode, DispKind, Gpr, MemWidth, Opmask,
    RegAllocInst, ShiftOp, SubWidth, SuperoptTypedInst, TypedAsmProgram, Xmm, Ymm, Zmm,
};
use noble_pcc::pcc_elf::{
    bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, validate_carrier_fn_name, PccElfError,
};
use noble_ssa::pcc_ssa::{
    parse_pcc_mem_ssa_function, PccMemBinOp, PccMemFunction, PccMemOperand, PccMemParamKind,
    PccMemStmt,
};

/// Exact length of the standalone PIC x86_64 AVX2 nibble-LUT + scalar-tail template.
pub const AVX2_NIBBLE_LUT_TEMPLATE_LEN: usize = 231;

/// Exact byte offsets of the 4 parameterized immediates inside the 231-byte AVX2 template.
/// Matches `X86_64Avx2Sem.k1Avx2Bytes` / `extractAvx2NibbleLutParams` byte-for-byte.
pub const OFFSET_LO_TBL_LO64: usize = 0x28;
pub const OFFSET_LO_TBL_HI64: usize = 0x37;
pub const OFFSET_HI_TBL_U32: usize = 0x4F;
pub const OFFSET_SCALAR_MASK_U64: usize = 0xB7;

/// Synthesized 2-nibble `vpshufb` lookup tables + 64-bit scalar tail mask for a byte-class scanner.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct Avx2NibbleLutSpec {
    pub matched_bytes: Vec<u8>,
    pub lo_tbl: [u8; 16],
    pub hi_tbl: [u8; 4],
    pub lo_tbl_lo64: u64,
    pub lo_tbl_hi64: u64,
    pub hi_tbl_u32: u32,
    pub scalar_mask: u64,
}

/// Complete compiled AVX2 artifact produced from a Noble SSA counted byte-class scanner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledAvx2Scanner {
    pub fn_name: String,
    pub lut: Avx2NibbleLutSpec,
    pub text_bytes: Vec<u8>,
    pub text_hex: String,
    pub text_blake3: String,
    pub elf_bytes: Vec<u8>,
}

/// CLI arguments for `emit-avx2-pcc`.
#[derive(Clone, Debug)]
pub struct EmitAvx2PccArgs {
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub out_elf_path: PathBuf,
}

/// JSON receipt returned by `emit-avx2-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EmitAvx2PccReceipt {
    pub status: String,
    pub compiled: bool,
    pub backend: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub out_elf_path: String,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub requires_avx2_popcnt: bool,
    pub matched_bytes: Vec<u8>,
    pub lo_tbl_lo64_hex: String,
    pub lo_tbl_hi64_hex: String,
    pub hi_tbl_u32_hex: String,
    pub scalar_mask_hex: String,
}

// ============================================================================
// Pure `NobleMemSem` Byte-Predicate Evaluation Across All 256 `u8` Inputs
// ============================================================================

fn eval_mem_binop_u64(op: PccMemBinOp, a: u64, b: u64) -> u64 {
    match op {
        PccMemBinOp::Add => a.wrapping_add(b),
        PccMemBinOp::Sub => a.wrapping_sub(b),
        PccMemBinOp::Mul => a.wrapping_mul(b),
        PccMemBinOp::Xor => a ^ b,
        PccMemBinOp::And => a & b,
        PccMemBinOp::Or => a | b,
        PccMemBinOp::Shl => a.wrapping_shl((b & 63) as u32),
        PccMemBinOp::Shr => a.wrapping_shr((b & 63) as u32),
        PccMemBinOp::Lt => u64::from((a as i64) < (b as i64)),
        PccMemBinOp::Eq => u64::from(a == b),
        PccMemBinOp::Ne => u64::from(a != b),
        PccMemBinOp::Le => u64::from((a as i64) <= (b as i64)),
        PccMemBinOp::Gt => u64::from((a as i64) > (b as i64)),
        PccMemBinOp::Ge => u64::from((a as i64) >= (b as i64)),
    }
}

fn eval_pure_operand(
    op: &PccMemOperand,
    env: &BTreeMap<usize, u64>,
    forbidden_vars: &[usize],
) -> Result<u64, PccElfError> {
    match op {
        PccMemOperand::Imm(v) => Ok(*v as u64),
        PccMemOperand::Var(id) => {
            if forbidden_vars.contains(id) {
                return Err(PccElfError::new(
                    "E_AVX2_UNSUPPORTED_SSA",
                    format!(
                        "byte-class predicate may not depend on loop index/bound/accumulator/buffer var %{id}"
                    ),
                ));
            }
            env.get(id).copied().ok_or_else(|| {
                PccElfError::new(
                    "E_AVX2_UNSUPPORTED_SSA",
                    format!("unbound SSA variable %{id} in byte-class predicate"),
                )
            })
        }
    }
}

fn eval_pure_stmts(
    stmts: &[PccMemStmt],
    env: &mut BTreeMap<usize, u64>,
    forbidden_vars: &[usize],
) -> Result<(), PccElfError> {
    for stmt in stmts {
        match stmt {
            PccMemStmt::Bin { dst, op, lhs, rhs } => {
                let a = eval_pure_operand(lhs, env, forbidden_vars)?;
                let b = eval_pure_operand(rhs, env, forbidden_vars)?;
                env.insert(*dst, eval_mem_binop_u64(*op, a, b));
            }
            PccMemStmt::Neg { dst, arg } => {
                let a = eval_pure_operand(arg, env, forbidden_vars)?;
                env.insert(*dst, 0u64.wrapping_sub(a));
            }
            PccMemStmt::Ite {
                dst,
                cond,
                then_stmts,
                then_yield,
                else_stmts,
                else_yield,
            } => {
                let c = eval_pure_operand(cond, env, forbidden_vars)?;
                let mut branch_env = env.clone();
                let val = if c != 0 {
                    eval_pure_stmts(then_stmts, &mut branch_env, forbidden_vars)?;
                    eval_pure_operand(then_yield, &branch_env, forbidden_vars)?
                } else {
                    eval_pure_stmts(else_stmts, &mut branch_env, forbidden_vars)?;
                    eval_pure_operand(else_yield, &branch_env, forbidden_vars)?
                };
                env.insert(*dst, val);
            }
            _ => {
                return Err(PccElfError::new(
                    "E_AVX2_UNSUPPORTED_SSA",
                    "unexpected memory or nested loop statement inside byte-class predicate",
                ));
            }
        }
    }
    Ok(())
}

/// Evaluates a parsed Noble SSA counted byte-class scanner across all 256 `u8` inputs, returning
/// the exact sorted list of matching bytes `b ∈ 0..=255` (full `u8`, no `< 64` cap!).
pub fn extract_byte_class_full_u8_from_ssa(
    ssa_fn: &PccMemFunction,
) -> Result<Vec<u8>, PccElfError> {
    extract_byte_class_from_ssa_with_cap(ssa_fn, 256)
}

/// Evaluates a parsed Noble SSA counted byte-class scanner across all 256 `u8` inputs, returning
/// the exact sorted list of matching bytes `b ∈ 0..64` (failing closed on unsupported SSA shapes
/// or matched bytes `>= 64`).
pub fn extract_byte_class_from_ssa(ssa_fn: &PccMemFunction) -> Result<Vec<u8>, PccElfError> {
    extract_byte_class_from_ssa_with_cap(ssa_fn, 64)
}

fn extract_byte_class_from_ssa_with_cap(
    ssa_fn: &PccMemFunction,
    exclusive_byte_cap: u16,
) -> Result<Vec<u8>, PccElfError> {
    if ssa_fn.params.len() != 3 {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            format!(
                "AVX2 byte-class emitter expects 3 params (buf.u8, buf, i64), got {}",
                ssa_fn.params.len()
            ),
        ));
    }
    if ssa_fn.params[0].kind != PccMemParamKind::BufU8
        || ssa_fn.params[1].kind != PccMemParamKind::BufWord64
        || ssa_fn.params[2].kind != PccMemParamKind::I64
    {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            "AVX2 byte-class emitter requires signature (buf.u8 %input, buf %out_stats, %n: i64) -> i64",
        ));
    }

    // Locate the single top-level ForLoop (allowing optional pure constant setup statements before it).
    let loop_idx = ssa_fn
        .stmts
        .iter()
        .position(|s| matches!(s, PccMemStmt::ForLoop { .. }))
        .ok_or_else(|| {
            PccElfError::new(
                "E_AVX2_UNSUPPORTED_SSA",
                format!("function `{}` has no top-level counted loop", ssa_fn.name),
            )
        })?;

    let pre_stmts = &ssa_fn.stmts[..loop_idx];
    let post_stmts = &ssa_fn.stmts[loop_idx + 1..];

    let PccMemStmt::ForLoop {
        iter_var,
        bound,
        acc_inits,
        body,
        acc_yields,
        final_dsts,
    } = &ssa_fn.stmts[loop_idx]
    else {
        unreachable!();
    };

    if *bound != PccMemOperand::Var(2) {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            "AVX2 byte-class scanner loop bound must be the third parameter `%n`",
        ));
    }
    if acc_inits.len() != 1 || acc_yields.len() != 1 || final_dsts.len() != 1 {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            "AVX2 byte-class scanner loop must have exactly 1 scalar accumulator",
        ));
    }
    let (acc_var, acc_init) = &acc_inits[0];
    if *acc_init != PccMemOperand::Imm(0) {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            "AVX2 byte-class scanner accumulator must be initialized to 0",
        ));
    }
    let final_cnt_var = final_dsts[0];

    // Verify post-loop epilogue is exactly `buf.store %out_stats, 0, %cnt` + `ret %cnt`.
    if post_stmts.len() != 1 {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            "AVX2 byte-class scanner epilogue must consist solely of `buf.store %out_stats, 0, %cnt`",
        ));
    }
    match &post_stmts[0] {
        PccMemStmt::BufStore { base, idx, val }
            if *base == PccMemOperand::Var(1)
                && *idx == PccMemOperand::Imm(0)
                && *val == PccMemOperand::Var(final_cnt_var) => {}
        _ => {
            return Err(PccElfError::new(
                "E_AVX2_UNSUPPORTED_SSA",
                "AVX2 byte-class scanner epilogue must store final count to `out_stats[0]`",
            ));
        }
    }
    if ssa_fn.ret != PccMemOperand::Var(final_cnt_var) {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            "AVX2 byte-class scanner must return the final loop accumulator `%cnt`",
        ));
    }

    // Verify loop body structure:
    //   first statement: `%b = buf.load.u8 %input, %i`
    //   middle statements: pure byte predicate ops (no memory, no loops, no dependence on %i/%n/%acc)
    //   last statement: `%next = i64.add %acc, %hit` (or swapped) matching `acc_yields[0]`
    if body.len() < 2 {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            "AVX2 byte-class scanner loop body must contain byte load and accumulation",
        ));
    }
    let byte_var = match &body[0] {
        PccMemStmt::BufLoadU8 { dst, base, idx }
            if *base == PccMemOperand::Var(0) && *idx == PccMemOperand::Var(*iter_var) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_AVX2_UNSUPPORTED_SSA",
                "AVX2 byte-class scanner loop body must start with `buf.load.u8 %input, %i`",
            ));
        }
    };

    let PccMemOperand::Var(yield_var) = acc_yields[0] else {
        return Err(PccElfError::new(
            "E_AVX2_UNSUPPORTED_SSA",
            "AVX2 byte-class scanner loop yield must be an SSA variable",
        ));
    };

    let pred_operand = match body.last().unwrap() {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Add,
            lhs,
            rhs,
        } if *dst == yield_var => {
            if *lhs == PccMemOperand::Var(*acc_var) {
                rhs.clone()
            } else if *rhs == PccMemOperand::Var(*acc_var) {
                lhs.clone()
            } else {
                return Err(PccElfError::new(
                    "E_AVX2_UNSUPPORTED_SSA",
                    "AVX2 byte-class scanner final loop op must add predicate result to `%acc`",
                ));
            }
        }
        _ => {
            return Err(PccElfError::new(
                "E_AVX2_UNSUPPORTED_SSA",
                "AVX2 byte-class scanner final loop op must be `%next = i64.add %acc, %hit`",
            ));
        }
    };

    let pred_stmts = &body[1..body.len() - 1];
    let forbidden_vars = [0usize, 1usize, 2usize, *iter_var, *acc_var];

    // Evaluate optional pre-loop pure constants once.
    let mut base_env: BTreeMap<usize, u64> = BTreeMap::new();
    eval_pure_stmts(pre_stmts, &mut base_env, &forbidden_vars)?;

    // Exhaustively evaluate the SSA byte predicate over all 256 byte values `0u8..=255u8`.
    let mut matched = Vec::new();
    for b in 0u8..=255u8 {
        let mut env = base_env.clone();
        env.insert(byte_var, u64::from(b));
        eval_pure_stmts(pred_stmts, &mut env, &forbidden_vars)?;
        let hit = eval_pure_operand(&pred_operand, &env, &forbidden_vars)?;
        match hit {
            0 => {}
            1 => {
                if u16::from(b) >= exclusive_byte_cap {
                    return Err(PccElfError::new(
                        "E_AVX2_BYTE_CLASS_RANGE",
                        format!(
                            "matched byte 0x{b:02x} ({b}) >= {exclusive_byte_cap} is outside the 64-bit scalar tail mask range [0..63]"
                        ),
                    ));
                }
                matched.push(b);
            }
            other => {
                return Err(PccElfError::new(
                    "E_AVX2_UNSUPPORTED_SSA",
                    format!(
                        "byte predicate evaluated to non-boolean value {other} on input byte 0x{b:02x} (expected 0 or 1)"
                    ),
                ));
            }
        }
    }

    Ok(matched)
}

// ============================================================================
// 2-Nibble `vpshufb` LUT Synthesis & Exhaustive 256-Byte Self-Verification
// ============================================================================

/// Synthesizes the exact 2-nibble `vpshufb` LUT (`lo_tbl[16]`, `hi_tbl[4]`) and 64-bit scalar
/// tail bitmask for any subset `matched_bytes ⊆ 0..64`, and exhaustively verifies on ALL 256 `u8`
/// values that both the AVX2 LUT and scalar bitmask match `matched_bytes` identically.
pub fn synthesize_avx2_nibble_lut(matched_bytes: &[u8]) -> Result<Avx2NibbleLutSpec, PccElfError> {
    let mut canonical: Vec<u8> = matched_bytes.to_vec();
    canonical.sort_unstable();
    canonical.dedup();

    for &b in &canonical {
        if b >= 64 {
            return Err(PccElfError::new(
                "E_AVX2_BYTE_CLASS_RANGE",
                format!(
                    "byte 0x{b:02x} ({b}) >= 64 cannot be represented in 64-bit scalar tail bitmask"
                ),
            ));
        }
    }

    // Assign sequential bit masks (0x01, 0x02, 0x04, 0x08) to each present high nibble `0..4`.
    // For K1 (`{10, 13, 36, 42, 43, 45, 58}` -> high nibbles `{0, 2, 3}`), this yields
    // `hi_tbl = [0x01, 0x00, 0x02, 0x04]` matching `X86_64Avx2Sem.k1Avx2Bytes` byte-for-byte!
    let mut hi_tbl = [0u8; 4];
    let mut next_bit: u8 = 0;
    for hi in 0u8..4u8 {
        if canonical.iter().any(|&b| (b >> 4) == hi) {
            hi_tbl[hi as usize] = 1u8 << next_bit;
            next_bit += 1;
        }
    }

    let mut lo_tbl = [0u8; 16];
    let mut scalar_mask: u64 = 0;
    for &b in &canonical {
        let lo = (b & 0x0F) as usize;
        let hi = (b >> 4) as usize;
        lo_tbl[lo] |= hi_tbl[hi];
        scalar_mask |= 1u64 << u32::from(b);
    }

    // Exhaustive self-verification across ALL 256 `u8` byte values (`0x00..=0xFF`).
    for b in 0u8..=255u8 {
        let expected = canonical.binary_search(&b).is_ok();
        let lo_byte = lo_tbl[(b & 0x0F) as usize];
        let hi_nib = (b >> 4) as usize;
        let hi_byte = if hi_nib < 4 { hi_tbl[hi_nib] } else { 0u8 };
        let avx2_hit = (lo_byte & hi_byte) != 0;
        let scalar_hit = b < 64 && ((scalar_mask >> u32::from(b)) & 1) != 0;
        if avx2_hit != expected || scalar_hit != expected {
            return Err(PccElfError::new(
                "E_AVX2_LUT_SYNTHESIS_FAILED",
                format!(
                    "internal LUT self-check failed on byte 0x{b:02x}: expected={expected}, avx2={avx2_hit}, scalar={scalar_hit}"
                ),
            ));
        }
    }

    let lo_tbl_lo64 = u64::from_le_bytes(lo_tbl[0..8].try_into().unwrap());
    let lo_tbl_hi64 = u64::from_le_bytes(lo_tbl[8..16].try_into().unwrap());
    let hi_tbl_u32 = u32::from_le_bytes(hi_tbl);

    Ok(Avx2NibbleLutSpec {
        matched_bytes: canonical,
        lo_tbl,
        hi_tbl,
        lo_tbl_lo64,
        lo_tbl_hi64,
        hi_tbl_u32,
        scalar_mask,
    })
}

/// Synthesized full-`u8` (`0..255`) 2-nibble `vpshufb` lookup tables (`lo_tbl[16]`, `hi_tbl[16]`)
/// and 256-bit scalar tail bitmasks (`[u64; 4]`) for an AVX-512BW byte-class scanner.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct Avx512NibbleLutSpec {
    pub matched_bytes: Vec<u8>,
    pub lo_tbl: [u8; 16],
    pub hi_tbl: [u8; 16],
    pub lo_tbl_lo64: u64,
    pub lo_tbl_hi64: u64,
    pub hi_tbl_lo64: u64,
    pub hi_tbl_hi64: u64,
    pub scalar_masks: [u64; 4],
}

/// Complete compiled AVX-512BW full-`u8` artifact produced from a Noble SSA byte-class scanner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledAvx512Scanner {
    pub fn_name: String,
    pub lut: Avx512NibbleLutSpec,
    pub text_bytes: Vec<u8>,
    pub text_hex: String,
    pub text_blake3: String,
    pub elf_bytes: Vec<u8>,
}

/// CLI arguments for `emit-avx512-pcc`.
#[derive(Clone, Debug)]
pub struct EmitAvx512PccArgs {
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub out_elf_path: PathBuf,
}

/// JSON receipt returned by `emit-avx512-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EmitAvx512PccReceipt {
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
    pub full_u8_range: bool,
    pub matched_bytes: Vec<u8>,
    pub lo_tbl_lo64_hex: String,
    pub lo_tbl_hi64_hex: String,
    pub hi_tbl_lo64_hex: String,
    pub hi_tbl_hi64_hex: String,
    pub scalar_masks_hex: [String; 4],
}

/// Synthesizes full-`u8` (`0..=255`) 2-nibble `vpshufb` LUT (`lo_tbl[16]`, `hi_tbl[16]`) and
/// 256-bit scalar tail bitmasks for ANY subset `matched_bytes ⊆ 0..=255` with at most 8 distinct
/// high nibbles, and exhaustively self-verifies on ALL 256 `u8` values!
pub fn synthesize_avx512_nibble_lut(
    matched_bytes: &[u8],
) -> Result<Avx512NibbleLutSpec, PccElfError> {
    let mut canonical: Vec<u8> = matched_bytes.to_vec();
    canonical.sort_unstable();
    canonical.dedup();

    let mut hi_tbl = [0u8; 16];
    let mut next_bit: u8 = 0;
    for hi in 0u8..16u8 {
        if canonical.iter().any(|&b| (b >> 4) == hi) {
            if next_bit >= 8 {
                return Err(PccElfError::new(
                    "E_AVX512_HIGH_NIBBLE_LIMIT",
                    "byte-class scanner spans > 8 distinct high nibbles (exceeds 8-bit 2-nibble vpshufb LUT capacity)",
                ));
            }
            hi_tbl[hi as usize] = 1u8 << next_bit;
            next_bit += 1;
        }
    }

    let mut lo_tbl = [0u8; 16];
    let mut scalar_masks = [0u64; 4];
    for &b in &canonical {
        let lo = (b & 0x0F) as usize;
        let hi = (b >> 4) as usize;
        lo_tbl[lo] |= hi_tbl[hi];
        scalar_masks[(b >> 6) as usize] |= 1u64 << u32::from(b & 63);
    }

    // Exhaustive self-verification across ALL 256 `u8` byte values (`0x00..=0xFF`).
    for b in 0u8..=255u8 {
        let expected = canonical.binary_search(&b).is_ok();
        let lo_byte = lo_tbl[(b & 0x0F) as usize];
        let hi_byte = hi_tbl[(b >> 4) as usize];
        let avx512_hit = (lo_byte & hi_byte) != 0;
        let scalar_hit = ((scalar_masks[(b >> 6) as usize] >> u32::from(b & 63)) & 1) != 0;
        if avx512_hit != expected || scalar_hit != expected {
            return Err(PccElfError::new(
                "E_AVX512_LUT_SYNTHESIS_FAILED",
                format!(
                    "internal full-u8 LUT self-check failed on byte 0x{b:02x}: expected={expected}, avx512={avx512_hit}, scalar={scalar_hit}"
                ),
            ));
        }
    }

    let lo_tbl_lo64 = u64::from_le_bytes(lo_tbl[0..8].try_into().unwrap());
    let lo_tbl_hi64 = u64::from_le_bytes(lo_tbl[8..16].try_into().unwrap());
    let hi_tbl_lo64 = u64::from_le_bytes(hi_tbl[0..8].try_into().unwrap());
    let hi_tbl_hi64 = u64::from_le_bytes(hi_tbl[8..16].try_into().unwrap());

    Ok(Avx512NibbleLutSpec {
        matched_bytes: canonical,
        lo_tbl,
        hi_tbl,
        lo_tbl_lo64,
        lo_tbl_hi64,
        hi_tbl_lo64,
        hi_tbl_hi64,
        scalar_masks,
    })
}

/// Exact length of the standalone PIC x86_64 AVX-512BW full-`u8` (`0..255`) 64B/iter template.
/// Matches `X86_64Avx2Sem.buildAvx512NibbleLutBytes` byte-for-byte (56 instructions, 0 `.rodata`,
/// fault-suppressing opmask tail `vmovdqu8 {%k2}{z}` + `vptestmb {%k2}`).
pub const AVX512_NIBBLE_LUT_TEMPLATE_LEN: usize = 283;
pub const AVX512_OFFSET_LO_TBL_LO64: usize = 24;
pub const AVX512_OFFSET_LO_TBL_HI64: usize = 39;
pub const AVX512_OFFSET_HI_TBL_LO64: usize = 65;
pub const AVX512_OFFSET_HI_TBL_HI64: usize = 80;

fn build_avx512_nibble_lut_program(lut: &Avx512NibbleLutSpec) -> TypedAsmProgram<Avx2TypedInst> {
    use AluOp as A;
    use Avx2TypedInst as I;
    use CondCode as CC;
    use DispKind as D;
    use Gpr as R;
    use MemWidth as MW;
    use Opmask as K;
    use RegAllocInst as RI;
    use ShiftOp as SH;
    use SuperoptTypedInst as SI;

    let mut asm: TypedAsmProgram<Avx2TypedInst> = TypedAsmProgram::new();
    let l_vec_loop = asm.new_label();
    let l_tail = asm.new_label();
    let l_done = asm.new_label();
    let l_store_ret = asm.new_label();

    // Entry: count = 0; if n <= 0 goto store_ret
    asm.push(I::base(RI::XorSelf32 { dst: R::Rax }));
    asm.push(I::base(RI::TestSelf(R::Rdx)));
    asm.jcc(CC::Sle, l_store_ret);

    // Broadcast nibble mask 0x0F into zmm0
    asm.push(I::base(RI::MovImm32Z {
        dst: R::Rcx,
        imm: 0x0f,
    }));
    asm.push(I::VpbroadcastbZmmFromGpr {
        dst: Zmm::Zmm0,
        src: R::Rcx,
    });

    // Load 16-byte lo_tbl into all four 128-bit lanes of zmm1
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rcx,
        imm: lut.lo_tbl_lo64,
    }));
    asm.push(I::VmovqFromGpr64 {
        dst: Xmm::Xmm1,
        src: R::Rcx,
    });
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rcx,
        imm: lut.lo_tbl_hi64,
    }));
    asm.push(I::VmovqFromGpr64 {
        dst: Xmm::Xmm2,
        src: R::Rcx,
    });
    asm.push(I::VpunpcklqdqXmm {
        dst: Xmm::Xmm1,
        src1: Xmm::Xmm1,
        src2: Xmm::Xmm2,
    });
    asm.push(I::Vshufi64x2Zmm {
        dst: Zmm::Zmm1,
        src1: Zmm::Zmm1,
        src2: Zmm::Zmm1,
        imm8: 0,
    });

    // Load 16-byte hi_tbl into all four 128-bit lanes of zmm2
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rcx,
        imm: lut.hi_tbl_lo64,
    }));
    asm.push(I::VmovqFromGpr64 {
        dst: Xmm::Xmm2,
        src: R::Rcx,
    });
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rcx,
        imm: lut.hi_tbl_hi64,
    }));
    asm.push(I::VmovqFromGpr64 {
        dst: Xmm::Xmm3,
        src: R::Rcx,
    });
    asm.push(I::VpunpcklqdqXmm {
        dst: Xmm::Xmm2,
        src1: Xmm::Xmm2,
        src2: Xmm::Xmm3,
    });
    asm.push(I::Vshufi64x2Zmm {
        dst: Zmm::Zmm2,
        src1: Zmm::Zmm2,
        src2: Zmm::Zmm2,
        imm8: 0,
    });

    // r8 = 0; rcx = n & -64; if rcx == 0 goto tail
    asm.push(I::base(RI::XorSelf32 { dst: R::R8 }));
    asm.push(I::base(RI::MovRR {
        dst: R::Rcx,
        src: R::Rdx,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Band,
        dst: R::Rcx,
        imm8: -64,
    }));
    asm.jcc(CC::Eq, l_tail);
    asm.push(I::Nop8);
    asm.push(I::Nop4);

    // 64B/iter AVX-512BW main loop
    asm.bind_label(l_vec_loop);
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm4,
        base: R::Rdi,
        idx: R::R8,
        mask: None,
    });
    asm.push(I::VpsrlwZmmImm8 {
        dst: Zmm::Zmm5,
        src: Zmm::Zmm4,
        imm8: 4,
    });
    asm.push(I::VpandqZmm {
        dst: Zmm::Zmm4,
        src1: Zmm::Zmm4,
        src2: Zmm::Zmm0,
    });
    asm.push(I::VpshufbZmm {
        dst: Zmm::Zmm4,
        src1: Zmm::Zmm1,
        src2: Zmm::Zmm4,
    });
    asm.push(I::VpandqZmm {
        dst: Zmm::Zmm5,
        src1: Zmm::Zmm5,
        src2: Zmm::Zmm0,
    });
    asm.push(I::VpshufbZmm {
        dst: Zmm::Zmm5,
        src1: Zmm::Zmm2,
        src2: Zmm::Zmm5,
    });
    asm.push(I::VptestmbZmm {
        dst: K::K1,
        src1: Zmm::Zmm5,
        src2: Zmm::Zmm4,
        mask: None,
    });
    asm.push(I::KmovqToGpr {
        dst: R::R9,
        src: K::K1,
    });
    asm.push(I::Popcnt64 {
        dst: R::R9,
        src: R::R9,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rax,
        src: R::R9,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::R8,
        imm8: 64,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ult, l_vec_loop);

    // Fault-suppressing opmask tail for rem = n - r8 in 1..=63
    asm.bind_label(l_tail);
    asm.push(I::base(RI::MovRR {
        dst: R::Rcx,
        src: R::Rdx,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Sub,
        dst: R::Rcx,
        src: R::R8,
    }));
    asm.jcc(CC::Eq, l_done);
    asm.push(I::base(RI::MovImm32Z {
        dst: R::R9,
        imm: 1,
    }));
    asm.push(I::base(RI::ShiftCl {
        op: SH::Shl,
        dst: R::R9,
    }));
    asm.push(I::DecReg(R::R9));
    asm.push(I::KmovqFromGpr {
        dst: K::K2,
        src: R::R9,
    });
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm4,
        base: R::Rdi,
        idx: R::R8,
        mask: Some((K::K2, true)),
    });
    asm.push(I::VpsrlwZmmImm8 {
        dst: Zmm::Zmm5,
        src: Zmm::Zmm4,
        imm8: 4,
    });
    asm.push(I::VpandqZmm {
        dst: Zmm::Zmm4,
        src1: Zmm::Zmm4,
        src2: Zmm::Zmm0,
    });
    asm.push(I::VpshufbZmm {
        dst: Zmm::Zmm4,
        src1: Zmm::Zmm1,
        src2: Zmm::Zmm4,
    });
    asm.push(I::VpandqZmm {
        dst: Zmm::Zmm5,
        src1: Zmm::Zmm5,
        src2: Zmm::Zmm0,
    });
    asm.push(I::VpshufbZmm {
        dst: Zmm::Zmm5,
        src1: Zmm::Zmm2,
        src2: Zmm::Zmm5,
    });
    asm.push(I::VptestmbZmm {
        dst: K::K1,
        src1: Zmm::Zmm5,
        src2: Zmm::Zmm4,
        mask: Some(K::K2),
    });
    asm.push(I::KmovqToGpr {
        dst: R::R9,
        src: K::K1,
    });
    asm.push(I::Popcnt64 {
        dst: R::R9,
        src: R::R9,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rax,
        src: R::R9,
    }));

    asm.bind_label(l_done);
    asm.push(I::Superopt(SI::Vzeroupper));

    asm.bind_label(l_store_ret);
    asm.push(I::base(RI::StoreMemDisp {
        width: MW::U64,
        base: R::Rsi,
        disp: D::Zero,
        src: R::Rax,
    }));
    asm.push(I::base(RI::Ret));
    asm
}

fn build_avx2_nibble_lut_program(lut: &Avx2NibbleLutSpec) -> TypedAsmProgram<Avx2TypedInst> {
    use AluOp as A;
    use Avx2TypedInst as I;
    use CondCode as CC;
    use DispKind as D;
    use Gpr as R;
    use MemWidth as MW;
    use RegAllocInst as RI;
    use ShiftOp as SH;
    use SubWidth as SW;
    use SuperoptTypedInst as SI;

    let mut asm: TypedAsmProgram<Avx2TypedInst> = TypedAsmProgram::new();
    let l_vec_loop = asm.new_label();
    let l_scalar_init = asm.new_label();
    let l_scalar_loop = asm.new_label();
    let l_store_ret = asm.new_label();

    // Prologue: rax = 0; if rdx <= 0 goto store_ret; r8 = 0; if rdx < 32 goto scalar_init
    asm.push(I::base(RI::XorSelf32 { dst: R::Rax }));
    asm.push(I::base(RI::TestSelf(R::Rdx)));
    asm.jcc(CC::Sle, l_store_ret);
    asm.push(I::base(RI::XorSelf32 { dst: R::R8 }));
    asm.push(I::base(RI::CmpRI8 {
        lhs: R::Rdx,
        imm8: 0x20,
    }));
    asm.jcc(CC::Ult, l_scalar_init);

    // Vector table setup: ymm0 = broadcast(0x0F), ymm1 = lo_tbl x2, ymm2 = hi_tbl x2, ymm3 = 0
    asm.push(I::base(RI::MovImm32Z {
        dst: R::Rcx,
        imm: 0x0f,
    }));
    asm.push(I::VmovdFromGpr32 {
        dst: Xmm::Xmm0,
        src: R::Rcx,
    });
    asm.push(I::VpbroadcastbYmm {
        dst: Ymm::Ymm0,
        src: Xmm::Xmm0,
    });
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rcx,
        imm: lut.lo_tbl_lo64,
    }));
    asm.push(I::VmovqFromGpr64 {
        dst: Xmm::Xmm1,
        src: R::Rcx,
    });
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rcx,
        imm: lut.lo_tbl_hi64,
    }));
    asm.push(I::VmovqFromGpr64 {
        dst: Xmm::Xmm2,
        src: R::Rcx,
    });
    asm.push(I::VpunpcklqdqXmm {
        dst: Xmm::Xmm1,
        src1: Xmm::Xmm1,
        src2: Xmm::Xmm2,
    });
    asm.push(I::Vinserti128 {
        dst: Ymm::Ymm1,
        src1: Ymm::Ymm1,
        src2: Xmm::Xmm1,
        imm8: 1,
    });
    asm.push(I::base(RI::MovImm32Z {
        dst: R::Rcx,
        imm: lut.hi_tbl_u32,
    }));
    asm.push(I::VmovdFromGpr32 {
        dst: Xmm::Xmm2,
        src: R::Rcx,
    });
    asm.push(I::Vinserti128 {
        dst: Ymm::Ymm2,
        src1: Ymm::Ymm2,
        src2: Xmm::Xmm2,
        imm8: 1,
    });
    asm.push(I::VpxorXmm {
        dst: Xmm::Xmm3,
        src1: Xmm::Xmm3,
        src2: Xmm::Xmm3,
    });
    asm.push(I::base(RI::MovRR {
        dst: R::Rcx,
        src: R::Rdx,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Band,
        dst: R::Rcx,
        imm8: -32,
    }));
    asm.push(I::Nop8);

    // 32B/iter AVX2 nibble-LUT loop
    asm.bind_label(l_vec_loop);
    asm.push(I::Superopt(SI::VmovdquLoadIdx {
        dst: Ymm::Ymm4,
        base: R::Rdi,
        idx: R::R8,
    }));
    asm.push(I::VpsrlwYmmImm8 {
        dst: Ymm::Ymm5,
        src: Ymm::Ymm4,
        imm8: 4,
    });
    asm.push(I::VpandYmm {
        dst: Ymm::Ymm4,
        src1: Ymm::Ymm4,
        src2: Ymm::Ymm0,
    });
    asm.push(I::VpshufbYmm {
        dst: Ymm::Ymm4,
        src1: Ymm::Ymm1,
        src2: Ymm::Ymm4,
    });
    asm.push(I::VpandYmm {
        dst: Ymm::Ymm5,
        src1: Ymm::Ymm5,
        src2: Ymm::Ymm0,
    });
    asm.push(I::VpshufbYmm {
        dst: Ymm::Ymm5,
        src1: Ymm::Ymm2,
        src2: Ymm::Ymm5,
    });
    asm.push(I::VpandYmm {
        dst: Ymm::Ymm4,
        src1: Ymm::Ymm5,
        src2: Ymm::Ymm4,
    });
    asm.push(I::VpcmpeqbYmm {
        dst: Ymm::Ymm4,
        src1: Ymm::Ymm4,
        src2: Ymm::Ymm3,
    });
    asm.push(I::VpmovmskbYmm {
        dst: R::R9,
        src: Ymm::Ymm4,
    });
    asm.push(I::Not32(R::R9));
    asm.push(I::Popcnt32 {
        dst: R::R9,
        src: R::R9,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rax,
        src: R::R9,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::R8,
        imm8: 32,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ult, l_vec_loop);

    asm.push(I::Superopt(SI::Vzeroupper));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Uge, l_store_ret);

    // Scalar bitmask-shift tail loop
    asm.bind_label(l_scalar_init);
    asm.push(I::base(RI::MovImm64 {
        dst: R::R9,
        imm: lut.scalar_mask,
    }));
    asm.push(I::Nop1);

    asm.bind_label(l_scalar_loop);
    asm.push(I::base(RI::LoadMemIdxSubCompact {
        width: SW::U8,
        dst: R::Rcx,
        base: R::Rdi,
        idx: R::R8,
    }));
    asm.push(I::base(RI::XorSelf32 { dst: R::R10 }));
    asm.push(I::Cmp8RI8 {
        lhs: R::Rcx,
        imm8: 64,
    });
    asm.push(I::SetccReg8 {
        cc: CC::Ult,
        dst: R::R10,
    });
    asm.push(I::base(RI::MovRR {
        dst: R::R11,
        src: R::R9,
    }));
    asm.push(I::base(RI::ShiftCl {
        op: SH::Shr,
        dst: R::R11,
    }));
    asm.push(I::Superopt(SI::Alu32RR {
        op: A::Band,
        dst: R::R10,
        src: R::R11,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rax,
        src: R::R10,
    }));
    asm.push(I::base(RI::IncReg(R::R8)));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R8,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Ult, l_scalar_loop);

    asm.bind_label(l_store_ret);
    asm.push(I::base(RI::StoreMemDisp {
        width: MW::U64,
        base: R::Rsi,
        disp: D::Zero,
        src: R::Rax,
    }));
    asm.push(I::base(RI::Ret));
    asm
}

/// Emits the exact 283-byte standalone PIC x86_64 AVX-512BW full-`u8` `.text` machine code for `lut`
/// via the raw-free [`TypedAsmProgram<Avx2TypedInst>`] instruction stream.
pub fn emit_avx512_nibble_lut_text(lut: &Avx512NibbleLutSpec) -> Vec<u8> {
    let encoded = build_avx512_nibble_lut_program(lut)
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("static AVX-512BW nibble-LUT typed program must encode");
    debug_assert_eq!(encoded.bytes.len(), AVX512_NIBBLE_LUT_TEMPLATE_LEN);
    encoded.bytes
}

/// Emits the exact 231-byte standalone PIC x86_64 AVX2 `.text` machine code for `lut`
/// via the raw-free [`TypedAsmProgram<Avx2TypedInst>`] instruction stream.
pub fn emit_avx2_nibble_lut_text(lut: &Avx2NibbleLutSpec) -> Vec<u8> {
    let encoded = build_avx2_nibble_lut_program(lut)
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("static AVX2 nibble-LUT typed program must encode");
    debug_assert_eq!(encoded.bytes.len(), AVX2_NIBBLE_LUT_TEMPLATE_LEN);
    encoded.bytes
}

// ============================================================================
// Pure Safe Rust `-nostdlib` ELF64 `ET_DYN` Packager (Loader-View Hardened)
// ============================================================================

fn align_up_usize(val: usize, align: usize) -> usize {
    debug_assert!(align.is_power_of_two());
    (val + align - 1) & !(align - 1)
}

struct ElfPhdrSpec {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
}

fn push_phdr(buf: &mut Vec<u8>, spec: ElfPhdrSpec) {
    buf.extend_from_slice(&spec.p_type.to_le_bytes());
    buf.extend_from_slice(&spec.p_flags.to_le_bytes());
    buf.extend_from_slice(&spec.p_offset.to_le_bytes());
    buf.extend_from_slice(&spec.p_vaddr.to_le_bytes());
    buf.extend_from_slice(&spec.p_vaddr.to_le_bytes()); // p_paddr
    buf.extend_from_slice(&spec.p_filesz.to_le_bytes());
    buf.extend_from_slice(&spec.p_memsz.to_le_bytes());
    buf.extend_from_slice(&spec.p_align.to_le_bytes());
}

struct ElfShdrSpec {
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
}

fn push_shdr(buf: &mut Vec<u8>, spec: ElfShdrSpec) {
    buf.extend_from_slice(&spec.sh_name.to_le_bytes());
    buf.extend_from_slice(&spec.sh_type.to_le_bytes());
    buf.extend_from_slice(&spec.sh_flags.to_le_bytes());
    buf.extend_from_slice(&spec.sh_addr.to_le_bytes());
    buf.extend_from_slice(&spec.sh_offset.to_le_bytes());
    buf.extend_from_slice(&spec.sh_size.to_le_bytes());
    buf.extend_from_slice(&spec.sh_link.to_le_bytes());
    buf.extend_from_slice(&spec.sh_info.to_le_bytes());
    buf.extend_from_slice(&spec.sh_addralign.to_le_bytes());
    buf.extend_from_slice(&spec.sh_entsize.to_le_bytes());
}

/// Packages standalone PIC x86_64 `.text` bytes into a clean `-nostdlib` ELF64 `ET_DYN` shared
/// object exposing global `STT_FUNC` symbol `fn_name`, passing 100% of `pcc_elf::extract_elf_symbol_text`
/// loader-view ELF64 hardening checks (`PT_LOAD(R/RX/RW)`, `PT_DYNAMIC`, non-exec `PT_GNU_STACK`,
/// `DT_SYMTAB == SHT_DYNSYM`, zero relocations, zero `DT_NEEDED`, zero `W+X`).
pub fn package_pic_text_as_elf64_so(
    fn_name: &str,
    text_bytes: &[u8],
) -> Result<Vec<u8>, PccElfError> {
    validate_carrier_fn_name(fn_name)?;
    if text_bytes.is_empty() || text_bytes.len() > 4096 {
        return Err(PccElfError::new(
            "E_AVX2_ELF_PACKAGE",
            format!(
                "invalid standalone PIC .text size {} (expected 1..=4096)",
                text_bytes.len()
            ),
        ));
    }

    const ELF64_EHDR_SIZE: usize = 64;
    const ELF64_PHDR_SIZE: usize = 56;
    const ELF64_SHDR_SIZE: usize = 64;
    const PT_LOAD: u32 = 1;
    const PT_DYNAMIC: u32 = 2;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 0x1;
    const PF_W: u32 = 0x2;
    const PF_R: u32 = 0x4;
    const SHT_PROGBITS: u32 = 1;
    const SHT_SYMTAB: u32 = 2;
    const SHT_STRTAB: u32 = 3;
    const SHT_HASH: u32 = 5;
    const SHT_DYNAMIC: u32 = 6;
    const SHT_DYNSYM: u32 = 11;
    const SHF_WRITE: u64 = 0x1;
    const SHF_ALLOC: u64 = 0x2;
    const SHF_EXECINSTR: u64 = 0x4;
    const DT_NULL: i64 = 0;
    const DT_HASH: i64 = 4;
    const DT_STRTAB: i64 = 5;
    const DT_SYMTAB: i64 = 6;
    const DT_STRSZ: i64 = 10;
    const DT_SYMENT: i64 = 11;

    // Section header string table
    let mut shstrtab = vec![0u8];
    let sh_dynsym_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".dynsym\0");
    let sh_dynstr_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".dynstr\0");
    let sh_text_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".text\0");
    let sh_dynamic_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".dynamic\0");
    let sh_symtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".symtab\0");
    let sh_strtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".strtab\0");
    let sh_shstrtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");
    let sh_hash_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".hash\0");

    // Dynamic & static symbol string table
    let mut dynstr = vec![0u8];
    let fn_name_off = dynstr.len() as u32;
    dynstr.extend_from_slice(fn_name.as_bytes());
    dynstr.push(0);

    // .dynsym & .symtab (STN_UNDEF + STB_GLOBAL|STT_FUNC symbol at vaddr 0x1000, shndx 3 = .text)
    let text_vaddr: u64 = 0x1000;
    let mut sym_entries = vec![0u8; 24];
    sym_entries.extend_from_slice(&fn_name_off.to_le_bytes());
    sym_entries.push((1u8 << 4) | 2u8); // STB_GLOBAL | STT_FUNC
    sym_entries.push(0); // STV_DEFAULT
    sym_entries.extend_from_slice(&3u16.to_le_bytes()); // section 3 = .text
    sym_entries.extend_from_slice(&text_vaddr.to_le_bytes());
    sym_entries.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());

    let phnum: u16 = 5; // PT_LOAD(R), PT_LOAD(RX), PT_LOAD(RW), PT_DYNAMIC, PT_GNU_STACK
    let phoff: u64 = ELF64_EHDR_SIZE as u64;
    let mut elf = vec![0u8; ELF64_EHDR_SIZE + (phnum as usize) * ELF64_PHDR_SIZE];

    // Segment 0 (R): ELF header + phdrs + .dynsym + .dynstr
    let dynsym_off = align_up_usize(elf.len(), 8);
    elf.resize(dynsym_off, 0);
    elf.extend_from_slice(&sym_entries);

    let dynstr_off = elf.len();
    elf.extend_from_slice(&dynstr);

    // SysV DT_HASH table (nbucket=1, nchain=2, bucket[0]=1, chains=[0, 0]) matching `.dynsym`
    let hash_off = align_up_usize(elf.len(), 4);
    elf.resize(hash_off, 0);
    let mut hash_bytes = Vec::with_capacity(20);
    for word in [1u32, 2u32, 1u32, 0u32, 0u32] {
        hash_bytes.extend_from_slice(&word.to_le_bytes());
    }
    elf.extend_from_slice(&hash_bytes);
    let ro_filesz = elf.len() as u64;

    // Segment 1 (RX): .text page-aligned at 0x1000
    let text_off: usize = 0x1000;
    if elf.len() > text_off {
        return Err(PccElfError::new(
            "E_AVX2_ELF_PACKAGE",
            "read-only ELF metadata exceeded 0x1000 page boundary",
        ));
    }
    elf.resize(text_off, 0);
    elf.extend_from_slice(text_bytes);

    // Segment 2 (RW): .dynamic page-aligned at 0x2000
    let dynamic_off: usize = 0x2000;
    elf.resize(dynamic_off, 0);
    let dyn_entries: [(i64, u64); 6] = [
        (DT_HASH, hash_off as u64),
        (DT_SYMTAB, dynsym_off as u64),
        (DT_STRTAB, dynstr_off as u64),
        (DT_STRSZ, dynstr.len() as u64),
        (DT_SYMENT, 24),
        (DT_NULL, 0),
    ];
    let mut dyn_bytes = Vec::with_capacity(dyn_entries.len() * 16);
    for (tag, val) in dyn_entries {
        dyn_bytes.extend_from_slice(&tag.to_le_bytes());
        dyn_bytes.extend_from_slice(&val.to_le_bytes());
    }
    elf.extend_from_slice(&dyn_bytes);
    let rw_filesz = dyn_bytes.len() as u64;

    // Non-ALLOC symbol & string tables
    let symtab_off = align_up_usize(elf.len(), 8);
    elf.resize(symtab_off, 0);
    elf.extend_from_slice(&sym_entries);

    let strtab_off = elf.len();
    elf.extend_from_slice(&dynstr);

    let shstrtab_off = elf.len();
    elf.extend_from_slice(&shstrtab);

    let shoff = align_up_usize(elf.len(), 8);
    elf.resize(shoff, 0);

    // Emit 9 section headers (NULL, .dynsym, .dynstr, .text, .dynamic, .symtab, .strtab, .shstrtab, .hash)
    let shnum: u16 = 9;
    let shstrndx: u16 = 7;
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: 0,
            sh_type: 0,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: 0,
            sh_size: 0,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 0,
            sh_entsize: 0,
        },
    ); // 0: NULL
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: sh_dynsym_name,
            sh_type: SHT_DYNSYM,
            sh_flags: SHF_ALLOC,
            sh_addr: dynsym_off as u64,
            sh_offset: dynsym_off as u64,
            sh_size: sym_entries.len() as u64,
            sh_link: 2,
            sh_info: 1,
            sh_addralign: 8,
            sh_entsize: 24,
        },
    ); // 1: .dynsym
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: sh_dynstr_name,
            sh_type: SHT_STRTAB,
            sh_flags: SHF_ALLOC,
            sh_addr: dynstr_off as u64,
            sh_offset: dynstr_off as u64,
            sh_size: dynstr.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
        },
    ); // 2: .dynstr
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: sh_text_name,
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_ALLOC | SHF_EXECINSTR,
            sh_addr: text_vaddr,
            sh_offset: text_off as u64,
            sh_size: text_bytes.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 16,
            sh_entsize: 0,
        },
    ); // 3: .text
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: sh_dynamic_name,
            sh_type: SHT_DYNAMIC,
            sh_flags: SHF_WRITE | SHF_ALLOC,
            sh_addr: dynamic_off as u64,
            sh_offset: dynamic_off as u64,
            sh_size: dyn_bytes.len() as u64,
            sh_link: 2,
            sh_info: 0,
            sh_addralign: 8,
            sh_entsize: 16,
        },
    ); // 4: .dynamic
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: sh_symtab_name,
            sh_type: SHT_SYMTAB,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: symtab_off as u64,
            sh_size: sym_entries.len() as u64,
            sh_link: 6,
            sh_info: 1,
            sh_addralign: 8,
            sh_entsize: 24,
        },
    ); // 5: .symtab
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: sh_strtab_name,
            sh_type: SHT_STRTAB,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: strtab_off as u64,
            sh_size: dynstr.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
        },
    ); // 6: .strtab
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: sh_shstrtab_name,
            sh_type: SHT_STRTAB,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: shstrtab_off as u64,
            sh_size: shstrtab.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
        },
    ); // 7: .shstrtab
    push_shdr(
        &mut elf,
        ElfShdrSpec {
            sh_name: sh_hash_name,
            sh_type: SHT_HASH,
            sh_flags: SHF_ALLOC,
            sh_addr: hash_off as u64,
            sh_offset: hash_off as u64,
            sh_size: hash_bytes.len() as u64,
            sh_link: 1,
            sh_info: 0,
            sh_addralign: 4,
            sh_entsize: 4,
        },
    ); // 8: .hash

    // Write Program Headers
    let mut ph_buf = Vec::with_capacity((phnum as usize) * ELF64_PHDR_SIZE);
    push_phdr(
        &mut ph_buf,
        ElfPhdrSpec {
            p_type: PT_LOAD,
            p_flags: PF_R,
            p_offset: 0,
            p_vaddr: 0,
            p_filesz: ro_filesz,
            p_memsz: ro_filesz,
            p_align: 0x1000,
        },
    );
    push_phdr(
        &mut ph_buf,
        ElfPhdrSpec {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_X,
            p_offset: text_off as u64,
            p_vaddr: text_vaddr,
            p_filesz: text_bytes.len() as u64,
            p_memsz: text_bytes.len() as u64,
            p_align: 0x1000,
        },
    );
    push_phdr(
        &mut ph_buf,
        ElfPhdrSpec {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_W,
            p_offset: dynamic_off as u64,
            p_vaddr: dynamic_off as u64,
            p_filesz: rw_filesz,
            p_memsz: rw_filesz,
            p_align: 0x1000,
        },
    );
    push_phdr(
        &mut ph_buf,
        ElfPhdrSpec {
            p_type: PT_DYNAMIC,
            p_flags: PF_R | PF_W,
            p_offset: dynamic_off as u64,
            p_vaddr: dynamic_off as u64,
            p_filesz: rw_filesz,
            p_memsz: rw_filesz,
            p_align: 8,
        },
    );
    push_phdr(
        &mut ph_buf,
        ElfPhdrSpec {
            p_type: PT_GNU_STACK,
            p_flags: PF_R | PF_W,
            p_offset: 0,
            p_vaddr: 0,
            p_filesz: 0,
            p_memsz: 0,
            p_align: 0x10,
        },
    );
    elf[ELF64_EHDR_SIZE..ELF64_EHDR_SIZE + ph_buf.len()].copy_from_slice(&ph_buf);

    // Write ELF64 Header (ET_DYN, EM_X86_64)
    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[32..40].copy_from_slice(&phoff.to_le_bytes());
    elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(ELF64_PHDR_SIZE as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&phnum.to_le_bytes());
    elf[58..60].copy_from_slice(&(ELF64_SHDR_SIZE as u16).to_le_bytes());
    elf[60..62].copy_from_slice(&shnum.to_le_bytes());
    elf[62..64].copy_from_slice(&shstrndx.to_le_bytes());

    Ok(elf)
}

// ============================================================================
// High-Level End-to-End Compiler Entrypoint (`compile_ssa_to_avx2` / CLI)
// ============================================================================

/// Compiles a parsed Noble SSA counted byte-class scanner directly to standalone 231-byte PIC
/// x86_64 AVX2 machine code + hardened `-nostdlib` ELF64 `.so`.
pub fn compile_ssa_to_avx2(ssa_fn: &PccMemFunction) -> Result<CompiledAvx2Scanner, PccElfError> {
    let matched_bytes = extract_byte_class_from_ssa(ssa_fn)?;
    let lut = synthesize_avx2_nibble_lut(&matched_bytes)?;
    let text_bytes = emit_avx2_nibble_lut_text(&lut);
    let text_hex = bytes_to_hex(&text_bytes);
    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    let elf_bytes = package_pic_text_as_elf64_so(&ssa_fn.name, &text_bytes)?;
    Ok(CompiledAvx2Scanner {
        fn_name: ssa_fn.name.clone(),
        lut,
        text_bytes,
        text_hex,
        text_blake3,
        elf_bytes,
    })
}

/// Compiles a parsed Noble SSA counted byte-class scanner directly to standalone 283-byte PIC
/// x86_64 AVX-512BW full-`u8` (`0..255`) machine code + hardened `-nostdlib` ELF64 `.so`.
pub fn compile_ssa_to_avx512(
    ssa_fn: &PccMemFunction,
) -> Result<CompiledAvx512Scanner, PccElfError> {
    let matched_bytes = extract_byte_class_full_u8_from_ssa(ssa_fn)?;
    let lut = synthesize_avx512_nibble_lut(&matched_bytes)?;
    let text_bytes = emit_avx512_nibble_lut_text(&lut);
    let text_hex = bytes_to_hex(&text_bytes);
    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    let elf_bytes = package_pic_text_as_elf64_so(&ssa_fn.name, &text_bytes)?;
    Ok(CompiledAvx512Scanner {
        fn_name: ssa_fn.name.clone(),
        lut,
        text_bytes,
        text_hex,
        text_blake3,
        elf_bytes,
    })
}

/// Exact length of the standalone PIC x86_64 AVX-512BW + BMI1/BMI2 RESP delimiter/offset indexer
/// (`resp_index_lf_avx512`, matching `X86_64RespIndexSem.respIndexLfAvx512Bytes` byte-for-byte!).
pub const RESP_INDEX_AVX512_TEMPLATE_LEN: usize = 191;

/// Exact byte offset of the single 8-bit delimiter immediate (`mov r8d, <delim>`) inside the
/// 191-byte AVX-512BW + BMI1/BMI2 delimiter indexer template (`0x0A` for `'\n'`, `0x0D` for `'\r'`).
pub const RESP_INDEX_AVX512_OFFSET_DELIM: usize = 0x16;

fn build_resp_index_avx512_program(delimiter_byte: u8) -> TypedAsmProgram<Avx2TypedInst> {
    use AluOp as A;
    use Avx2TypedInst as I;
    use CondCode as CC;
    use Gpr as R;
    use Opmask as K;
    use RegAllocInst as RI;
    use SuperoptTypedInst as SI;

    let mut asm: TypedAsmProgram<Avx2TypedInst> = TypedAsmProgram::new();
    let l_vec_loop = asm.new_label();
    let l_vec_bits = asm.new_label();
    let l_vec_next = asm.new_label();
    let l_tail = asm.new_label();
    let l_tail_bits = asm.new_label();
    let l_done = asm.new_label();
    let l_ret = asm.new_label();

    // Entry: count = 0; if n <= 0 || max_offsets <= 0 goto ret
    asm.push(I::base(RI::XorSelf32 { dst: R::Rax }));
    asm.push(I::base(RI::TestSelf(R::Rdx)));
    asm.jcc(CC::Sle, l_ret);
    asm.push(I::base(RI::TestSelf(R::Rcx)));
    asm.jcc(CC::Sle, l_ret);

    // Broadcast delimiter byte into zmm0; r9 = 0; r8 = n & -64
    asm.push(I::base(RI::MovImm32Z {
        dst: R::R8,
        imm: u32::from(delimiter_byte),
    }));
    asm.push(I::VpbroadcastbZmmFromGpr {
        dst: Zmm::Zmm0,
        src: R::R8,
    });
    asm.push(I::base(RI::XorSelf32 { dst: R::R9 }));
    asm.push(I::base(RI::MovRR {
        dst: R::R8,
        src: R::Rdx,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Band,
        dst: R::R8,
        imm8: -64,
    }));
    asm.jcc(CC::Eq, l_tail);

    // 64B/iter AVX-512BW + BMI1 tzcnt/blsr loop
    asm.bind_label(l_vec_loop);
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm1,
        base: R::Rdi,
        idx: R::R9,
        mask: None,
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Zmm::Zmm1,
        src2: Zmm::Zmm0,
        mask: None,
    });
    asm.push(I::KmovqToGpr {
        dst: R::R10,
        src: K::K1,
    });
    asm.push(I::base(RI::TestSelf(R::R10)));
    asm.jcc(CC::Eq, l_vec_next);

    asm.bind_label(l_vec_bits);
    asm.push(I::Tzcnt64 {
        dst: R::R11,
        src: R::R10,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R11,
        src: R::R9,
    }));
    asm.push(I::StoreMemIdxScale8 {
        base: R::Rsi,
        idx: R::Rax,
        src: R::R11,
    });
    asm.push(I::base(RI::IncReg(R::Rax)));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rax,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Eq, l_done);
    asm.push(I::Blsr64 {
        dst: R::R10,
        src: R::R10,
    });
    asm.jcc(CC::Ne, l_vec_bits);

    asm.bind_label(l_vec_next);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::R9,
        imm8: 64,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R9,
        rhs: R::R8,
    }));
    asm.jcc(CC::Ult, l_vec_loop);

    // Fault-suppressing opmask tail for rem = n - r9 in 1..=63
    asm.bind_label(l_tail);
    asm.push(I::base(RI::MovRR {
        dst: R::R8,
        src: R::Rdx,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Sub,
        dst: R::R8,
        src: R::R9,
    }));
    asm.jcc(CC::Eq, l_done);
    asm.push(I::base(RI::MovImm32S {
        dst: R::R10,
        imm: -1,
    }));
    asm.push(I::base(RI::MovImm32Z {
        dst: R::R11,
        imm: 64,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Sub,
        dst: R::R11,
        src: R::R8,
    }));
    asm.push(I::Shrx64 {
        dst: R::R10,
        src: R::R10,
        count: R::R11,
    });
    asm.push(I::KmovqFromGpr {
        dst: K::K2,
        src: R::R10,
    });
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm1,
        base: R::Rdi,
        idx: R::R9,
        mask: Some((K::K2, true)),
    });
    asm.push(I::VpcmpeqbZmm {
        dst: K::K1,
        src1: Zmm::Zmm1,
        src2: Zmm::Zmm0,
        mask: Some(K::K2),
    });
    asm.push(I::KmovqToGpr {
        dst: R::R10,
        src: K::K1,
    });
    asm.push(I::base(RI::TestSelf(R::R10)));
    asm.jcc(CC::Eq, l_done);

    asm.bind_label(l_tail_bits);
    asm.push(I::Tzcnt64 {
        dst: R::R11,
        src: R::R10,
    });
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R11,
        src: R::R9,
    }));
    asm.push(I::StoreMemIdxScale8 {
        base: R::Rsi,
        idx: R::Rax,
        src: R::R11,
    });
    asm.push(I::base(RI::IncReg(R::Rax)));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rax,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Eq, l_done);
    asm.push(I::Blsr64 {
        dst: R::R10,
        src: R::R10,
    });
    asm.jcc(CC::Ne, l_tail_bits);

    asm.bind_label(l_done);
    asm.push(I::Superopt(SI::Vzeroupper));

    asm.bind_label(l_ret);
    asm.push(I::base(RI::Ret));
    asm
}

/// Complete compiled AVX-512BW + BMI1/BMI2 delimiter/offset indexer produced from a Noble `.nssa` program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledRespIndexAvx512 {
    pub fn_name: String,
    pub delimiter_byte: u8,
    pub text_bytes: Vec<u8>,
    pub text_hex: String,
    pub text_blake3: String,
    pub elf_bytes: Vec<u8>,
}

/// CLI arguments for `emit-resp-index-pcc`.
#[derive(Clone, Debug)]
pub struct EmitRespIndexPccArgs {
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub out_elf_path: PathBuf,
}

/// JSON receipt returned by `emit-resp-index-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EmitRespIndexPccReceipt {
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
    pub delimiter_byte: u8,
    pub delimiter_byte_hex: String,
}

/// Extracts the single target delimiter byte `d ∈ 0..=255` from a parsed Noble `.nssa`
/// delimiter/offset indexer program (`(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64`).
pub fn extract_delimiter_indexer_byte_from_ssa(
    ssa_fn: &PccMemFunction,
) -> Result<u8, PccElfError> {
    if ssa_fn.params.len() != 4
        || ssa_fn.params[0].kind != PccMemParamKind::BufU8
        || ssa_fn.params[1].kind != PccMemParamKind::BufWord64
        || ssa_fn.params[2].kind != PccMemParamKind::I64
        || ssa_fn.params[3].kind != PccMemParamKind::I64
    {
        return Err(PccElfError::new(
            "E_AVX512_UNSUPPORTED_SSA",
            "resp-index emitter requires signature (buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64",
        ));
    }
    if ssa_fn.stmts.len() != 1 {
        return Err(PccElfError::new(
            "E_AVX512_UNSUPPORTED_SSA",
            "resp-index emitter requires a single top-level counted iterate loop",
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
            "E_AVX512_UNSUPPORTED_SSA",
            "resp-index top-level statement must be an iterate loop",
        ));
    };
    if *bound != PccMemOperand::Var(2)
        || acc_inits.len() != 1
        || acc_yields.len() != 1
        || final_dsts.len() != 1
        || acc_inits[0].1 != PccMemOperand::Imm(0)
        || ssa_fn.ret != PccMemOperand::Var(final_dsts[0])
    {
        return Err(PccElfError::new(
            "E_AVX512_UNSUPPORTED_SSA",
            "resp-index loop must iterate %n with accumulator initialized to 0 and return final count",
        ));
    }
    let acc_var = acc_inits[0].0;
    if body.len() != 5 {
        return Err(PccElfError::new(
            "E_AVX512_UNSUPPORTED_SSA",
            "resp-index loop body must contain [buf.load.u8, i64.eq, i64.lt, i64.and, if]",
        ));
    }
    let byte_var = match &body[0] {
        PccMemStmt::BufLoadU8 { dst, base, idx }
            if *base == PccMemOperand::Var(0) && *idx == PccMemOperand::Var(*iter_var) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_AVX512_UNSUPPORTED_SSA",
                "resp-index loop body must begin with `buf.load.u8 %input, %i`",
            ));
        }
    };
    let (is_delim_var, delim_val) = match &body[1] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Eq,
            lhs,
            rhs,
        } => {
            if *lhs == PccMemOperand::Var(byte_var) {
                if let PccMemOperand::Imm(v) = rhs {
                    (*dst, *v)
                } else {
                    return Err(PccElfError::new(
                        "E_AVX512_UNSUPPORTED_SSA",
                        "resp-index delimiter comparison must compare against an immediate byte",
                    ));
                }
            } else if *rhs == PccMemOperand::Var(byte_var) {
                if let PccMemOperand::Imm(v) = lhs {
                    (*dst, *v)
                } else {
                    return Err(PccElfError::new(
                        "E_AVX512_UNSUPPORTED_SSA",
                        "resp-index delimiter comparison must compare against an immediate byte",
                    ));
                }
            } else {
                return Err(PccElfError::new(
                    "E_AVX512_UNSUPPORTED_SSA",
                    "resp-index second statement must test loaded byte equality",
                ));
            }
        }
        _ => {
            return Err(PccElfError::new(
                "E_AVX512_UNSUPPORTED_SSA",
                "resp-index second statement must be `i64.eq %b, <delim>`",
            ));
        }
    };
    if !(0..=255).contains(&delim_val) {
        return Err(PccElfError::new(
            "E_AVX512_UNSUPPORTED_SSA",
            format!("resp-index delimiter immediate {delim_val} outside valid u8 range [0, 255]"),
        ));
    }
    let has_room_var = match &body[2] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Lt,
            lhs,
            rhs,
        } if *lhs == PccMemOperand::Var(acc_var) && *rhs == PccMemOperand::Var(3) => *dst,
        _ => {
            return Err(PccElfError::new(
                "E_AVX512_UNSUPPORTED_SSA",
                "resp-index third statement must be `i64.lt %acc, %max_offsets`",
            ));
        }
    };
    let do_write_var = match &body[3] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::And,
            lhs,
            rhs,
        } if (*lhs == PccMemOperand::Var(is_delim_var)
            && *rhs == PccMemOperand::Var(has_room_var))
            || (*lhs == PccMemOperand::Var(has_room_var)
                && *rhs == PccMemOperand::Var(is_delim_var)) =>
        {
            *dst
        }
        _ => {
            return Err(PccElfError::new(
                "E_AVX512_UNSUPPORTED_SSA",
                "resp-index fourth statement must be `i64.and %is_delim, %has_room`",
            ));
        }
    };
    match &body[4] {
        PccMemStmt::Ite {
            dst,
            cond,
            then_stmts,
            then_yield,
            else_stmts,
            else_yield,
        } if *cond == PccMemOperand::Var(do_write_var)
            && acc_yields[0] == PccMemOperand::Var(*dst)
            && else_stmts.is_empty()
            && *else_yield == PccMemOperand::Var(acc_var)
            && then_stmts.len() == 2 =>
        {
            let store_ok = matches!(
                &then_stmts[0],
                PccMemStmt::BufStore { base, idx, val }
                    if *base == PccMemOperand::Var(1)
                        && *idx == PccMemOperand::Var(acc_var)
                        && *val == PccMemOperand::Var(*iter_var)
            );
            let inc_ok = matches!(
                &then_stmts[1],
                PccMemStmt::Bin {
                    dst: inc_dst,
                    op: PccMemBinOp::Add,
                    lhs,
                    rhs,
                } if *then_yield == PccMemOperand::Var(*inc_dst)
                    && ((*lhs == PccMemOperand::Var(acc_var) && *rhs == PccMemOperand::Imm(1))
                        || (*rhs == PccMemOperand::Var(acc_var) && *lhs == PccMemOperand::Imm(1)))
            );
            if !store_ok || !inc_ok {
                return Err(PccElfError::new(
                    "E_AVX512_UNSUPPORTED_SSA",
                    "resp-index if-branch must store %i into out_offsets[%acc] and yield %acc + 1",
                ));
            }
        }
        _ => {
            return Err(PccElfError::new(
                "E_AVX512_UNSUPPORTED_SSA",
                "resp-index fifth statement must be guarded `if %do_write { buf.store ...; yield %acc1 } else { yield %acc }`",
            ));
        }
    }

    Ok(delim_val as u8)
}

/// Emits the exact 191-byte standalone PIC x86_64 AVX-512BW + BMI1/BMI2 delimiter indexer `.text`
/// matching `X86_64RespIndexSem.buildRespIndexBytes` byte-for-byte via the raw-free
/// [`TypedAsmProgram<Avx2TypedInst>`] instruction stream.
pub fn emit_resp_index_avx512_text(delimiter_byte: u8) -> Vec<u8> {
    let encoded = build_resp_index_avx512_program(delimiter_byte)
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("static AVX-512BW RESP indexer typed program must encode");
    debug_assert_eq!(encoded.bytes.len(), RESP_INDEX_AVX512_TEMPLATE_LEN);
    encoded.bytes
}

/// Compiles a parsed Noble `.nssa` delimiter/offset indexer directly to standalone 191-byte PIC
/// x86_64 AVX-512BW + BMI1/BMI2 machine code + hardened `-nostdlib` ELF64 `.so`.
pub fn compile_ssa_to_resp_index_avx512(
    ssa_fn: &PccMemFunction,
) -> Result<CompiledRespIndexAvx512, PccElfError> {
    let delimiter_byte = extract_delimiter_indexer_byte_from_ssa(ssa_fn)?;
    let text_bytes = emit_resp_index_avx512_text(delimiter_byte);
    let text_hex = bytes_to_hex(&text_bytes);
    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    let elf_bytes = package_pic_text_as_elf64_so(&ssa_fn.name, &text_bytes)?;
    Ok(CompiledRespIndexAvx512 {
        fn_name: ssa_fn.name.clone(),
        delimiter_byte,
        text_bytes,
        text_hex,
        text_blake3,
        elf_bytes,
    })
}

/// CLI entrypoint for `noble-gpu-lower emit-resp-index-pcc --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>`.
pub fn run_emit_resp_index_pcc(
    args: &EmitRespIndexPccArgs,
) -> Result<EmitRespIndexPccReceipt, PccElfError> {
    validate_carrier_fn_name(&args.fn_name)?;
    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading SSA {}: {e}", args.ssa_path.display()),
        )
    })?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let ssa_fn = parse_pcc_mem_ssa_function(&ssa_source, &args.fn_name)?;
    let compiled = compile_ssa_to_resp_index_avx512(&ssa_fn)?;

    if let Some(parent) = args.out_elf_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                PccElfError::new(
                    "E_PCC_IO",
                    format!("failed creating output dir {}: {e}", parent.display()),
                )
            })?;
        }
    }
    fs::write(&args.out_elf_path, &compiled.elf_bytes).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!(
                "failed writing compiled resp-index AVX-512BW ELF {}: {e}",
                args.out_elf_path.display()
            ),
        )
    })?;

    Ok(EmitRespIndexPccReceipt {
        status: "ok".to_string(),
        compiled: true,
        backend: "noble-native-avx512bw-bmi-resp-index/v1".to_string(),
        fn_name: compiled.fn_name,
        ssa_blake3,
        out_elf_path: args.out_elf_path.display().to_string(),
        text_size_bytes: compiled.text_bytes.len(),
        text_bytes_hex: compiled.text_hex,
        text_blake3: compiled.text_blake3,
        requires_avx512bw: true,
        delimiter_byte: compiled.delimiter_byte,
        delimiter_byte_hex: format!("0x{:02x}", compiled.delimiter_byte),
    })
}

/// CLI entrypoint for `noble-gpu-lower emit-avx512-pcc --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>`.
pub fn run_emit_avx512_pcc(args: &EmitAvx512PccArgs) -> Result<EmitAvx512PccReceipt, PccElfError> {
    validate_carrier_fn_name(&args.fn_name)?;
    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading SSA {}: {e}", args.ssa_path.display()),
        )
    })?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let ssa_fn = parse_pcc_mem_ssa_function(&ssa_source, &args.fn_name)?;
    let compiled = compile_ssa_to_avx512(&ssa_fn)?;

    if let Some(parent) = args.out_elf_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                PccElfError::new(
                    "E_PCC_IO",
                    format!("failed creating output dir {}: {e}", parent.display()),
                )
            })?;
        }
    }
    fs::write(&args.out_elf_path, &compiled.elf_bytes).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!(
                "failed writing compiled AVX-512BW ELF {}: {e}",
                args.out_elf_path.display()
            ),
        )
    })?;

    Ok(EmitAvx512PccReceipt {
        status: "ok".to_string(),
        compiled: true,
        backend: "noble-native-avx512bw-nibble-lut-full-u8/v1".to_string(),
        fn_name: compiled.fn_name,
        ssa_blake3,
        out_elf_path: args.out_elf_path.display().to_string(),
        text_size_bytes: compiled.text_bytes.len(),
        text_bytes_hex: compiled.text_hex,
        text_blake3: compiled.text_blake3,
        requires_avx512bw: true,
        full_u8_range: true,
        matched_bytes: compiled.lut.matched_bytes,
        lo_tbl_lo64_hex: format!("0x{:016x}", compiled.lut.lo_tbl_lo64),
        lo_tbl_hi64_hex: format!("0x{:016x}", compiled.lut.lo_tbl_hi64),
        hi_tbl_lo64_hex: format!("0x{:016x}", compiled.lut.hi_tbl_lo64),
        hi_tbl_hi64_hex: format!("0x{:016x}", compiled.lut.hi_tbl_hi64),
        scalar_masks_hex: [
            format!("0x{:016x}", compiled.lut.scalar_masks[0]),
            format!("0x{:016x}", compiled.lut.scalar_masks[1]),
            format!("0x{:016x}", compiled.lut.scalar_masks[2]),
            format!("0x{:016x}", compiled.lut.scalar_masks[3]),
        ],
    })
}

/// CLI entrypoint for `noble-gpu-lower emit-avx2-pcc --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>`.
pub fn run_emit_avx2_pcc(args: &EmitAvx2PccArgs) -> Result<EmitAvx2PccReceipt, PccElfError> {
    validate_carrier_fn_name(&args.fn_name)?;
    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading SSA {}: {e}", args.ssa_path.display()),
        )
    })?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let ssa_fn = parse_pcc_mem_ssa_function(&ssa_source, &args.fn_name)?;
    let compiled = compile_ssa_to_avx2(&ssa_fn)?;

    if let Some(parent) = args.out_elf_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                PccElfError::new(
                    "E_PCC_IO",
                    format!("failed creating output dir {}: {e}", parent.display()),
                )
            })?;
        }
    }
    fs::write(&args.out_elf_path, &compiled.elf_bytes).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!(
                "failed writing compiled AVX2 ELF {}: {e}",
                args.out_elf_path.display()
            ),
        )
    })?;

    Ok(EmitAvx2PccReceipt {
        status: "ok".to_string(),
        compiled: true,
        backend: "noble-native-avx2-nibble-lut/v1".to_string(),
        fn_name: compiled.fn_name,
        ssa_blake3,
        out_elf_path: args.out_elf_path.display().to_string(),
        text_size_bytes: compiled.text_bytes.len(),
        text_bytes_hex: compiled.text_hex,
        text_blake3: compiled.text_blake3,
        requires_avx2_popcnt: true,
        matched_bytes: compiled.lut.matched_bytes,
        lo_tbl_lo64_hex: format!("0x{:016x}", compiled.lut.lo_tbl_lo64),
        lo_tbl_hi64_hex: format!("0x{:016x}", compiled.lut.lo_tbl_hi64),
        hi_tbl_u32_hex: format!("0x{:08x}", compiled.lut.hi_tbl_u32),
        scalar_mask_hex: format!("0x{:016x}", compiled.lut.scalar_mask),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc::pcc_elf::extract_elf_symbol_text;

    /// Exact 231 bytes of `X86_64Avx2Sem.k1Avx2Bytes` from `verification/gpu-lower/proofs/X86_64Avx2Sem.lean`.
    const EXPECTED_K1_AVX2_BYTES: [u8; 231] = [
        0x31, 0xC0, 0x48, 0x85, 0xD2, 0x0F, 0x8E, 0xD8, 0x00, 0x00, 0x00, 0x45, 0x31, 0xC0, 0x48, 0x83,
        0xFA, 0x20, 0x0F, 0x82, 0x9D, 0x00, 0x00, 0x00, 0xB9, 0x0F, 0x00, 0x00, 0x00, 0xC5, 0xF9, 0x6E,
        0xC1, 0xC4, 0xE2, 0x7D, 0x78, 0xC0, 0x48, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
        0xC4, 0xE1, 0xF9, 0x6E, 0xC9, 0x48, 0xB9, 0x00, 0x00, 0x07, 0x02, 0x00, 0x03, 0x00, 0x00, 0xC4,
        0xE1, 0xF9, 0x6E, 0xD1, 0xC5, 0xF1, 0x6C, 0xCA, 0xC4, 0xE3, 0x75, 0x38, 0xC9, 0x01, 0xB9, 0x01,
        0x00, 0x02, 0x04, 0xC5, 0xF9, 0x6E, 0xD1, 0xC4, 0xE3, 0x6D, 0x38, 0xD2, 0x01, 0xC5, 0xE1, 0xEF,
        0xDB, 0x48, 0x89, 0xD1, 0x48, 0x83, 0xE1, 0xE0, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
        0xC4, 0xA1, 0x7E, 0x6F, 0x24, 0x07, 0xC5, 0xD5, 0x71, 0xD4, 0x04, 0xC5, 0xDD, 0xDB, 0xE0, 0xC4,
        0xE2, 0x75, 0x00, 0xE4, 0xC5, 0xD5, 0xDB, 0xE8, 0xC4, 0xE2, 0x6D, 0x00, 0xED, 0xC5, 0xD5, 0xDB,
        0xE4, 0xC5, 0xDD, 0x74, 0xE3, 0xC5, 0x7D, 0xD7, 0xCC, 0x41, 0xF7, 0xD1, 0xF3, 0x45, 0x0F, 0xB8,
        0xC9, 0x4C, 0x01, 0xC8, 0x49, 0x83, 0xC0, 0x20, 0x49, 0x39, 0xC8, 0x72, 0xC3, 0xC5, 0xF8, 0x77,
        0x49, 0x39, 0xD0, 0x73, 0x2E, 0x49, 0xB9, 0x00, 0x24, 0x00, 0x00, 0x10, 0x2C, 0x00, 0x04, 0x90,
        0x42, 0x0F, 0xB6, 0x0C, 0x07, 0x45, 0x31, 0xD2, 0x80, 0xF9, 0x40, 0x41, 0x0F, 0x92, 0xC2, 0x4D,
        0x89, 0xCB, 0x49, 0xD3, 0xEB, 0x45, 0x21, 0xDA, 0x4C, 0x01, 0xD0, 0x49, 0xFF, 0xC0, 0x49, 0x39,
        0xD0, 0x72, 0xDD, 0x48, 0x89, 0x06, 0xC3,
    ];

    const K1_EQ_TREE_SSA: &str = r#"fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 36
    %c1 = i64.eq %b, 43
    %c2 = i64.eq %b, 58
    %c3 = i64.eq %b, 45
    %c4 = i64.eq %b, 42
    %c5 = i64.eq %b, 13
    %c6 = i64.eq %b, 10
    %o1 = i64.or %c0, %c1
    %o2 = i64.or %c2, %c3
    %o3 = i64.or %c4, %c5
    %o4 = i64.or %o1, %o2
    %o5 = i64.or %o3, %c6
    %hit = i64.or %o4, %o5
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
"#;

    const K1_AI_BITMASK_SSA: &str = r#"fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %sh = i64.shr 288278823382819840, %b
    %lt = i64.lt %b, 64
    %hit = i64.and %sh, %lt
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
"#;

    const K2_SIGIL_SSA: &str = r#"fn resp_sigil_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %is_simple = i64.eq %b, 43
    %is_int = i64.eq %b, 58
    %is_err = i64.eq %b, 45
    %w1 = i64.or %is_bulk, %is_simple
    %w2 = i64.or %is_int, %is_err
    %is_sigil = i64.or %w1, %w2
    %next = i64.add %acc, %is_sigil
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;

    const K4_DELIM_SSA: &str = r#"fn resp_delim_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 10
    %c1 = i64.eq %b, 13
    %c2 = i64.eq %b, 32
    %c3 = i64.eq %b, 36
    %c4 = i64.eq %b, 42
    %c5 = i64.eq %b, 58
    %o1 = i64.or %c0, %c1
    %o2 = i64.or %c2, %c3
    %o3 = i64.or %c4, %c5
    %o4 = i64.or %o1, %o2
    %hit = i64.or %o4, %o3
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
"#;

    #[test]
    fn k1_eq_tree_and_ai_bitmask_match_k1_avx2_bytes_exact() {
        let fn_eq = parse_pcc_mem_ssa_function(K1_EQ_TREE_SSA, "resp_wire_ctrl_scan").unwrap();
        let fn_ai = parse_pcc_mem_ssa_function(K1_AI_BITMASK_SSA, "resp_wire_ctrl_scan").unwrap();

        let comp_eq = compile_ssa_to_avx2(&fn_eq).unwrap();
        let comp_ai = compile_ssa_to_avx2(&fn_ai).unwrap();

        assert_eq!(comp_eq.lut.matched_bytes, vec![10, 13, 36, 42, 43, 45, 58]);
        assert_eq!(comp_eq.lut.lo_tbl_lo64, 0x0000_0002_0000_0000);
        assert_eq!(comp_eq.lut.lo_tbl_hi64, 0x0000_0300_0207_0000);
        assert_eq!(comp_eq.lut.hi_tbl_u32, 0x0402_0001);
        assert_eq!(comp_eq.lut.scalar_mask, 0x0400_2C10_0000_2400);
        assert_eq!(comp_eq.text_bytes.as_slice(), &EXPECTED_K1_AVX2_BYTES[..]);
        assert_eq!(comp_ai.text_bytes.as_slice(), &EXPECTED_K1_AVX2_BYTES[..]);

        // Verify packaged -nostdlib ELF64 .so passes 100% of loader-view extraction hardening!
        let extracted = extract_elf_symbol_text(&comp_eq.elf_bytes, "resp_wire_ctrl_scan").unwrap();
        assert_eq!(extracted.bytes.as_slice(), &EXPECTED_K1_AVX2_BYTES[..]);
    }

    #[test]
    fn k2_and_k4_synthesize_and_package_cleanly() {
        let fn_k2 = parse_pcc_mem_ssa_function(K2_SIGIL_SSA, "resp_sigil_scan").unwrap();
        let comp_k2 = compile_ssa_to_avx2(&fn_k2).unwrap();
        assert_eq!(comp_k2.lut.matched_bytes, vec![36, 43, 45, 58]);
        assert_eq!(comp_k2.text_bytes.len(), AVX2_NIBBLE_LUT_TEMPLATE_LEN);
        assert_eq!(comp_k2.lut.scalar_mask, 0x0400_2810_0000_0000);
        assert_ne!(comp_k2.text_bytes.as_slice(), &EXPECTED_K1_AVX2_BYTES[..]);
        let ext_k2 = extract_elf_symbol_text(&comp_k2.elf_bytes, "resp_sigil_scan").unwrap();
        assert_eq!(ext_k2.bytes, comp_k2.text_bytes);

        let fn_k4 = parse_pcc_mem_ssa_function(K4_DELIM_SSA, "resp_delim_scan").unwrap();
        let comp_k4 = compile_ssa_to_avx2(&fn_k4).unwrap();
        assert_eq!(comp_k4.lut.matched_bytes, vec![10, 13, 32, 36, 42, 58]);
        assert_eq!(comp_k4.text_bytes.len(), AVX2_NIBBLE_LUT_TEMPLATE_LEN);
        assert_eq!(
            comp_k4.lut.scalar_mask,
            (1u64 << 10)
                | (1u64 << 13)
                | (1u64 << 32)
                | (1u64 << 36)
                | (1u64 << 42)
                | (1u64 << 58)
        );
        assert_ne!(comp_k4.text_bytes, comp_k2.text_bytes);
        assert_ne!(comp_k4.text_bytes.as_slice(), &EXPECTED_K1_AVX2_BYTES[..]);
        let ext_k4 = extract_elf_symbol_text(&comp_k4.elf_bytes, "resp_delim_scan").unwrap();
        assert_eq!(ext_k4.bytes, comp_k4.text_bytes);
    }

    #[test]
    fn reject_byte_ge_64_and_non_boolean_scanner_fail_closed() {
        let high_byte_ssa = r#"fn high_byte_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 65
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
"#;
        let fn_hi = parse_pcc_mem_ssa_function(high_byte_ssa, "high_byte_scan").unwrap();
        let err_hi = compile_ssa_to_avx2(&fn_hi).unwrap_err();
        assert_eq!(err_hi.code, "E_AVX2_BYTE_CLASS_RANGE");

        let digest_ssa = r#"fn byte_sum(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
"#;
        let fn_sum = parse_pcc_mem_ssa_function(digest_ssa, "byte_sum").unwrap();
        let err_sum = compile_ssa_to_avx2(&fn_sum).unwrap_err();
        assert_eq!(err_sum.code, "E_AVX2_UNSUPPORTED_SSA");
    }

    #[test]
    fn full_u8_k5_extractor_and_avx512_lut_synthesis_cover_all_256_bytes() {
        let k5_ssa = r#"fn utf8_high_ascii_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 36
    %c1 = i64.eq %b, 65
    %c2 = i64.eq %b, 90
    %c3 = i64.eq %b, 126
    %c4 = i64.eq %b, 194
    %c5 = i64.eq %b, 240
    %c6 = i64.eq %b, 255
    %o1 = i64.or %c0, %c1
    %o2 = i64.or %c2, %c3
    %o3 = i64.or %c4, %c5
    %o4 = i64.or %o1, %o2
    %o5 = i64.or %o3, %c6
    %hit = i64.or %o4, %o5
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
"#;
        let fn_k5 = parse_pcc_mem_ssa_function(k5_ssa, "utf8_high_ascii_scan").unwrap();
        // AVX2 (<64) rejects K5 fail-closed
        assert_eq!(
            compile_ssa_to_avx2(&fn_k5).unwrap_err().code,
            "E_AVX2_BYTE_CLASS_RANGE"
        );
        // Full-u8 AVX-512 extractor accepts K5 with bytes >= 64 and >= 128!
        let bytes = extract_byte_class_full_u8_from_ssa(&fn_k5).unwrap();
        assert_eq!(bytes, vec![36, 65, 90, 126, 194, 240, 255]);
        let lut = synthesize_avx512_nibble_lut(&bytes).unwrap();
        assert_eq!(lut.matched_bytes, vec![36, 65, 90, 126, 194, 240, 255]);
        // Exhaustively check every single u8 in 0..=255
        for b in 0u8..=255u8 {
            let expected = bytes.contains(&b);
            let avx_hit = (lut.lo_tbl[(b & 0x0F) as usize] & lut.hi_tbl[(b >> 4) as usize]) != 0;
            let sc_hit = ((lut.scalar_masks[(b >> 6) as usize] >> u32::from(b & 63)) & 1) != 0;
            assert_eq!(avx_hit, expected, "AVX-512 LUT mismatch on byte {b}");
            assert_eq!(sc_hit, expected, "Scalar 256-bit mask mismatch on byte {b}");
        }
        // Emit standalone 283-byte PIC AVX-512BW ELF and verify loader-view extraction!
        let comp = compile_ssa_to_avx512(&fn_k5).unwrap();
        assert_eq!(comp.text_bytes.len(), AVX512_NIBBLE_LUT_TEMPLATE_LEN);
        let ext = extract_elf_symbol_text(&comp.elf_bytes, "utf8_high_ascii_scan").unwrap();
        assert_eq!(ext.bytes, comp.text_bytes);
        // >8 distinct high nibbles fails closed with E_AVX512_HIGH_NIBBLE_LIMIT
        let too_many_hi: Vec<u8> = (0u8..9u8).map(|hi| hi << 4).collect();
        assert_eq!(
            synthesize_avx512_nibble_lut(&too_many_hi).unwrap_err().code,
            "E_AVX512_HIGH_NIBBLE_LIMIT"
        );
    }

    #[test]
    fn resp_index_avx512_emits_exact_proved_191_byte_pic_elf() {
        let lf_ssa = r#"fn resp_index_lf(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 {
  %count = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_lf = i64.eq %b, 10
    %has_room = i64.lt %acc, %max_offsets
    %do_write = i64.and %is_lf, %has_room
    %next_acc = if %do_write {
      buf.store %out_offsets, %acc, %i
      %acc1 = i64.add %acc, 1
      yield %acc1
    } else {
      yield %acc
    }
    yield %next_acc
  }
  ret %count
}
"#;
        let parsed = parse_pcc_mem_ssa_function(lf_ssa, "resp_index_lf").unwrap();
        let comp = compile_ssa_to_resp_index_avx512(&parsed).unwrap();
        assert_eq!(comp.delimiter_byte, 0x0A);
        assert_eq!(comp.text_bytes.len(), RESP_INDEX_AVX512_TEMPLATE_LEN);
        assert_eq!(
            comp.text_hex,
            "31c04885d20f8eb30000004885c90f8eaa00000041b80a00000062d27d487ac04531c94989d04983e0c0743b62b17f486f0c0f62f1754874c8c461fb93d14d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87464c4c2a8f3ca75e54983c1404d39c172c54989d04d29c8744c49c7c2ffffffff41bb400000004d29c3c442a3f7d2c4c1fb92d262b17fca6f0c0f62f1754a74c8c461fb93d14d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87407c4c2a8f3ca75e5c5f877c3"
        );
        let ext = extract_elf_symbol_text(&comp.elf_bytes, "resp_index_lf").unwrap();
        assert_eq!(ext.bytes, comp.text_bytes);

        // Parameterized delimiter byte ('\r' = 13) patches byte 0x16 cleanly
        let cr_ssa = lf_ssa.replace("resp_index_lf", "resp_index_cr").replace("10", "13");
        let parsed_cr = parse_pcc_mem_ssa_function(&cr_ssa, "resp_index_cr").unwrap();
        let comp_cr = compile_ssa_to_resp_index_avx512(&parsed_cr).unwrap();
        assert_eq!(comp_cr.delimiter_byte, 0x0D);
        assert_eq!(comp_cr.text_bytes[RESP_INDEX_AVX512_OFFSET_DELIM], 0x0D);
    }
}
