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
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::nssa_call_emit::{build_pic_elf64_so_bytes, ensure_or, ExportedTextSymbol};
use crate::x86_typed::{
    AluOp, Avx2TypedInst, BranchRelaxPolicy, CondCode, DispKind, Gpr, LabelId, MemWidth, Opmask,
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

fn ensure_ssa(
    cond: bool,
    code: &'static str,
    msg: impl FnOnce() -> String,
) -> Result<(), PccElfError> {
    ensure_or(cond, || PccElfError::new(code, msg()))
}

fn check_ssa_params(
    ssa_fn: &PccMemFunction,
    expected: &[PccMemParamKind],
    code: &'static str,
    msg: &'static str,
) -> Result<(), PccElfError> {
    let ok = ssa_fn.params.len() == expected.len()
        && ssa_fn
            .params
            .iter()
            .zip(expected)
            .all(|(p, k)| p.kind == *k);
    ensure_ssa(ok, code, || msg.to_string())
}

fn match_leading_buf_load_u8(
    stmt: &PccMemStmt,
    iter_var: usize,
    code: &'static str,
    msg: &'static str,
) -> Result<usize, PccElfError> {
    match stmt {
        PccMemStmt::BufLoadU8 { dst, base, idx }
            if *base == PccMemOperand::Var(0) && *idx == PccMemOperand::Var(iter_var) =>
        {
            Ok(*dst)
        }
        _ => Err(PccElfError::new(code, msg)),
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
            ensure_ssa(
                !forbidden_vars.contains(id),
                "E_AVX2_UNSUPPORTED_SSA",
                || {
                    format!(
                    "byte-class predicate may not depend on loop index/bound/accumulator/buffer var %{id}"
                )
                },
            )?;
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
    const ERR: &str = "E_AVX2_UNSUPPORTED_SSA";
    ensure_ssa(ssa_fn.params.len() == 3, ERR, || {
        format!(
            "AVX2 byte-class emitter expects 3 params (buf.u8, buf, i64), got {}",
            ssa_fn.params.len()
        )
    })?;
    check_ssa_params(
        ssa_fn,
        &[
            PccMemParamKind::BufU8,
            PccMemParamKind::BufWord64,
            PccMemParamKind::I64,
        ],
        ERR,
        "AVX2 byte-class emitter requires signature (buf.u8 %input, buf %out_stats, %n: i64) -> i64",
    )?;

    // Locate the single top-level ForLoop (allowing optional pure constant setup statements before it).
    let loop_idx = ssa_fn
        .stmts
        .iter()
        .position(|s| matches!(s, PccMemStmt::ForLoop { .. }))
        .ok_or_else(|| {
            PccElfError::new(
                ERR,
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

    ensure_ssa(*bound == PccMemOperand::Var(2), ERR, || {
        "AVX2 byte-class scanner loop bound must be the third parameter `%n`".to_string()
    })?;
    ensure_ssa(
        acc_inits.len() == 1 && acc_yields.len() == 1 && final_dsts.len() == 1,
        ERR,
        || "AVX2 byte-class scanner loop must have exactly 1 scalar accumulator".to_string(),
    )?;
    let (acc_var, acc_init) = &acc_inits[0];
    ensure_ssa(*acc_init == PccMemOperand::Imm(0), ERR, || {
        "AVX2 byte-class scanner accumulator must be initialized to 0".to_string()
    })?;
    let final_cnt_var = final_dsts[0];

    // Verify post-loop epilogue is exactly `buf.store %out_stats, 0, %cnt` + `ret %cnt`.
    ensure_ssa(post_stmts.len() == 1, ERR, || {
        "AVX2 byte-class scanner epilogue must consist solely of `buf.store %out_stats, 0, %cnt`"
            .to_string()
    })?;
    ensure_ssa(
        matches!(
            &post_stmts[0],
            PccMemStmt::BufStore { base, idx, val }
                if *base == PccMemOperand::Var(1)
                    && *idx == PccMemOperand::Imm(0)
                    && *val == PccMemOperand::Var(final_cnt_var)
        ),
        ERR,
        || "AVX2 byte-class scanner epilogue must store final count to `out_stats[0]`".to_string(),
    )?;
    ensure_ssa(ssa_fn.ret == PccMemOperand::Var(final_cnt_var), ERR, || {
        "AVX2 byte-class scanner must return the final loop accumulator `%cnt`".to_string()
    })?;

    // Verify loop body structure:
    //   first statement: `%b = buf.load.u8 %input, %i`
    //   middle statements: pure byte predicate ops (no memory, no loops, no dependence on %i/%n/%acc)
    //   last statement: `%next = i64.add %acc, %hit` (or swapped) matching `acc_yields[0]`
    ensure_ssa(body.len() >= 2, ERR, || {
        "AVX2 byte-class scanner loop body must contain byte load and accumulation".to_string()
    })?;
    let byte_var = match_leading_buf_load_u8(
        &body[0],
        *iter_var,
        ERR,
        "AVX2 byte-class scanner loop body must start with `buf.load.u8 %input, %i`",
    )?;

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

struct RawNibbleLutTables {
    canonical: Vec<u8>,
    lo_tbl: [u8; 16],
    hi_tbl: [u8; 16],
    scalar_masks: [u64; 4],
}

fn synthesize_nibble_lut_tables(
    matched_bytes: &[u8],
    hi_nibble_cap: u8,
    check_err_code: &'static str,
    check_label: &'static str,
) -> Result<RawNibbleLutTables, PccElfError> {
    let mut canonical: Vec<u8> = matched_bytes.to_vec();
    canonical.sort_unstable();
    canonical.dedup();

    if hi_nibble_cap == 4 {
        for &b in &canonical {
            ensure_ssa(b < 64, "E_AVX2_BYTE_CLASS_RANGE", || {
                format!(
                    "byte 0x{b:02x} ({b}) >= 64 cannot be represented in 64-bit scalar tail bitmask"
                )
            })?;
        }
    }

    // Assign sequential bit masks (0x01..0x80) to each present high nibble `0..hi_nibble_cap`.
    // For K1 (`{10, 13, 36, 42, 43, 45, 58}` -> high nibbles `{0, 2, 3}`), this yields
    // `hi_tbl[0..4] = [0x01, 0x00, 0x02, 0x04]` matching `X86_64Avx2Sem.k1Avx2Bytes` byte-for-byte!
    let mut hi_tbl = [0u8; 16];
    let mut next_bit: u8 = 0;
    for hi in 0u8..hi_nibble_cap {
        if canonical.iter().any(|&b| (b >> 4) == hi) {
            ensure_ssa(next_bit < 8, "E_AVX512_HIGH_NIBBLE_LIMIT", || {
                "byte-class scanner spans > 8 distinct high nibbles (exceeds 8-bit 2-nibble vpshufb LUT capacity)"
                    .to_string()
            })?;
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
        let simd_hit = (lo_tbl[(b & 0x0F) as usize] & hi_tbl[(b >> 4) as usize]) != 0;
        let scalar_hit = if hi_nibble_cap == 4 {
            b < 64 && ((scalar_masks[0] >> u32::from(b)) & 1) != 0
        } else {
            ((scalar_masks[(b >> 6) as usize] >> u32::from(b & 63)) & 1) != 0
        };
        ensure_ssa(
            simd_hit == expected && scalar_hit == expected,
            check_err_code,
            || {
                format!(
                "internal {check_label} LUT self-check failed on byte 0x{b:02x}: expected={expected}, simd={simd_hit}, scalar={scalar_hit}"
            )
            },
        )?;
    }

    Ok(RawNibbleLutTables {
        canonical,
        lo_tbl,
        hi_tbl,
        scalar_masks,
    })
}

fn split_u128_le_u64s(tbl: &[u8; 16]) -> (u64, u64) {
    (
        u64::from_le_bytes(tbl[0..8].try_into().unwrap()),
        u64::from_le_bytes(tbl[8..16].try_into().unwrap()),
    )
}

/// Synthesizes the exact 2-nibble `vpshufb` LUT (`lo_tbl[16]`, `hi_tbl[4]`) and 64-bit scalar
/// tail bitmask for any subset `matched_bytes ⊆ 0..64`, and exhaustively verifies on ALL 256 `u8`
/// values that both the AVX2 LUT and scalar bitmask match `matched_bytes` identically.
pub fn synthesize_avx2_nibble_lut(matched_bytes: &[u8]) -> Result<Avx2NibbleLutSpec, PccElfError> {
    let raw =
        synthesize_nibble_lut_tables(matched_bytes, 4, "E_AVX2_LUT_SYNTHESIS_FAILED", "avx2")?;
    let (lo_tbl_lo64, lo_tbl_hi64) = split_u128_le_u64s(&raw.lo_tbl);
    let hi_tbl: [u8; 4] = raw.hi_tbl[0..4].try_into().unwrap();
    let hi_tbl_u32 = u32::from_le_bytes(hi_tbl);

    Ok(Avx2NibbleLutSpec {
        matched_bytes: raw.canonical,
        lo_tbl: raw.lo_tbl,
        hi_tbl,
        lo_tbl_lo64,
        lo_tbl_hi64,
        hi_tbl_u32,
        scalar_mask: raw.scalar_masks[0],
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
pub type EmitAvx512PccArgs = EmitAvx2PccArgs;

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
    let raw = synthesize_nibble_lut_tables(
        matched_bytes,
        16,
        "E_AVX512_LUT_SYNTHESIS_FAILED",
        "full-u8",
    )?;
    let (lo_tbl_lo64, lo_tbl_hi64) = split_u128_le_u64s(&raw.lo_tbl);
    let (hi_tbl_lo64, hi_tbl_hi64) = split_u128_le_u64s(&raw.hi_tbl);

    Ok(Avx512NibbleLutSpec {
        matched_bytes: raw.canonical,
        lo_tbl: raw.lo_tbl,
        hi_tbl: raw.hi_tbl,
        lo_tbl_lo64,
        lo_tbl_hi64,
        hi_tbl_lo64,
        hi_tbl_hi64,
        scalar_masks: raw.scalar_masks,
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

fn emit_load_xmm_u128(
    asm: &mut TypedAsmProgram<Avx2TypedInst>,
    dst: Xmm,
    tmp: Xmm,
    lo64: u64,
    hi64: u64,
) {
    asm.push(Avx2TypedInst::base(RegAllocInst::MovImm64 {
        dst: Gpr::Rcx,
        imm: lo64,
    }));
    asm.push(Avx2TypedInst::VmovqFromGpr64 { dst, src: Gpr::Rcx });
    asm.push(Avx2TypedInst::base(RegAllocInst::MovImm64 {
        dst: Gpr::Rcx,
        imm: hi64,
    }));
    asm.push(Avx2TypedInst::VmovqFromGpr64 {
        dst: tmp,
        src: Gpr::Rcx,
    });
    asm.push(Avx2TypedInst::VpunpcklqdqXmm {
        dst,
        src1: dst,
        src2: tmp,
    });
}

fn emit_avx512_nibble_lut_chunk(
    asm: &mut TypedAsmProgram<Avx2TypedInst>,
    load_mask: Option<(Opmask, bool)>,
    test_mask: Option<Opmask>,
) {
    use Avx2TypedInst as I;
    asm.push(I::Vmovdqu8ZmmLoadIdx {
        dst: Zmm::Zmm4,
        base: Gpr::Rdi,
        idx: Gpr::R8,
        mask: load_mask,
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
        dst: Opmask::K1,
        src1: Zmm::Zmm5,
        src2: Zmm::Zmm4,
        mask: test_mask,
    });
    asm.push(I::KmovqToGpr {
        dst: Gpr::R9,
        src: Opmask::K1,
    });
    asm.push(I::Popcnt64 {
        dst: Gpr::R9,
        src: Gpr::R9,
    });
    asm.push(I::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::Rax,
        src: Gpr::R9,
    }));
}

fn emit_store_rax_ret(asm: &mut TypedAsmProgram<Avx2TypedInst>) {
    asm.push(Avx2TypedInst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rsi,
        disp: DispKind::Zero,
        src: Gpr::Rax,
    }));
    asm.push(Avx2TypedInst::base(RegAllocInst::Ret));
}

fn build_avx512_nibble_lut_program(lut: &Avx512NibbleLutSpec) -> TypedAsmProgram<Avx2TypedInst> {
    use AluOp as A;
    use Avx2TypedInst as I;
    use CondCode as CC;
    use Gpr as R;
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

    // Load 16-byte lo_tbl and hi_tbl into all four 128-bit lanes of zmm1 and zmm2
    emit_load_xmm_u128(
        &mut asm,
        Xmm::Xmm1,
        Xmm::Xmm2,
        lut.lo_tbl_lo64,
        lut.lo_tbl_hi64,
    );
    asm.push(I::Vshufi64x2Zmm {
        dst: Zmm::Zmm1,
        src1: Zmm::Zmm1,
        src2: Zmm::Zmm1,
        imm8: 0,
    });
    emit_load_xmm_u128(
        &mut asm,
        Xmm::Xmm2,
        Xmm::Xmm3,
        lut.hi_tbl_lo64,
        lut.hi_tbl_hi64,
    );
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
    emit_avx512_nibble_lut_chunk(&mut asm, None, None);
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
    asm.push(I::base(RI::MovImm32Z { dst: R::R9, imm: 1 }));
    asm.push(I::base(RI::ShiftCl {
        op: SH::Shl,
        dst: R::R9,
    }));
    asm.push(I::DecReg(R::R9));
    asm.push(I::KmovqFromGpr {
        dst: K::K2,
        src: R::R9,
    });
    emit_avx512_nibble_lut_chunk(&mut asm, Some((K::K2, true)), Some(K::K2));

    asm.bind_label(l_done);
    asm.push(I::Superopt(SI::Vzeroupper));

    asm.bind_label(l_store_ret);
    emit_store_rax_ret(&mut asm);
    asm
}

fn build_avx2_nibble_lut_program(lut: &Avx2NibbleLutSpec) -> TypedAsmProgram<Avx2TypedInst> {
    use AluOp as A;
    use Avx2TypedInst as I;
    use CondCode as CC;
    use Gpr as R;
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
    emit_load_xmm_u128(
        &mut asm,
        Xmm::Xmm1,
        Xmm::Xmm2,
        lut.lo_tbl_lo64,
        lut.lo_tbl_hi64,
    );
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
    emit_store_rax_ret(&mut asm);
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

/// Packages standalone PIC x86_64 `.text` bytes into a clean `-nostdlib` ELF64 `ET_DYN` shared
/// object exposing global `STT_FUNC` symbol `fn_name`, passing 100% of `pcc_elf::extract_elf_symbol_text`
/// loader-view ELF64 hardening checks (`PT_LOAD(R/RX/RW)`, `PT_DYNAMIC`, non-exec `PT_GNU_STACK`,
/// `DT_SYMTAB == SHT_DYNSYM`, zero relocations, zero `DT_NEEDED`, zero `W+X`).
pub fn package_pic_text_as_elf64_so(
    fn_name: &str,
    text_bytes: &[u8],
) -> Result<Vec<u8>, PccElfError> {
    validate_carrier_fn_name(fn_name)?;
    ensure_ssa(
        !text_bytes.is_empty() && text_bytes.len() <= 4096,
        "E_AVX2_ELF_PACKAGE",
        || {
            format!(
                "invalid standalone PIC .text size {} (expected 1..=4096)",
                text_bytes.len()
            )
        },
    )?;
    let sym = ExportedTextSymbol {
        name: fn_name.to_string(),
        offset_in_text: 0,
        size: text_bytes.len(),
    };
    build_pic_elf64_so_bytes(&[sym], text_bytes)
        .map_err(|msg| PccElfError::new("E_AVX2_ELF_PACKAGE", msg))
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

fn emit_resp_index_bits_loop(
    asm: &mut TypedAsmProgram<Avx2TypedInst>,
    bits_lbl: LabelId,
    done_lbl: LabelId,
) {
    use Avx2TypedInst as I;
    asm.bind_label(bits_lbl);
    asm.push(I::Tzcnt64 {
        dst: Gpr::R11,
        src: Gpr::R10,
    });
    asm.push(I::base(RegAllocInst::AluRR {
        op: AluOp::Add,
        dst: Gpr::R11,
        src: Gpr::R9,
    }));
    asm.push(I::StoreMemIdxScale8 {
        base: Gpr::Rsi,
        idx: Gpr::Rax,
        src: Gpr::R11,
    });
    asm.push(I::base(RegAllocInst::IncReg(Gpr::Rax)));
    asm.push(I::base(RegAllocInst::CmpRR {
        lhs: Gpr::Rax,
        rhs: Gpr::Rcx,
    }));
    asm.jcc(CondCode::Eq, done_lbl);
    asm.push(I::Blsr64 {
        dst: Gpr::R10,
        src: Gpr::R10,
    });
    asm.jcc(CondCode::Ne, bits_lbl);
}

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

    emit_resp_index_bits_loop(&mut asm, l_vec_bits, l_done);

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

    emit_resp_index_bits_loop(&mut asm, l_tail_bits, l_done);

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
pub type EmitRespIndexPccArgs = EmitAvx2PccArgs;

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

fn match_bin_stmt(
    stmt: &PccMemStmt,
    expected_op: PccMemBinOp,
    pred: impl FnOnce(&PccMemOperand, &PccMemOperand) -> bool,
    code: &'static str,
    msg: &'static str,
) -> Result<usize, PccElfError> {
    match stmt {
        PccMemStmt::Bin { dst, op, lhs, rhs } if *op == expected_op && pred(lhs, rhs) => Ok(*dst),
        _ => Err(PccElfError::new(code, msg)),
    }
}

/// Extracts the single target delimiter byte `d ∈ 0..=255` from a parsed Noble `.nssa`
/// delimiter/offset indexer program (`(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64`).
pub fn extract_delimiter_indexer_byte_from_ssa(ssa_fn: &PccMemFunction) -> Result<u8, PccElfError> {
    const ERR: &str = "E_AVX512_UNSUPPORTED_SSA";
    check_ssa_params(
        ssa_fn,
        &[
            PccMemParamKind::BufU8,
            PccMemParamKind::BufWord64,
            PccMemParamKind::I64,
            PccMemParamKind::I64,
        ],
        ERR,
        "resp-index emitter requires signature (buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64",
    )?;
    ensure_ssa(ssa_fn.stmts.len() == 1, ERR, || {
        "resp-index emitter requires a single top-level counted iterate loop".to_string()
    })?;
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
            ERR,
            "resp-index top-level statement must be an iterate loop",
        ));
    };
    ensure_ssa(
        *bound == PccMemOperand::Var(2)
            && acc_inits.len() == 1
            && acc_yields.len() == 1
            && final_dsts.len() == 1
            && acc_inits[0].1 == PccMemOperand::Imm(0)
            && ssa_fn.ret == PccMemOperand::Var(final_dsts[0]),
        ERR,
        || {
            "resp-index loop must iterate %n with accumulator initialized to 0 and return final count"
                .to_string()
        },
    )?;
    let acc_var = acc_inits[0].0;
    ensure_ssa(body.len() == 5, ERR, || {
        "resp-index loop body must contain [buf.load.u8, i64.eq, i64.lt, i64.and, if]".to_string()
    })?;
    let byte_var = match_leading_buf_load_u8(
        &body[0],
        *iter_var,
        ERR,
        "resp-index loop body must begin with `buf.load.u8 %input, %i`",
    )?;
    let (is_delim_var, delim_val) = match &body[1] {
        PccMemStmt::Bin {
            dst,
            op: PccMemBinOp::Eq,
            lhs,
            rhs,
        } => {
            let other = if *lhs == PccMemOperand::Var(byte_var) {
                rhs
            } else if *rhs == PccMemOperand::Var(byte_var) {
                lhs
            } else {
                return Err(PccElfError::new(
                    ERR,
                    "resp-index second statement must test loaded byte equality",
                ));
            };
            match other {
                PccMemOperand::Imm(v) => (*dst, *v),
                _ => {
                    return Err(PccElfError::new(
                        ERR,
                        "resp-index delimiter comparison must compare against an immediate byte",
                    ));
                }
            }
        }
        _ => {
            return Err(PccElfError::new(
                ERR,
                "resp-index second statement must be `i64.eq %b, <delim>`",
            ));
        }
    };
    ensure_ssa((0..=255).contains(&delim_val), ERR, || {
        format!("resp-index delimiter immediate {delim_val} outside valid u8 range [0, 255]")
    })?;
    let has_room_var = match_bin_stmt(
        &body[2],
        PccMemBinOp::Lt,
        |lhs, rhs| *lhs == PccMemOperand::Var(acc_var) && *rhs == PccMemOperand::Var(3),
        ERR,
        "resp-index third statement must be `i64.lt %acc, %max_offsets`",
    )?;
    let do_write_var = match_bin_stmt(
        &body[3],
        PccMemBinOp::And,
        |lhs, rhs| {
            (*lhs == PccMemOperand::Var(is_delim_var) && *rhs == PccMemOperand::Var(has_room_var))
                || (*lhs == PccMemOperand::Var(has_room_var)
                    && *rhs == PccMemOperand::Var(is_delim_var))
        },
        ERR,
        "resp-index fourth statement must be `i64.and %is_delim, %has_room`",
    )?;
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
            ensure_ssa(store_ok && inc_ok, ERR, || {
                "resp-index if-branch must store %i into out_offsets[%acc] and yield %acc + 1"
                    .to_string()
            })?;
        }
        _ => {
            return Err(PccElfError::new(
                ERR,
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

fn pcc_io_err(action: &str, path: &Path, err: std::io::Error) -> PccElfError {
    PccElfError::new(
        "E_PCC_IO",
        format!("failed {action} {}: {err}", path.display()),
    )
}

fn run_emit_pcc_pipeline<T>(
    args: &EmitAvx2PccArgs,
    elf_label: &str,
    compile: impl FnOnce(&PccMemFunction) -> Result<T, PccElfError>,
    elf_bytes: impl FnOnce(&T) -> &[u8],
) -> Result<(String, T), PccElfError> {
    validate_carrier_fn_name(&args.fn_name)?;
    let ssa_source = fs::read_to_string(&args.ssa_path)
        .map_err(|e| pcc_io_err("reading SSA", &args.ssa_path, e))?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let ssa_fn = parse_pcc_mem_ssa_function(&ssa_source, &args.fn_name)?;
    let compiled = compile(&ssa_fn)?;

    if let Some(parent) = args
        .out_elf_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
    {
        fs::create_dir_all(parent).map_err(|e| pcc_io_err("creating output dir", parent, e))?;
    }
    let write_action = format!("writing {elf_label}");
    fs::write(&args.out_elf_path, elf_bytes(&compiled))
        .map_err(|e| pcc_io_err(&write_action, &args.out_elf_path, e))?;
    Ok((ssa_blake3, compiled))
}

/// CLI entrypoint for `noble-gpu-lower emit-resp-index-pcc --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>`.
pub fn run_emit_resp_index_pcc(
    args: &EmitRespIndexPccArgs,
) -> Result<EmitRespIndexPccReceipt, PccElfError> {
    let (ssa_blake3, compiled) = run_emit_pcc_pipeline(
        args,
        "compiled resp-index AVX-512BW ELF",
        compile_ssa_to_resp_index_avx512,
        |c| &c.elf_bytes,
    )?;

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
    let (ssa_blake3, compiled) =
        run_emit_pcc_pipeline(args, "compiled AVX-512BW ELF", compile_ssa_to_avx512, |c| {
            &c.elf_bytes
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
        scalar_masks_hex: compiled.lut.scalar_masks.map(|m| format!("0x{m:016x}")),
    })
}

/// CLI entrypoint for `noble-gpu-lower emit-avx2-pcc --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>`.
pub fn run_emit_avx2_pcc(args: &EmitAvx2PccArgs) -> Result<EmitAvx2PccReceipt, PccElfError> {
    let (ssa_blake3, compiled) =
        run_emit_pcc_pipeline(args, "compiled AVX2 ELF", compile_ssa_to_avx2, |c| {
            &c.elf_bytes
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
