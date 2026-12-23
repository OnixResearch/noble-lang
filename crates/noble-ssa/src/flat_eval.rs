#![forbid(unsafe_code)]
//! Bounded, zero-`BTreeMap`, flat-region reference evaluator for leaf `StoreWorldSsaProgram`s.
//!
//! Shared as the single canonical flat-region StoreWorld AST evaluator across untrusted
//! `noble-lower` (`self_evolving_passes`) and `noble-tools` (`self_dogfood_gate`), eliminating
//! duplicated AST interpreters while enforcing strict per-region bounds and read-only protection.

use core::fmt;

pub use noble_ssa_ast::{
    parse_store_world_ssa as parse_store_world_ast, LoadWidth, ScalarBinOp, StoreWidth,
    StoreWorldSsaProgram as FlatStoreWorldProgram, StoreWorldStmt,
};

pub const E_FLAT_EVAL_OOB: &str = "E_NSSA_EVAL_OOB";
pub const E_FLAT_EVAL_RO_WRITE: &str = "E_NSSA_EVAL_RO_WRITE";
pub const E_FLAT_EVAL_SLOT: &str = "E_NSSA_EVAL_SLOT";
pub const E_FLAT_EVAL_LAYOUT: &str = "E_NSSA_EVAL_LAYOUT";
pub const E_FLAT_EVAL_ARITY: &str = "E_NSSA_EVAL_ARITY";
pub const E_FLAT_EVAL_LOOP_CAP: &str = "E_NSSA_EVAL_LOOP_CAP";
pub const E_FLAT_EVAL_UNSUPPORTED_CALL: &str = "E_NSSA_EVAL_UNSUPPORTED_CALL";
pub const E_FLAT_EVAL_BREAK_OUTSIDE_LOOP: &str = "E_SW_BREAK_OUTSIDE_LOOP";

/// Structured fail-closed error returned by [`eval_store_world_ast_flat_regions`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatEvalError {
    pub code: &'static str,
    pub message: String,
}

impl FlatEvalError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for FlatEvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for FlatEvalError {}

/// A single bounded memory region mapped into the leaf `.nssa` flat-region AST evaluator.
#[derive(Clone, Debug)]
pub struct FlatMemRegion {
    pub base: u64,
    pub writable: bool,
    pub bytes: Vec<u8>,
}

impl FlatMemRegion {
    pub fn read_only(base: u64, bytes: Vec<u8>) -> Self {
        Self {
            base,
            writable: false,
            bytes,
        }
    }

    pub fn writable(base: u64, bytes: Vec<u8>) -> Self {
        Self {
            base,
            writable: true,
            bytes,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlatLoopFlow {
    Continue,
    Break,
}

fn eval_scalar_binop(op: ScalarBinOp, a: u64, b: u64) -> u64 {
    match op {
        ScalarBinOp::Add => a.wrapping_add(b),
        ScalarBinOp::Sub => a.wrapping_sub(b),
        ScalarBinOp::Mul => a.wrapping_mul(b),
        ScalarBinOp::Band => a & b,
        ScalarBinOp::Bor => a | b,
        ScalarBinOp::Bxor => a ^ b,
        ScalarBinOp::Shl => a.wrapping_shl(u32::from((b & 63).to_le_bytes()[0])),
        ScalarBinOp::Shr => a.wrapping_shr(u32::from((b & 63).to_le_bytes()[0])),
        ScalarBinOp::Eq => u64::from(a == b),
        ScalarBinOp::Ne => u64::from(a != b),
        ScalarBinOp::Ult => u64::from(a < b),
        ScalarBinOp::Ule => u64::from(a <= b),
        ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
        ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
    }
}

fn region_read_bytes(
    regions: &[FlatMemRegion],
    addr: u64,
    len: usize,
) -> Result<[u8; 8], FlatEvalError> {
    let len_u64 = u64::try_from(len).map_err(|_| {
        FlatEvalError::new(E_FLAT_EVAL_OOB, "load width exceeds u64 address space")
    })?;
    let end_addr = addr.checked_add(len_u64).ok_or_else(|| {
        FlatEvalError::new(
            E_FLAT_EVAL_OOB,
            format!("load at 0x{addr:x}+{len} overflows u64 address space"),
        )
    })?;
    for region in regions {
        let reg_len_u64 = u64::try_from(region.bytes.len()).unwrap_or(u64::MAX);
        if let Some(reg_end) = region.base.checked_add(reg_len_u64) {
            if addr >= region.base && end_addr <= reg_end {
                let off = usize::try_from(addr - region.base)
                    .map_err(|_| FlatEvalError::new(E_FLAT_EVAL_OOB, "offset exceeds usize"))?;
                let slice = region.bytes.get(off..off + len).ok_or_else(|| {
                    FlatEvalError::new(E_FLAT_EVAL_OOB, "region read slice out of bounds")
                })?;
                let mut buf = [0u8; 8];
                buf[..len].copy_from_slice(slice);
                return Ok(buf);
            }
        }
    }
    Err(FlatEvalError::new(
        E_FLAT_EVAL_OOB,
        format!("out-of-bounds {len}-byte load at 0x{addr:x}"),
    ))
}

fn region_write_bytes(
    regions: &mut [FlatMemRegion],
    addr: u64,
    data: &[u8],
) -> Result<(), FlatEvalError> {
    let len = data.len();
    let len_u64 = u64::try_from(len).map_err(|_| {
        FlatEvalError::new(E_FLAT_EVAL_OOB, "store width exceeds u64 address space")
    })?;
    let end_addr = addr.checked_add(len_u64).ok_or_else(|| {
        FlatEvalError::new(
            E_FLAT_EVAL_OOB,
            format!("store at 0x{addr:x}+{len} overflows u64 address space"),
        )
    })?;
    for region in regions {
        let reg_len_u64 = u64::try_from(region.bytes.len()).unwrap_or(u64::MAX);
        if let Some(reg_end) = region.base.checked_add(reg_len_u64) {
            if addr >= region.base && end_addr <= reg_end {
                if !region.writable {
                    return Err(FlatEvalError::new(
                        E_FLAT_EVAL_RO_WRITE,
                        format!("forbidden store to read-only region at 0x{addr:x}"),
                    ));
                }
                let off = usize::try_from(addr - region.base)
                    .map_err(|_| FlatEvalError::new(E_FLAT_EVAL_OOB, "offset exceeds usize"))?;
                let dst = region.bytes.get_mut(off..off + len).ok_or_else(|| {
                    FlatEvalError::new(E_FLAT_EVAL_OOB, "region write slice out of bounds")
                })?;
                dst.copy_from_slice(data);
                return Ok(());
            }
        }
    }
    Err(FlatEvalError::new(
        E_FLAT_EVAL_OOB,
        format!("out-of-bounds {len}-byte store at 0x{addr:x}"),
    ))
}

fn get_slot(slots: &[u64], idx: usize) -> Result<u64, FlatEvalError> {
    slots.get(idx).copied().ok_or_else(|| {
        FlatEvalError::new(
            E_FLAT_EVAL_SLOT,
            format!("SSA slot index {idx} out of bounds (len={})", slots.len()),
        )
    })
}

fn set_slot(slots: &mut [u64], idx: usize, val: u64) -> Result<(), FlatEvalError> {
    let slots_len = slots.len();
    let cell = slots.get_mut(idx).ok_or_else(|| {
        FlatEvalError::new(
            E_FLAT_EVAL_SLOT,
            format!("SSA slot index {idx} out of bounds (len={slots_len})"),
        )
    })?;
    *cell = val;
    Ok(())
}

fn eval_stmt_flat(
    stmt: &StoreWorldStmt,
    slots: &mut [u64],
    regions: &mut [FlatMemRegion],
    max_for_iters: u64,
) -> Result<FlatLoopFlow, FlatEvalError> {
    match stmt {
        StoreWorldStmt::Nop => Ok(FlatLoopFlow::Continue),
        StoreWorldStmt::SetConst { dst, imm } => {
            set_slot(slots, *dst, *imm)?;
            Ok(FlatLoopFlow::Continue)
        }
        StoreWorldStmt::Copy { dst, src } => {
            let v = get_slot(slots, *src)?;
            set_slot(slots, *dst, v)?;
            Ok(FlatLoopFlow::Continue)
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let lv = get_slot(slots, *lhs)?;
            let rv = get_slot(slots, *rhs)?;
            set_slot(slots, *dst, eval_scalar_binop(*op, lv, rv))?;
            Ok(FlatLoopFlow::Continue)
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = get_slot(slots, *base)?.wrapping_add(get_slot(slots, *idx)?);
            let raw = region_read_bytes(regions, addr, width.byte_len())?;
            set_slot(slots, *dst, u64::from_le_bytes(raw))?;
            Ok(FlatLoopFlow::Continue)
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let n = width.byte_len();
            let addr = get_slot(slots, *base)?.wrapping_add(get_slot(slots, *idx)?);
            let raw = region_read_bytes(regions, addr, n)?;
            let mut acc = 0u64;
            for &b in &raw[..n] {
                acc = (acc << 8) | u64::from(b);
            }
            set_slot(slots, *dst, acc)?;
            Ok(FlatLoopFlow::Continue)
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = get_slot(slots, *base)?.wrapping_add(get_slot(slots, *idx)?);
            let le = get_slot(slots, *val)?.to_le_bytes();
            region_write_bytes(regions, addr, &le[..n])?;
            Ok(FlatLoopFlow::Continue)
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = get_slot(slots, *base)?.wrapping_add(get_slot(slots, *idx)?);
            let be = get_slot(slots, *val)?.to_be_bytes();
            region_write_bytes(regions, addr, &be[8 - n..8])?;
            Ok(FlatLoopFlow::Continue)
        }
        StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash,
            args: _,
        } => Err(FlatEvalError::new(
            E_FLAT_EVAL_UNSUPPORTED_CALL,
            format!("leaf evaluator does not support built-in call `#{callee_hash}`"),
        )),
        StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash,
            args: _,
        } => Err(FlatEvalError::new(
            E_FLAT_EVAL_UNSUPPORTED_CALL,
            format!("leaf evaluator does not support call_sw `#{callee_hash}`"),
        )),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if get_slot(slots, *cond)? != 0 {
                eval_stmt_flat(then_body, slots, regions, max_for_iters)
            } else {
                eval_stmt_flat(else_body, slots, regions, max_for_iters)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = get_slot(slots, *count_slot)?;
            if cnt > max_for_iters {
                return Err(FlatEvalError::new(
                    E_FLAT_EVAL_LOOP_CAP,
                    format!("for loop trip count {cnt} exceeds cap {max_for_iters}"),
                ));
            }
            set_slot(slots, *iter_slot, 0)?;
            for i in 0..cnt {
                match eval_stmt_flat(body, slots, regions, max_for_iters)? {
                    FlatLoopFlow::Continue => {
                        set_slot(slots, *iter_slot, i.wrapping_add(1))?;
                    }
                    FlatLoopFlow::Break => break,
                }
            }
            Ok(FlatLoopFlow::Continue)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if get_slot(slots, *cond_slot)? != 0 {
                Ok(FlatLoopFlow::Break)
            } else {
                Ok(FlatLoopFlow::Continue)
            }
        }
        StoreWorldStmt::Pair(a, b) => match eval_stmt_flat(a, slots, regions, max_for_iters)? {
            FlatLoopFlow::Continue => eval_stmt_flat(b, slots, regions, max_for_iters),
            FlatLoopFlow::Break => Ok(FlatLoopFlow::Break),
        },
    }
}

/// Evaluate a parsed leaf [`FlatStoreWorldProgram`] over explicitly bounded flat memory regions.
pub fn eval_store_world_ast_flat_regions(
    prog: &FlatStoreWorldProgram,
    args: &[u64],
    regions: &mut [FlatMemRegion],
    max_for_iters: u64,
) -> Result<u64, FlatEvalError> {
    if prog.num_slots() < prog.arity().max(args.len()) || prog.ret_slot() >= prog.num_slots() {
        return Err(FlatEvalError::new(
            E_FLAT_EVAL_LAYOUT,
            format!(
                "invalid slot layout for `{}` (arity={}, num_slots={}, ret_slot={})",
                prog.fn_name(),
                prog.arity(),
                prog.num_slots(),
                prog.ret_slot()
            ),
        ));
    }
    if prog.arity() > args.len() {
        return Err(FlatEvalError::new(
            E_FLAT_EVAL_ARITY,
            format!(
                "{}-arg evaluator cannot invoke `{}` with arity {}",
                args.len(),
                prog.fn_name(),
                prog.arity()
            ),
        ));
    }
    let mut slots = vec![0u64; prog.num_slots()];
    let copy_len = prog.arity().min(args.len());
    slots[..copy_len].copy_from_slice(&args[..copy_len]);
    match eval_stmt_flat(prog.body(), &mut slots, regions, max_for_iters)? {
        FlatLoopFlow::Continue => get_slot(&slots, prog.ret_slot()),
        FlatLoopFlow::Break => Err(FlatEvalError::new(
            E_FLAT_EVAL_BREAK_OUTSIDE_LOOP,
            "break_if escaped top-level StoreWorld body outside any `for` loop",
        )),
    }
}
