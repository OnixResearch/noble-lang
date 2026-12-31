use std::collections::BTreeMap;
use std::path::PathBuf;

use noble_tools::valence_bridge::MAX_GUARD_NSSA_BYTES;

use super::common::*;
use super::store_ablate_reflect::format_utc_timestamp_now;

struct PromoteCalleeResolver<'a> {
    callee: &'a noble_ssa_ast::StoreWorldSsaProgram,
}

fn promote_unsupported_builtin_err(hash_selector: &str) -> noble_ssa_ast::AstError {
    noble_ssa_ast::AstError::new(
        "E_PROMOTE_UNSUPPORTED_BUILTIN",
        format!("unexpected builtin call `#{hash_selector}` during store promote"),
    )
}

impl noble_ssa_ast::CalleeLookup for PromoteCalleeResolver<'_> {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        _arity: usize,
        _callee_idx: usize,
    ) -> Result<noble_ssa_ast::ResolvedBuiltinCallee, noble_ssa_ast::AstError> {
        Err(promote_unsupported_builtin_err(hash_selector))
    }

    fn resolve_sw(
        &self,
        hash_selector: &str,
        arity: usize,
        callee_idx: usize,
    ) -> Result<noble_ssa_ast::ResolvedSwTarget, noble_ssa_ast::AstError> {
        let sel = hash_selector.trim();
        let ensure_ast = |ok: bool, code: &'static str, msg: String| {
            ok.then_some(())
                .ok_or_else(|| noble_ssa_ast::AstError::new(code, msg))
        };
        ensure_ast(
            sel == self.callee.ssa_blake3(),
            "E_PROMOTE_CALLEE_HASH_MISMATCH",
            format!(
                "promoted call_sw target `#{sel}` does not match callee `{}` ssa_blake3 `{}`",
                self.callee.fn_name(),
                self.callee.ssa_blake3()
            ),
        )?;
        ensure_ast(
            arity == self.callee.arity(),
            "E_SW_CALLEE_ARITY_MISMATCH",
            format!(
                "promoted call_sw to `{}` passes {arity} args, callee expects {}",
                self.callee.fn_name(),
                self.callee.arity()
            ),
        )?;
        Ok(noble_ssa_ast::ResolvedSwTarget::V2Import(
            noble_ssa_ast::ResolvedSwImport {
                callee_idx,
                diagnostic_label: self.callee.fn_name().to_string(),
                import_id_hex: self.callee.ssa_blake3_hex().clone(),
                depth: self.callee.depth(),
                arity: self.callee.arity(),
                static_stack_bytes: self.callee.static_stack_bound_bytes(),
                entry_pre: self.callee.entry_pre().clone(),
            },
        ))
    }
}

struct PromoteMemRegion {
    base: u64,
    bytes: Vec<u8>,
}

impl PromoteMemRegion {
    fn new(base: u64, len: usize) -> Self {
        Self {
            base,
            bytes: vec![0u8; len],
        }
    }

    fn contains_range(&self, addr: u64, len: u64) -> bool {
        let Some(end) = addr.checked_add(len) else {
            return false;
        };
        let reg_len = u64::try_from(self.bytes.len()).unwrap_or(u64::MAX);
        let Some(reg_end) = self.base.checked_add(reg_len) else {
            return false;
        };
        addr >= self.base && end <= reg_end
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PromoteLoopFlow {
    Continue,
    Break,
}

fn find_promote_region_offset(
    regions: &[PromoteMemRegion],
    addr: u64,
    len: usize,
    op_name: &str,
) -> Result<(usize, usize), CliError> {
    let len_u64 = u64::try_from(len)
        .map_err(|_| CliError::fail("E_PROMOTE_EVAL_OOB", format!("{op_name} width overflow")))?;
    let end = addr.checked_add(len_u64).ok_or_else(|| {
        CliError::fail("E_PROMOTE_EVAL_OOB", format!("{op_name} address overflow"))
    })?;
    for (idx, reg) in regions.iter().enumerate() {
        let reg_len = u64::try_from(reg.bytes.len()).unwrap_or(u64::MAX);
        if let Some(reg_end) = reg.base.checked_add(reg_len) {
            if addr >= reg.base && end <= reg_end {
                let off = usize::try_from(addr - reg.base)
                    .map_err(|_| CliError::fail("E_PROMOTE_EVAL_OOB", "offset overflow"))?;
                return Ok((idx, off));
            }
        }
    }
    Err(CliError::fail(
        "E_PROMOTE_EVAL_OOB",
        format!("out-of-bounds {len}-byte {op_name} at 0x{addr:x}"),
    ))
}

fn promote_mem_read(
    regions: &[PromoteMemRegion],
    addr: u64,
    len: usize,
) -> Result<[u8; 8], CliError> {
    let (idx, off) = find_promote_region_offset(regions, addr, len, "load")?;
    let slice = regions[idx]
        .bytes
        .get(off..off + len)
        .ok_or_else(|| CliError::fail("E_PROMOTE_EVAL_OOB", "read slice OOB"))?;
    let mut out = [0u8; 8];
    out[..len].copy_from_slice(slice);
    Ok(out)
}

fn promote_mem_write(
    regions: &mut [PromoteMemRegion],
    addr: u64,
    data: &[u8],
) -> Result<(), CliError> {
    let (idx, off) = find_promote_region_offset(regions, addr, data.len(), "store")?;
    let dst = regions[idx]
        .bytes
        .get_mut(off..off + data.len())
        .ok_or_else(|| CliError::fail("E_PROMOTE_EVAL_OOB", "write slice OOB"))?;
    dst.copy_from_slice(data);
    Ok(())
}

fn verify_diff_rc_and_ro_buf(
    label: &str,
    expected_rc: i64,
    orig_rc: u64,
    prom_rc: u64,
    orig_ro: &[u8],
    prom_ro: &[u8],
    ro_snapshot: &[u8],
    ro_label: &str,
) -> Result<(), CliError> {
    ensure_promote_return_eq(label, expected_rc, orig_rc, prom_rc)?;
    ensure_cli_ok(
        orig_ro == ro_snapshot && prom_ro == ro_snapshot,
        "E_PROMOTE_DIFFERENTIAL_MISMATCH",
        || format!("{label}: read-only {ro_label} was mutated"),
    )
}

fn promote_eval_binop(op: noble_ssa_ast::ScalarBinOp, a: u64, b: u64) -> u64 {
    use noble_ssa_ast::ScalarBinOp;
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

fn promote_eval_stmt(
    stmt: &noble_ssa_ast::StoreWorldStmt,
    slots: &mut [u64],
    regions: &mut [PromoteMemRegion],
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
    depth: usize,
) -> Result<PromoteLoopFlow, CliError> {
    use noble_ssa_ast::StoreWorldStmt;
    const MAX_PROMOTE_CALL_DEPTH: usize = 64;
    const MAX_PROMOTE_LOOP_ITERS: u64 = 1_000_000;

    let read_slot = |slots: &[u64], idx: usize| -> Result<u64, CliError> {
        slots
            .get(idx)
            .copied()
            .ok_or_else(|| CliError::fail("E_PROMOTE_EVAL_SLOT", format!("slot {idx} OOB")))
    };
    let write_slot = |slots: &mut [u64], idx: usize, val: u64| -> Result<(), CliError> {
        let cell = slots
            .get_mut(idx)
            .ok_or_else(|| CliError::fail("E_PROMOTE_EVAL_SLOT", format!("slot {idx} OOB")))?;
        *cell = val;
        Ok(())
    };

    match stmt {
        StoreWorldStmt::Nop => Ok(PromoteLoopFlow::Continue),
        StoreWorldStmt::SetConst { dst, imm } => {
            write_slot(slots, *dst, *imm)?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::Copy { dst, src } => {
            let v = read_slot(slots, *src)?;
            write_slot(slots, *dst, v)?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let a = read_slot(slots, *lhs)?;
            let b = read_slot(slots, *rhs)?;
            write_slot(slots, *dst, promote_eval_binop(*op, a, b))?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = read_slot(slots, *base)?.wrapping_add(read_slot(slots, *idx)?);
            let raw = promote_mem_read(regions, addr, width.byte_len())?;
            write_slot(slots, *dst, u64::from_le_bytes(raw))?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let n = width.byte_len();
            let addr = read_slot(slots, *base)?.wrapping_add(read_slot(slots, *idx)?);
            let raw = promote_mem_read(regions, addr, n)?;
            let mut acc = 0u64;
            for b in &raw[..n] {
                acc = (acc << 8) | u64::from(*b);
            }
            write_slot(slots, *dst, acc)?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = read_slot(slots, *base)?.wrapping_add(read_slot(slots, *idx)?);
            let le = read_slot(slots, *val)?.to_le_bytes();
            promote_mem_write(regions, addr, &le[..n])?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = read_slot(slots, *base)?.wrapping_add(read_slot(slots, *idx)?);
            let be = read_slot(slots, *val)?.to_be_bytes();
            promote_mem_write(regions, addr, &be[8 - n..8])?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash,
            args: _,
        } => Err(CliError::fail(
            "E_PROMOTE_UNSUPPORTED_BUILTIN",
            format!("differential evaluator does not support builtin call `#{callee_hash}`"),
        )),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash,
            args,
        } => {
            if depth >= MAX_PROMOTE_CALL_DEPTH {
                return Err(CliError::fail(
                    "E_PROMOTE_EVAL_DEPTH",
                    "call_sw recursion depth limit exceeded",
                ));
            }
            let callee = callees.get(callee_hash.as_str()).copied().ok_or_else(|| {
                CliError::fail(
                    "E_PROMOTE_CALLEE_HASH_MISMATCH",
                    format!("call_sw callee `#{callee_hash}` missing from in-memory callee store"),
                )
            })?;
            let mut call_args = [0u64; 4];
            for (idx, slot_idx) in args.iter().take(4).enumerate() {
                call_args[idx] = read_slot(slots, *slot_idx)?;
            }
            // Enforce callee writable_const bounds & strict pairwise disjointness (zero aliasing).
            let mut spans: Vec<(u64, u64)> =
                Vec::with_capacity(callee.entry_pre().writable_const.len());
            for &(arg_idx, extent_len) in &callee.entry_pre().writable_const {
                let ptr = *call_args.get(arg_idx).ok_or_else(|| {
                    CliError::fail("E_PROMOTE_EVAL_OOB", "callee writable arg out of bounds")
                })?;
                if !regions.iter().any(|r| r.contains_range(ptr, extent_len)) {
                    return Err(CliError::fail(
                        "E_PROMOTE_EVAL_OOB",
                        format!(
                            "callee `{}` writable arg {arg_idx} [0x{ptr:x}..+{extent_len}) escapes caller regions",
                            callee.fn_name()
                        ),
                    ));
                }
                let end = ptr.checked_add(extent_len).ok_or_else(|| {
                    CliError::fail("E_PROMOTE_EVAL_OOB", "callee writable range overflow")
                })?;
                for &(prev_start, prev_end) in &spans {
                    if ptr < prev_end && prev_start < end {
                        return Err(CliError::fail(
                            "E_PROMOTE_ALIAS_VIOLATION",
                            format!(
                                "callee `{}` writable args overlap: [0x{ptr:x}..0x{end:x}) vs [0x{prev_start:x}..0x{prev_end:x})",
                                callee.fn_name()
                            ),
                        ));
                    }
                }
                spans.push((ptr, end));
            }
            let rv = promote_eval_prog(callee, call_args, regions, callees, depth + 1)?;
            write_slot(slots, *dst, rv)?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if read_slot(slots, *cond)? != 0 {
                promote_eval_stmt(then_body, slots, regions, callees, depth)
            } else {
                promote_eval_stmt(else_body, slots, regions, callees, depth)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = read_slot(slots, *count_slot)?;
            ensure_cli_ok(
                cnt <= MAX_PROMOTE_LOOP_ITERS,
                "E_PROMOTE_EVAL_LOOP_CAP",
                || format!("for loop trip count {cnt} exceeds cap {MAX_PROMOTE_LOOP_ITERS}"),
            )?;
            write_slot(slots, *iter_slot, 0)?;
            for i in 0..cnt {
                match promote_eval_stmt(body, slots, regions, callees, depth)? {
                    PromoteLoopFlow::Continue => {
                        write_slot(slots, *iter_slot, i.wrapping_add(1))?;
                    }
                    PromoteLoopFlow::Break => break,
                }
            }
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if read_slot(slots, *cond_slot)? != 0 {
                Ok(PromoteLoopFlow::Break)
            } else {
                Ok(PromoteLoopFlow::Continue)
            }
        }
        StoreWorldStmt::Pair(a, b) => match promote_eval_stmt(a, slots, regions, callees, depth)? {
            PromoteLoopFlow::Continue => promote_eval_stmt(b, slots, regions, callees, depth),
            PromoteLoopFlow::Break => Ok(PromoteLoopFlow::Break),
        },
    }
}

fn promote_eval_prog(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
    args: [u64; 4],
    regions: &mut [PromoteMemRegion],
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
    depth: usize,
) -> Result<u64, CliError> {
    if prog.num_slots() < prog.arity().max(4) || prog.ret_slot() >= prog.num_slots() {
        return Err(CliError::fail(
            "E_PROMOTE_EVAL_LAYOUT",
            format!("invalid slot layout in `{}`", prog.fn_name()),
        ));
    }
    let mut slots = vec![0u64; prog.num_slots()];
    let n = prog.arity().min(4);
    slots[..n].copy_from_slice(&args[..n]);
    match promote_eval_stmt(prog.body(), &mut slots, regions, callees, depth)? {
        PromoteLoopFlow::Continue => Ok(slots[prog.ret_slot()]),
        PromoteLoopFlow::Break => Err(CliError::fail(
            "E_PROMOTE_EVAL_BREAK",
            "break_if escaped top-level StoreWorld body",
        )),
    }
}

fn count_nssa_lines_and_non_ws_bytes(src: &str) -> (u64, u64) {
    let mut lines: u64 = 0;
    let mut non_ws: u64 = 0;
    for line in src.lines() {
        lines = lines.saturating_add(1);
        let code = strip_nssa_line_comment(line);
        let count = code.bytes().filter(|b| !b.is_ascii_whitespace()).count();
        non_ws = non_ws.saturating_add(u64::try_from(count).unwrap_or(0));
    }
    (lines, non_ws)
}

fn promoted_source_calls_exact_callee(
    promoted_src: &str,
    callee_name: &str,
    callee_ssa_blake3: &str,
) -> bool {
    let needle = format!("call_sw @{callee_name}#{callee_ssa_blake3}(");
    promoted_src
        .lines()
        .any(|line| strip_nssa_line_comment(line).contains(&needle))
}

fn blake3_kat_bytes(len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        out.push(u8::try_from(i % 251).unwrap_or(0));
    }
    out
}

fn run_blake3_streaming_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_INIT: u64 = 1;
    const OP_UPDATE: u64 = 2;
    const OP_FINALIZE: u64 = 3;
    const OP_XOF_BLOCK: u64 = 4;

    let orig_ctx_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(2048))
        .unwrap_or(2048);
    let prom_ctx_len = promoted
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(2304))
        .unwrap_or(2304);
    let io_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let cmp_ctx_len = orig_ctx_len.min(prom_ctx_len);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let assert_step_parity = |label: &str,
                              op: u64,
                              arg: u64,
                              orig_regions: &mut [PromoteMemRegion],
                              prom_regions: &mut [PromoteMemRegion]|
     -> Result<u64, CliError> {
        let orig_rc = promote_eval_prog(
            original,
            [CTX_BASE, IO_BASE, op, arg],
            orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [CTX_BASE, IO_BASE, op, arg],
            prom_regions,
            callees,
            0,
        )?;
        ensure_promote_eq(&orig_rc, &prom_rc, || {
            format!(
                "{label} op={op} arg={arg}: return mismatch (original={orig_rc}, promoted={prom_rc})"
            )
        })?;
        ensure_promote_eq(
            &orig_regions[0].bytes[..cmp_ctx_len],
            &prom_regions[0].bytes[..cmp_ctx_len],
            || format!("{label} op={op} arg={arg}: ctx state buffer [0..{cmp_ctx_len}) diverged"),
        )?;
        ensure_promote_eq(
            &orig_regions[1].bytes[..io_len],
            &prom_regions[1].bytes[..io_len],
            || format!("{label} op={op} arg={arg}: io buffer [0..{io_len}) diverged"),
        )?;
        Ok(prom_rc)
    };

    let mut vectors_checked: u64 = 0;

    // 1. Official BLAKE3 KAT lengths + 256-byte XOF parity vs BOTH original and Rust `blake3`.
    for len in [0usize, 1, 63, 64, 65, 1024, 1025, 2048, 4096] {
        let msg = blake3_kat_bytes(len);
        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];

        let label = format!("blake3_kat_len_{len}");
        let init_rc = assert_step_parity(&label, OP_INIT, 0, &mut orig_regions, &mut prom_regions)?;
        ensure_promote_eq(&init_rc, &0, || {
            format!("{label}: OP_INIT expected 0, got {init_rc}")
        })?;

        orig_regions[1].bytes[..len].copy_from_slice(&msg);
        prom_regions[1].bytes[..len].copy_from_slice(&msg);
        let len_u64 = u64::try_from(len).unwrap_or(0);
        let upd_rc = assert_step_parity(
            &label,
            OP_UPDATE,
            len_u64,
            &mut orig_regions,
            &mut prom_regions,
        )?;
        ensure_promote_eq(&upd_rc, &len_u64, || {
            format!("{label}: OP_UPDATE expected {len_u64}, got {upd_rc}")
        })?;

        let fin_rc =
            assert_step_parity(&label, OP_FINALIZE, 0, &mut orig_regions, &mut prom_regions)?;
        ensure_promote_eq(&fin_rc, &64, || {
            format!("{label}: OP_FINALIZE expected 64, got {fin_rc}")
        })?;

        let mut got_xof = [0u8; 256];
        got_xof[..64].copy_from_slice(&prom_regions[1].bytes[..64]);
        for blk_ctr in 0u64..4 {
            let xof_rc = assert_step_parity(
                &label,
                OP_XOF_BLOCK,
                blk_ctr,
                &mut orig_regions,
                &mut prom_regions,
            )?;
            ensure_promote_eq(&xof_rc, &64, || {
                format!("{label}: OP_XOF_BLOCK({blk_ctr}) expected 64, got {xof_rc}")
            })?;
            let off = usize::try_from(blk_ctr).unwrap_or(0) * 64;
            got_xof[off..off + 64].copy_from_slice(&prom_regions[1].bytes[..64]);
        }

        let mut expected_xof = [0u8; 256];
        let mut ref_hasher = blake3::Hasher::new();
        ref_hasher.update(&msg);
        ref_hasher.finalize_xof().fill(&mut expected_xof);
        ensure_promote_eq(&got_xof, &expected_xof, || {
            format!("{label}: 256-byte XOF diverged from reference rust blake3::Hasher")
        })?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    // 2. Irregular split-streaming across 64 B and 1024 B chunk boundaries.
    {
        let split_sizes: [usize; 9] = [0, 1, 63, 1, 959, 1, 1023, 1, 1024];
        let total_len: usize = split_sizes.iter().sum();
        let msg = blake3_kat_bytes(total_len);
        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let _ = assert_step_parity(
            "blake3_split_stream",
            OP_INIT,
            0,
            &mut orig_regions,
            &mut prom_regions,
        )?;
        let mut off = 0usize;
        for sz in split_sizes {
            orig_regions[1].bytes[..sz].copy_from_slice(&msg[off..off + sz]);
            prom_regions[1].bytes[..sz].copy_from_slice(&msg[off..off + sz]);
            let sz_u64 = u64::try_from(sz).unwrap_or(0);
            let _ = assert_step_parity(
                "blake3_split_stream",
                OP_UPDATE,
                sz_u64,
                &mut orig_regions,
                &mut prom_regions,
            )?;
            off += sz;
        }
        let _ = assert_step_parity(
            "blake3_split_stream",
            OP_FINALIZE,
            0,
            &mut orig_regions,
            &mut prom_regions,
        )?;
        let expected = blake3::hash(&msg);
        if &prom_regions[1].bytes[..32] != expected.as_bytes() {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                "blake3_split_stream: 32-byte digest diverged from reference rust blake3::hash",
            ));
        }
        vectors_checked = vectors_checked.saturating_add(1);
    }

    // 3. Negative error-path parity (unknown op, XOF before finalize, oversized UPDATE len).
    {
        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let _ = assert_step_parity(
            "blake3_err_init",
            OP_INIT,
            0,
            &mut orig_regions,
            &mut prom_regions,
        )?;
        for (label, op, arg) in [
            ("blake3_err_unknown_op", 99u64, 0u64),
            ("blake3_err_xof_unfinalized", OP_XOF_BLOCK, 0u64),
            ("blake3_err_update_oob", OP_UPDATE, 4097u64),
        ] {
            let _ = assert_step_parity(label, op, arg, &mut orig_regions, &mut prom_regions)?;
            vectors_checked = vectors_checked.saturating_add(1);
        }
    }

    Ok(vectors_checked)
}

fn run_generic_store_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();
    let mut vectors_checked: u64 = 0;

    for vec_idx in 0u64..8 {
        let mut orig_regions = Vec::new();
        let mut prom_regions = Vec::new();
        let mut args = [0u64; 4];

        for arg_idx in 0..original.arity().min(4) {
            let orig_sz = original
                .entry_pre()
                .writable_const
                .iter()
                .chain(original.entry_pre().readable_const.iter())
                .find(|&&(i, _)| i == arg_idx)
                .map(|&(_, s)| s);
            let prom_sz = promoted
                .entry_pre()
                .writable_const
                .iter()
                .chain(promoted.entry_pre().readable_const.iter())
                .find(|&&(i, _)| i == arg_idx)
                .map(|&(_, s)| s);
            if let Some(osz) = orig_sz {
                let base = 0x1000_0000u64.saturating_add((arg_idx as u64 + 1) * 0x0100_0000);
                let olen = usize::try_from(osz).unwrap_or(64).min(65_536);
                let plen = usize::try_from(prom_sz.unwrap_or(osz))
                    .unwrap_or(olen)
                    .max(olen)
                    .min(65_536);
                let mut oreg = PromoteMemRegion::new(base, olen);
                let mut preg = PromoteMemRegion::new(base, plen);
                for (j, byte) in oreg.bytes.iter_mut().enumerate() {
                    let v = u8::try_from((vec_idx.wrapping_mul(37).wrapping_add(j as u64)) & 0xff)
                        .unwrap_or(0);
                    *byte = v;
                    preg.bytes[j] = v;
                }
                orig_regions.push(oreg);
                prom_regions.push(preg);
                args[arg_idx] = base;
            } else {
                let (lo, hi) = original
                    .entry_pre()
                    .arg_bounds
                    .iter()
                    .find(|&&(i, _, _)| i == arg_idx)
                    .map(|&(_, lo, hi)| (lo, hi))
                    .unwrap_or((0, 64));
                let span = hi.saturating_sub(lo).saturating_add(1);
                args[arg_idx] = lo.saturating_add(vec_idx % span.max(1));
            }
        }

        let orig_rc = promote_eval_prog(original, args, &mut orig_regions, &empty_callees, 0)?;
        let prom_rc = promote_eval_prog(promoted, args, &mut prom_regions, callees, 0)?;
        ensure_promote_eq(&orig_rc, &prom_rc, || {
            format!(
                "generic vector {vec_idx}: return mismatch (original={orig_rc}, promoted={prom_rc})"
            )
        })?;
        for (idx, (oreg, preg)) in orig_regions.iter().zip(prom_regions.iter()).enumerate() {
            let cmp_len = oreg.bytes.len().min(preg.bytes.len());
            ensure_promote_eq(&oreg.bytes[..cmp_len], &preg.bytes[..cmp_len], || {
                format!("generic vector {vec_idx}: buffer region {idx} diverged")
            })?;
        }
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PromoteDifferentialProfile {
    Auto,
    Blake3Streaming,
    LmsVerify,
    JsonUtf8,
    TvRegalloc,
    SqlBtree,
    SqlVdbe,
    Generic,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ResolvedPromoteProfile {
    Blake3Streaming,
    LmsVerify,
    JsonUtf8,
    TvRegalloc,
    SqlBtree,
    SqlVdbe,
    Generic,
}

impl PromoteDifferentialProfile {
    fn parse(raw: &str) -> Result<Self, CliError> {
        match raw.trim() {
            "auto" => Ok(Self::Auto),
            "blake3-streaming" => Ok(Self::Blake3Streaming),
            "lms-verify" => Ok(Self::LmsVerify),
            "json-utf8" => Ok(Self::JsonUtf8),
            "tv-regalloc" => Ok(Self::TvRegalloc),
            "sql-btree" => Ok(Self::SqlBtree),
            "sql-vdbe" => Ok(Self::SqlVdbe),
            "generic" => Ok(Self::Generic),
            other => Err(CliError::usage(format!(
                "unknown --profile `{other}` for `noble store promote` (expected auto, blake3-streaming, lms-verify, json-utf8, tv-regalloc, sql-btree, sql-vdbe, or generic)"
            ))),
        }
    }

    fn resolve(self, callee_name: &str, original_fn_name: &str) -> ResolvedPromoteProfile {
        match self {
            Self::Auto => match callee_name {
                "noble_blake3_compress" => ResolvedPromoteProfile::Blake3Streaming,
                "noble_keccak_f1600_perm" => ResolvedPromoteProfile::LmsVerify,
                "noble_utf8_validate_core" => ResolvedPromoteProfile::JsonUtf8,
                "noble_tv_cfg_entail_check" => ResolvedPromoteProfile::TvRegalloc,
                "noble_sql_btree_varint_decode" => ResolvedPromoteProfile::SqlBtree,
                "noble_sql_vdbe_emit_program" => ResolvedPromoteProfile::SqlVdbe,
                _ if original_fn_name.starts_with("sql_pager_btree") => {
                    ResolvedPromoteProfile::SqlBtree
                }
                _ if original_fn_name.starts_with("sql_parse_to_vdbe")
                    || original_fn_name.starts_with("sql_parser_vdbe") =>
                {
                    ResolvedPromoteProfile::SqlVdbe
                }
                _ => ResolvedPromoteProfile::Generic,
            },
            Self::Blake3Streaming => ResolvedPromoteProfile::Blake3Streaming,
            Self::LmsVerify => ResolvedPromoteProfile::LmsVerify,
            Self::JsonUtf8 => ResolvedPromoteProfile::JsonUtf8,
            Self::TvRegalloc => ResolvedPromoteProfile::TvRegalloc,
            Self::SqlBtree => ResolvedPromoteProfile::SqlBtree,
            Self::SqlVdbe => ResolvedPromoteProfile::SqlVdbe,
            Self::Generic => ResolvedPromoteProfile::Generic,
        }
    }
}

fn run_lms_verify_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    use noble_tools::lms_signer::{decode_hex as lms_decode_hex, TestLmsSigner};
    use noble_verify_core::pqc_lms::{
        verify_lms_signature, LmsPublicKey, LmsSignature, E_LMS_BAD_PUBKEY_TYPE,
        E_LMS_BAD_SIG_TYPE, E_LMS_MSG_TOO_LONG, E_LMS_OOB_LEAF, E_LMS_ROOT_MISMATCH,
        LMS_PUBKEY_BYTES, LMS_SIGNATURE_BYTES,
    };

    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_VERIFY: u64 = 1;
    const SIG_OFFSET: usize = 64;
    const MSG_OFFSET: usize = 1536;

    let orig_ctx_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let prom_ctx_len = promoted
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let io_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let cmp_ctx_len = orig_ctx_len.min(prom_ctx_len);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let decode_lms_fixed =
        |hex: &str, expected_len: usize, kind: &str| -> Result<Vec<u8>, CliError> {
            let bytes = lms_decode_hex(hex).map_err(|e| {
                CliError::fail(
                    "E_PROMOTE_LMS_SETUP",
                    format!("decode LMS {kind} failed: {e}"),
                )
            })?;
            ensure_cli_ok(bytes.len() == expected_len, "E_PROMOTE_LMS_SETUP", || {
                format!("unexpected LMS {kind} length {}", bytes.len())
            })?;
            Ok(bytes)
        };
    let signer = TestLmsSigner::dev_ci_default();
    let pk_bytes = decode_lms_fixed(&signer.public_key_hex(), LMS_PUBKEY_BYTES, "pubkey")?;

    let sign_vec = |q: u32, nonce_seed: u8, msg: &[u8]| -> Result<Vec<u8>, CliError> {
        let nonce: [u8; 32] =
            std::array::from_fn(|idx| nonce_seed.wrapping_add(u8::try_from(idx).unwrap_or(0)));
        decode_lms_fixed(&signer.sign_hex(q, &nonce, msg), LMS_SIGNATURE_BYTES, "sig")
    };

    let run_case = |label: &str,
                    op: u64,
                    msg_len_arg: u64,
                    pk_raw: &[u8],
                    sig_raw: &[u8],
                    msg: &[u8],
                    expected_rc: i64|
     -> Result<(), CliError> {
        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];

        orig_regions[1].bytes[..pk_raw.len()].copy_from_slice(pk_raw);
        orig_regions[1].bytes[SIG_OFFSET..SIG_OFFSET + sig_raw.len()].copy_from_slice(sig_raw);
        let copy_msg_len = msg.len().min(1024);
        orig_regions[1].bytes[MSG_OFFSET..MSG_OFFSET + copy_msg_len]
            .copy_from_slice(&msg[..copy_msg_len]);
        let io_snapshot = orig_regions[1].bytes.clone();
        prom_regions[1].bytes.copy_from_slice(&io_snapshot);

        let orig_rc = promote_eval_prog(
            original,
            [CTX_BASE, IO_BASE, op, msg_len_arg],
            &mut orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [CTX_BASE, IO_BASE, op, msg_len_arg],
            &mut prom_regions,
            callees,
            0,
        )?;
        ensure_promote_return_eq(label, expected_rc, orig_rc, prom_rc)?;
        ensure_promote_eq(
            &orig_regions[0].bytes[..cmp_ctx_len],
            &prom_regions[0].bytes[..cmp_ctx_len],
            || format!("{label}: ctx scratch buffer [0..{cmp_ctx_len}) diverged"),
        )?;
        ensure_cli_ok(
            orig_regions[1].bytes == io_snapshot && prom_regions[1].bytes == io_snapshot,
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || format!("{label}: read-only io buffer was mutated"),
        )?;
        Ok(())
    };

    let mut vectors_checked: u64 = 0;

    // 1. Valid SP 800-208 signatures across multiple leaf indices and message lengths (including multi-block > 136 B).
    let msg_short = b"noble-wave18-lms-leaf-0".to_vec();
    let msg_multiblock: Vec<u8> = (0..200usize)
        .map(|i| u8::try_from((i * 29 + 7) & 0xff).unwrap_or(0))
        .collect();
    let msg_empty: Vec<u8> = Vec::new();
    let valid_cases: [(&str, u32, u8, &[u8]); 3] = [
        ("lms_valid_q0_short", 0, 0x11, &msg_short),
        ("lms_valid_q19_multiblock", 19, 0x53, &msg_multiblock),
        ("lms_valid_q31_empty", 31, 0x97, &msg_empty),
    ];

    let mut base_sig_q0 = Vec::new();
    for (label, q, nonce_seed, msg) in valid_cases {
        let sig_bytes = sign_vec(q, nonce_seed, msg)?;
        let pk = LmsPublicKey::from_bytes(&pk_bytes).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: pqc_lms pubkey parse failed: {e}"),
            )
        })?;
        let sig = LmsSignature::from_bytes(&sig_bytes).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: pqc_lms sig parse failed: {e}"),
            )
        })?;
        let verified = verify_lms_signature(&pk, &sig, msg).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: pqc_lms reference rejected valid signature: {e}"),
            )
        })?;
        ensure_cli_ok(
            verified.leaf_index_q() == q,
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || {
                format!(
                    "{label}: pqc_lms leaf index mismatch ({} != {q})",
                    verified.leaf_index_q()
                )
            },
        )?;
        let msg_len_u64 = u64::try_from(msg.len()).unwrap_or(0);
        run_case(label, OP_VERIFY, msg_len_u64, &pk_bytes, &sig_bytes, msg, 0)?;
        if q == 0 {
            base_sig_q0 = sig_bytes;
        }
        vectors_checked = vectors_checked.saturating_add(1);
    }

    let run_neg_verify = |label: &str,
                          pk_raw: &[u8],
                          sig_raw: &[u8],
                          msg: &[u8],
                          expected_code: &str,
                          expected_rc: i64|
     -> Result<(), CliError> {
        let pk = LmsPublicKey::from_bytes(pk_raw).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label} pk: {e}"),
            )
        })?;
        let sig = LmsSignature::from_bytes(sig_raw).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label} sig parse: {e}"),
            )
        })?;
        match verify_lms_signature(&pk, &sig, msg) {
            Err(e) if e.code == expected_code => {}
            other => {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!("{label}: expected {expected_code}, got {other:?}"),
                ));
            }
        }
        run_case(
            label,
            OP_VERIFY,
            u64::try_from(msg.len()).unwrap_or(0),
            pk_raw,
            sig_raw,
            msg,
            expected_rc,
        )
    };
    let run_neg_parse = |label: &str,
                         parse_err_code: Option<&str>,
                         expected_code: &str,
                         pk_raw: &[u8],
                         sig_raw: &[u8],
                         expected_rc: i64|
     -> Result<(), CliError> {
        if parse_err_code != Some(expected_code) {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: expected {expected_code}, got {parse_err_code:?}"),
            ));
        }
        run_case(
            label,
            OP_VERIFY,
            u64::try_from(msg_short.len()).unwrap_or(0),
            pk_raw,
            sig_raw,
            &msg_short,
            expected_rc,
        )
    };

    // 2. Forged signature (1-bit flip in y[0]) -> -33 & E_LMS_ROOT_MISMATCH.
    let mut forged_sig = base_sig_q0.clone();
    forged_sig[40] ^= 0x01;
    run_neg_verify(
        "lms_forged_sig",
        &pk_bytes,
        &forged_sig,
        &msg_short,
        E_LMS_ROOT_MISMATCH,
        -33,
    )?;

    // 3. Tampered message (1-bit flip in msg[0]) -> -33 & E_LMS_ROOT_MISMATCH.
    let mut bad_msg = msg_short.clone();
    bad_msg[0] ^= 0x80;
    run_neg_verify(
        "lms_tampered_msg",
        &pk_bytes,
        &base_sig_q0,
        &bad_msg,
        E_LMS_ROOT_MISMATCH,
        -33,
    )?;

    // 4. Bad pubkey typecode -> -2 & E_LMS_BAD_PUBKEY_TYPE.
    let mut bad_pk = pk_bytes.clone();
    bad_pk[3] ^= 0x01;
    let bad_pk_code = LmsPublicKey::from_bytes(&bad_pk).err().map(|e| e.code);
    run_neg_parse(
        "lms_bad_pubkey_type",
        bad_pk_code,
        E_LMS_BAD_PUBKEY_TYPE,
        &bad_pk,
        &base_sig_q0,
        -2,
    )?;

    // 5. Bad signature typecode -> -3 & E_LMS_BAD_SIG_TYPE.
    let mut bad_sig = base_sig_q0.clone();
    bad_sig[7] ^= 0x01;
    let bad_sig_code = LmsSignature::from_bytes(&bad_sig).err().map(|e| e.code);
    run_neg_parse(
        "lms_bad_sig_type",
        bad_sig_code,
        E_LMS_BAD_SIG_TYPE,
        &pk_bytes,
        &bad_sig,
        -3,
    )?;

    // 6. Out-of-range leaf index q = 32 (>= 2^5) -> -4 & E_LMS_OOB_LEAF.
    let mut oob_sig = base_sig_q0.clone();
    oob_sig[0..4].copy_from_slice(&32u32.to_be_bytes());
    let oob_sig_code = LmsSignature::from_bytes(&oob_sig).err().map(|e| e.code);
    run_neg_parse(
        "lms_oob_leaf_q32",
        oob_sig_code,
        E_LMS_OOB_LEAF,
        &pk_bytes,
        &oob_sig,
        -4,
    )?;

    // 7. Oversized msg_len = 1025 (> 1024) -> -1 & E_LMS_MSG_TOO_LONG.
    let oversized = vec![0x5au8; 1025];
    run_neg_verify(
        "lms_oversized_msg",
        &pk_bytes,
        &base_sig_q0,
        &oversized,
        E_LMS_MSG_TOO_LONG,
        -1,
    )?;
    vectors_checked = vectors_checked.saturating_add(6);

    // 8. Unknown op = 99 (!= 1) -> -44.
    {
        run_case(
            "lms_unknown_op",
            99,
            u64::try_from(msg_short.len()).unwrap_or(0),
            &pk_bytes,
            &base_sig_q0,
            &msg_short,
            -44,
        )?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

fn run_json_utf8_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_VALIDATE: u64 = 1;

    let orig_ctx_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(128))
        .unwrap_or(128);
    let prom_ctx_len = promoted
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(128))
        .unwrap_or(128);
    let io_len = original
        .entry_pre()
        .writable_const
        .iter()
        .chain(original.entry_pre().readable_const.iter())
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(65_536))
        .unwrap_or(65_536);
    let cmp_ctx_len = orig_ctx_len.min(prom_ctx_len);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    struct JsonUtf8Vector<'a> {
        label: &'a str,
        op: u64,
        len_override: Option<u64>,
        bytes: &'a [u8],
        expected_rc: i64,
        check_rust_refs: bool,
        expect_utf8_ok: bool,
        expect_serde_ok: bool,
    }

    let vectors: [JsonUtf8Vector<'_>; 21] = [
        JsonUtf8Vector {
            label: "valid_ascii_string",
            op: OP_VALIDATE,
            len_override: None,
            bytes: br#""hello, noble world!""#,
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_utf8_2byte",
            op: OP_VALIDATE,
            len_override: None,
            bytes: "\"caf\u{00E9} \u{00DF} \u{03A9} \u{07FF}\"".as_bytes(),
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_utf8_3byte_boundaries",
            op: OP_VALIDATE,
            len_override: None,
            bytes: "\"\u{0800} \u{20AC} \u{4E2D}\u{6587} \u{D7FF} \u{E000} \u{FFFF}\"".as_bytes(),
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_utf8_4byte_boundaries",
            op: OP_VALIDATE,
            len_override: None,
            bytes: "\"\u{10000} \u{1F600} \u{1F680} \u{10FFFF}\"".as_bytes(),
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_escaped_quotes_and_unicode",
            op: OP_VALIDATE,
            len_override: None,
            bytes: br#""quote:\" slash:\\ solidus:\/ ctrl:\b\f\n\r\t hex:\u0041\u03B1\u20AC""#,
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_nested_objects_arrays_numbers_bools",
            op: OP_VALIDATE,
            len_override: None,
            bytes: "{\"k\u{00E9}y\":[0,-0,42,-3.14159,1e+10,-2.5E-4,true,false,null,{}],\"\u{1F680}\":{\"nested\":[[],{\"ok\":true}]}}".as_bytes(),
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_rfc8259_whitespace_and_literals",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b" \t\r\n[ true , false , null , \"\" , {} ]\r\n\t ",
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "reject_overlong_2byte_c0_af",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"a\xC0\xAFb\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_stray_continuation_80",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"a\x80b\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_overlong_3byte_e0_9f_bf",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xE0\x9F\xBF\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_utf16_surrogate_ed_a0_80",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xED\xA0\x80\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_overlong_4byte_f0_8f_bf_bf",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xF0\x8F\xBF\xBF\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_above_u10ffff_f4_90_80_80",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xF4\x90\x80\x80\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_invalid_lead_f5",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xF5\x80\x80\x80\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_truncated_3byte_before_quote",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xE2\x82\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_truncated_4byte_at_eof",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xF0\x9F\x98",
            expected_rc: -2,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_trailing_garbage",
            op: OP_VALIDATE,
            len_override: None,
            bytes: br#"{"a":1} trailing"#,
            expected_rc: -3,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_malformed_trailing_comma",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"[1, 2, ]",
            expected_rc: -3,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_malformed_leading_zero_number",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"01",
            expected_rc: -5,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_unknown_op_99",
            op: 99,
            len_override: None,
            bytes: b"{}",
            expected_rc: -44,
            check_rust_refs: false,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "reject_oversized_len_65537",
            op: OP_VALIDATE,
            len_override: Some(65_537),
            bytes: b"{}",
            expected_rc: -1,
            check_rust_refs: false,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
    ];

    let mut vectors_checked: u64 = 0;
    for vec_case in &vectors {
        if vec_case.check_rust_refs {
            let rust_utf8_ok = std::str::from_utf8(vec_case.bytes).is_ok();
            let rust_serde_ok = serde_json::from_slice::<serde_json::Value>(vec_case.bytes).is_ok();
            if rust_utf8_ok != vec_case.expect_utf8_ok {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!(
                        "{}: Rust str::from_utf8 expectation mismatch (got {rust_utf8_ok}, expected {})",
                        vec_case.label, vec_case.expect_utf8_ok
                    ),
                ));
            }
            if rust_serde_ok != vec_case.expect_serde_ok {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!(
                        "{}: Rust serde_json expectation mismatch (got {rust_serde_ok}, expected {})",
                        vec_case.label, vec_case.expect_serde_ok
                    ),
                ));
            }
            if (vec_case.expected_rc == 0) != rust_serde_ok {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!(
                        "{}: expected_rc={} disagrees with Rust serde_json={rust_serde_ok}",
                        vec_case.label, vec_case.expected_rc
                    ),
                ));
            }
        }

        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];

        // Fill trailing %io beyond payload with 0xA5 sentinel to prove neither kernel reads past %len.
        orig_regions[1].bytes.fill(0xA5);
        let copy_len = vec_case.bytes.len().min(io_len);
        orig_regions[1].bytes[..copy_len].copy_from_slice(&vec_case.bytes[..copy_len]);
        let io_snapshot = orig_regions[1].bytes.clone();
        prom_regions[1].bytes.copy_from_slice(&io_snapshot);

        let len_arg = vec_case
            .len_override
            .unwrap_or_else(|| u64::try_from(vec_case.bytes.len()).unwrap_or(0));
        let orig_rc = promote_eval_prog(
            original,
            [CTX_BASE, IO_BASE, vec_case.op, len_arg],
            &mut orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [CTX_BASE, IO_BASE, vec_case.op, len_arg],
            &mut prom_regions,
            callees,
            0,
        )?;

        verify_diff_rc_and_ro_buf(
            vec_case.label,
            vec_case.expected_rc,
            orig_rc,
            prom_rc,
            &orig_regions[1].bytes,
            &prom_regions[1].bytes,
            &io_snapshot,
            "io buffer",
        )?;
        ensure_cli_ok(
            orig_regions[0].bytes[..cmp_ctx_len] == prom_regions[0].bytes[..cmp_ctx_len],
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || {
                format!(
                    "{}: ctx state buffer [0..{cmp_ctx_len}) diverged",
                    vec_case.label
                )
            },
        )?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

fn run_tv_regalloc_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const WITNESS_BASE: u64 = 0x1000_0000;
    const WORK_BASE: u64 = 0x2000_0000;
    const CFG_MAGIC: u64 = 0x4346_4752_4156_3031;
    const CFG_BUF_LEN: usize = 32_768;
    const CFG_MIN_LEN: u64 = 28_992;

    const REG_RAX: u16 = 0;
    const REG_RCX: u16 = 1;
    const REG_RDX: u16 = 2;
    const REG_RBX: u16 = 3;
    const REG_RSI: u16 = 4;
    const REG_RDI: u16 = 5;
    const REG_R8: u16 = 6;
    const REG_R9: u16 = 7;
    const REG_R10: u16 = 8;
    const REG_R11: u16 = 9;
    const REG_R12: u16 = 10;
    const REG_R13: u16 = 11;
    const REG_R14: u16 = 12;
    const REG_R15: u16 = 13;
    const CALLEE_SAVED_REGS: [u16; 5] = [REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15];
    const ABI_ARG_REGS: [u16; 6] = [REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9];

    #[derive(Clone, Copy)]
    struct SrcOp {
        kind: u16,
        bin_op: u16,
        dst: u32,
        lhs: u32,
        rhs: u32,
        imm: u64,
    }
    #[derive(Clone, Copy)]
    struct SrcBlk {
        ops_start: u32,
        ops_len: u32,
        term_kind: u16,
        cmp_op: u16,
        lhs_or_ret: u32,
        rhs: u32,
        then_or_jmp: u32,
        else_blk: u32,
        reserved: u32,
    }
    #[derive(Clone, Copy)]
    struct TgtOp {
        kind: u16,
        bin_op: u16,
        dst_or_slot: u16,
        src1: u16,
        src2_or_dst2: u16,
        par_src2: u16,
        reserved: u32,
        imm: u64,
    }
    #[derive(Clone, Copy)]
    struct TgtBlk {
        ops_start: u32,
        ops_len: u32,
        term_kind: u16,
        cmp_op: u16,
        lhs_reg: u16,
        rhs_reg: u16,
        then_or_jmp: u32,
        else_blk: u32,
        origin_kind: u16,
        origin_src: u16,
        origin_rank: u32,
    }
    #[derive(Clone, Copy)]
    struct LocEq {
        loc_id: u32,
        val_tag: u32,
        val_data: u64,
    }
    struct Witness {
        arity: u64,
        src_entry: u64,
        tgt_entry: u64,
        peak_stack_bytes: u64,
        src_blocks: Vec<SrcBlk>,
        tgt_blocks: Vec<TgtBlk>,
        entry_spans: Vec<(u32, u32)>,
        src_ops: Vec<SrcOp>,
        tgt_ops: Vec<TgtOp>,
        entry_eqs: Vec<LocEq>,
    }

    let put_u16 = |buf: &mut [u8], off: usize, v: u16| {
        buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
    };
    let put_u32 = |buf: &mut [u8], off: usize, v: u32| {
        buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
    };
    let put_u64 = |buf: &mut [u8], off: usize, v: u64| {
        buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
    };

    let encode = |w: &Witness| -> Vec<u8> {
        let mut buf = vec![0u8; CFG_BUF_LEN];
        put_u64(&mut buf, 0, CFG_MAGIC);
        put_u64(&mut buf, 8, w.arity);
        put_u64(&mut buf, 16, w.src_entry);
        put_u64(&mut buf, 24, w.tgt_entry);
        put_u64(&mut buf, 32, u64::try_from(w.src_blocks.len()).unwrap_or(0));
        put_u64(&mut buf, 40, u64::try_from(w.tgt_blocks.len()).unwrap_or(0));
        put_u64(&mut buf, 48, w.peak_stack_bytes);
        let counts = u64::try_from(w.src_ops.len()).unwrap_or(0)
            | (u64::try_from(w.tgt_ops.len()).unwrap_or(0) << 16)
            | (u64::try_from(w.entry_eqs.len()).unwrap_or(0) << 32);
        put_u64(&mut buf, 56, counts);
        for (i, sb) in w.src_blocks.iter().enumerate() {
            let b = 64 + i * 32;
            put_u32(&mut buf, b, sb.ops_start);
            put_u32(&mut buf, b + 4, sb.ops_len);
            put_u16(&mut buf, b + 8, sb.term_kind);
            put_u16(&mut buf, b + 10, sb.cmp_op);
            put_u32(&mut buf, b + 12, sb.lhs_or_ret);
            put_u32(&mut buf, b + 16, sb.rhs);
            put_u32(&mut buf, b + 20, sb.then_or_jmp);
            put_u32(&mut buf, b + 24, sb.else_blk);
            put_u32(&mut buf, b + 28, sb.reserved);
        }
        for (i, tb) in w.tgt_blocks.iter().enumerate() {
            let b = 1088 + i * 32;
            put_u32(&mut buf, b, tb.ops_start);
            put_u32(&mut buf, b + 4, tb.ops_len);
            put_u16(&mut buf, b + 8, tb.term_kind);
            put_u16(&mut buf, b + 10, tb.cmp_op);
            put_u16(&mut buf, b + 12, tb.lhs_reg);
            put_u16(&mut buf, b + 14, tb.rhs_reg);
            put_u32(&mut buf, b + 16, tb.then_or_jmp);
            put_u32(&mut buf, b + 20, tb.else_blk);
            put_u16(&mut buf, b + 24, tb.origin_kind);
            put_u16(&mut buf, b + 26, tb.origin_src);
            put_u32(&mut buf, b + 28, tb.origin_rank);
        }
        for (i, &(st, ln)) in w.entry_spans.iter().enumerate() {
            let b = 2112 + i * 8;
            put_u32(&mut buf, b, st);
            put_u32(&mut buf, b + 4, ln);
        }
        for (i, op) in w.src_ops.iter().enumerate() {
            let b = 2368 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u32(&mut buf, b + 4, op.dst);
            put_u32(&mut buf, b + 8, op.lhs);
            put_u32(&mut buf, b + 12, op.rhs);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, op) in w.tgt_ops.iter().enumerate() {
            let b = 8512 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u16(&mut buf, b + 4, op.dst_or_slot);
            put_u16(&mut buf, b + 6, op.src1);
            put_u16(&mut buf, b + 8, op.src2_or_dst2);
            put_u16(&mut buf, b + 10, op.par_src2);
            put_u32(&mut buf, b + 12, op.reserved);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, eq) in w.entry_eqs.iter().enumerate() {
            let b = 20_800 + i * 16;
            put_u32(&mut buf, b, eq.loc_id);
            put_u32(&mut buf, b + 4, eq.val_tag);
            put_u64(&mut buf, b + 8, eq.val_data);
        }
        buf
    };

    let cs_eqs = || -> Vec<LocEq> {
        CALLEE_SAVED_REGS
            .iter()
            .map(|&r| LocEq {
                loc_id: u32::from(r),
                val_tag: 2,
                val_data: u64::from(r),
            })
            .collect()
    };

    let build_split_loop = || -> Witness {
        let mut eqs = Vec::new();
        let mut spans = Vec::new();
        let s0 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RDI),
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_RSI),
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s0, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s0)));

        let s1 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s1, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s1)));

        let s2 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RAX),
            val_tag: 1,
            val_data: 2,
        });
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s2, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s2)));

        let s3 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RAX),
            val_tag: 1,
            val_data: 2,
        });
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s3, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s3)));

        let s4 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RAX),
            val_tag: 1,
            val_data: 2,
        });
        eqs.extend(cs_eqs());
        spans.push((s4, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s4)));

        Witness {
            arity: 2,
            src_entry: 0,
            tgt_entry: 0,
            peak_stack_bytes: 16,
            src_blocks: vec![
                SrcBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_or_ret: 0,
                    rhs: 0,
                    then_or_jmp: 1,
                    else_blk: 0,
                    reserved: 0,
                },
                SrcBlk {
                    ops_start: 1,
                    ops_len: 0,
                    term_kind: 1,
                    cmp_op: 2,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 2,
                    else_blk: 3,
                    reserved: 0,
                },
                SrcBlk {
                    ops_start: 1,
                    ops_len: 1,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_or_ret: 0,
                    rhs: 0,
                    then_or_jmp: 1,
                    else_blk: 0,
                    reserved: 0,
                },
                SrcBlk {
                    ops_start: 2,
                    ops_len: 0,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    reserved: 0,
                },
            ],
            tgt_blocks: vec![
                TgtBlk {
                    ops_start: 0,
                    ops_len: 2,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 1,
                    else_blk: 0,
                    origin_kind: 1,
                    origin_src: 0,
                    origin_rank: 1,
                },
                TgtBlk {
                    ops_start: 2,
                    ops_len: 1,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 2,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                },
                TgtBlk {
                    ops_start: 3,
                    ops_len: 1,
                    term_kind: 1,
                    cmp_op: 2,
                    lhs_reg: REG_RAX,
                    rhs_reg: REG_RCX,
                    then_or_jmp: 3,
                    else_blk: 4,
                    origin_kind: 0,
                    origin_src: 1,
                    origin_rank: 0,
                },
                TgtBlk {
                    ops_start: 4,
                    ops_len: 2,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 2,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 2,
                    origin_rank: 0,
                },
                TgtBlk {
                    ops_start: 6,
                    ops_len: 0,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 3,
                    origin_rank: 0,
                },
            ],
            entry_spans: spans,
            src_ops: vec![
                SrcOp {
                    kind: 0,
                    bin_op: 0,
                    dst: 2,
                    lhs: 0,
                    rhs: 0,
                    imm: 0,
                },
                SrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 2,
                    lhs: 2,
                    rhs: 1,
                    imm: 0,
                },
            ],
            tgt_ops: vec![
                TgtOp {
                    kind: 2,
                    bin_op: 0,
                    dst_or_slot: 0,
                    src1: REG_RDI,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 2,
                    bin_op: 0,
                    dst_or_slot: 1,
                    src1: REG_RSI,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 1,
                    bin_op: 0,
                    dst_or_slot: REG_RAX,
                    src1: 0,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 3,
                    bin_op: 0,
                    dst_or_slot: REG_RCX,
                    src1: 0,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 3,
                    bin_op: 0,
                    dst_or_slot: REG_RDX,
                    src1: 1,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 0,
                    dst_or_slot: REG_RAX,
                    src1: REG_RAX,
                    src2_or_dst2: REG_RDX,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
            ],
            entry_eqs: eqs,
        }
    };

    let build_parcopy_cs = || -> Witness {
        let mut eqs = Vec::new();
        let mut spans = Vec::new();
        let s0 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RDI),
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_RSI),
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s0, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s0)));

        let s1 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RBX),
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R12),
            val_tag: 1,
            val_data: 1,
        });
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 2,
            val_data: u64::from(REG_RBX),
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 2,
            val_data: u64::from(REG_R12),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R13),
            val_tag: 2,
            val_data: u64::from(REG_R13),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R14),
            val_tag: 2,
            val_data: u64::from(REG_R14),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R15),
            val_tag: 2,
            val_data: u64::from(REG_R15),
        });
        spans.push((s1, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s1)));

        let s2 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 1,
            val_data: 1,
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R11),
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 2,
            val_data: u64::from(REG_RBX),
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 2,
            val_data: u64::from(REG_R12),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R13),
            val_tag: 2,
            val_data: u64::from(REG_R13),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R14),
            val_tag: 2,
            val_data: u64::from(REG_R14),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R15),
            val_tag: 2,
            val_data: u64::from(REG_R15),
        });
        spans.push((s2, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s2)));

        Witness {
            arity: 2,
            src_entry: 0,
            tgt_entry: 0,
            peak_stack_bytes: 16,
            src_blocks: vec![SrcBlk {
                ops_start: 0,
                ops_len: 1,
                term_kind: 2,
                cmp_op: 0,
                lhs_or_ret: 2,
                rhs: 0,
                then_or_jmp: 0,
                else_blk: 0,
                reserved: 0,
            }],
            tgt_blocks: vec![
                TgtBlk {
                    ops_start: 0,
                    ops_len: 3,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 1,
                    else_blk: 0,
                    origin_kind: 1,
                    origin_src: 0,
                    origin_rank: 2,
                },
                TgtBlk {
                    ops_start: 3,
                    ops_len: 1,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 2,
                    else_blk: 0,
                    origin_kind: 1,
                    origin_src: 0,
                    origin_rank: 1,
                },
                TgtBlk {
                    ops_start: 4,
                    ops_len: 3,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                },
            ],
            entry_spans: spans,
            src_ops: vec![SrcOp {
                kind: 2,
                bin_op: 5,
                dst: 2,
                lhs: 0,
                rhs: 1,
                imm: 0,
            }],
            tgt_ops: vec![
                TgtOp {
                    kind: 2,
                    bin_op: 0,
                    dst_or_slot: 0,
                    src1: REG_RBX,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 2,
                    bin_op: 0,
                    dst_or_slot: 1,
                    src1: REG_R12,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 5,
                    bin_op: 0,
                    dst_or_slot: REG_RBX,
                    src1: REG_RDI,
                    src2_or_dst2: REG_R12,
                    par_src2: REG_RSI,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 5,
                    bin_op: 0,
                    dst_or_slot: REG_R10,
                    src1: REG_R12,
                    src2_or_dst2: REG_R11,
                    par_src2: REG_RBX,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 5,
                    dst_or_slot: REG_RAX,
                    src1: REG_R11,
                    src2_or_dst2: REG_R10,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 3,
                    bin_op: 0,
                    dst_or_slot: REG_RBX,
                    src1: 0,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 3,
                    bin_op: 0,
                    dst_or_slot: REG_R12,
                    src1: 1,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
            ],
            entry_eqs: eqs,
        }
    };

    let build_6arg_ops = || -> Witness {
        let mut eqs = Vec::new();
        for (i, &r) in ABI_ARG_REGS.iter().enumerate() {
            eqs.push(LocEq {
                loc_id: u32::from(r),
                val_tag: 1,
                val_data: u64::try_from(i).unwrap_or(0),
            });
        }
        eqs.extend(cs_eqs());
        let len0 = u32::try_from(eqs.len()).unwrap_or(0);
        Witness {
            arity: 6,
            src_entry: 0,
            tgt_entry: 0,
            peak_stack_bytes: 0,
            src_blocks: vec![SrcBlk {
                ops_start: 0,
                ops_len: 5,
                term_kind: 2,
                cmp_op: 0,
                lhs_or_ret: 10,
                rhs: 0,
                then_or_jmp: 0,
                else_blk: 0,
                reserved: 0,
            }],
            tgt_blocks: vec![TgtBlk {
                ops_start: 0,
                ops_len: 6,
                term_kind: 2,
                cmp_op: 0,
                lhs_reg: 0,
                rhs_reg: 0,
                then_or_jmp: 0,
                else_blk: 0,
                origin_kind: 0,
                origin_src: 0,
                origin_rank: 0,
            }],
            entry_spans: vec![(0, len0)],
            src_ops: vec![
                SrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 6,
                    lhs: 0,
                    rhs: 1,
                    imm: 0,
                },
                SrcOp {
                    kind: 2,
                    bin_op: 2,
                    dst: 7,
                    lhs: 2,
                    rhs: 3,
                    imm: 0,
                },
                SrcOp {
                    kind: 2,
                    bin_op: 5,
                    dst: 8,
                    lhs: 4,
                    rhs: 5,
                    imm: 0,
                },
                SrcOp {
                    kind: 2,
                    bin_op: 3,
                    dst: 9,
                    lhs: 6,
                    rhs: 7,
                    imm: 0,
                },
                SrcOp {
                    kind: 1,
                    bin_op: 0,
                    dst: 10,
                    lhs: 9,
                    rhs: 0,
                    imm: 0,
                },
            ],
            tgt_ops: vec![
                TgtOp {
                    kind: 4,
                    bin_op: 0,
                    dst_or_slot: REG_R10,
                    src1: REG_RDI,
                    src2_or_dst2: REG_RSI,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 2,
                    dst_or_slot: REG_R11,
                    src1: REG_RDX,
                    src2_or_dst2: REG_RCX,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 5,
                    dst_or_slot: REG_R8,
                    src1: REG_R8,
                    src2_or_dst2: REG_R9,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 3,
                    dst_or_slot: REG_R10,
                    src1: REG_R10,
                    src2_or_dst2: REG_R11,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 0,
                    bin_op: 0,
                    dst_or_slot: REG_RDX,
                    src1: REG_R10,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 0,
                    bin_op: 0,
                    dst_or_slot: REG_RAX,
                    src1: REG_RDX,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
            ],
            entry_eqs: eqs,
        }
    };

    let append_eq_to_block = |w: &mut Witness, blk_idx: usize, extra: LocEq| {
        let (st, ln) = w.entry_spans[blk_idx];
        let st_u = usize::try_from(st).unwrap_or(0);
        let ln_u = usize::try_from(ln).unwrap_or(0);
        let mut copy = w.entry_eqs[st_u..st_u + ln_u].to_vec();
        copy.push(extra);
        let new_st = u32::try_from(w.entry_eqs.len()).unwrap_or(0);
        let new_ln = u32::try_from(copy.len()).unwrap_or(0);
        w.entry_eqs.extend(copy);
        w.entry_spans[blk_idx] = (new_st, new_ln);
    };

    let mut cases: Vec<(&str, Vec<u8>, u64, u64, i64)> = Vec::new();
    let pos_loop = encode(&build_split_loop());
    cases.push((
        "cfg_pos_split_loop_spill",
        pos_loop.clone(),
        CFG_MIN_LEN,
        0,
        0,
    ));
    cases.push((
        "cfg_pos_parcopy_cs_spill",
        encode(&build_parcopy_cs()),
        CFG_MIN_LEN,
        0,
        0,
    ));
    cases.push((
        "cfg_pos_6arg_all_ops",
        encode(&build_6arg_ops()),
        CFG_MIN_LEN,
        0,
        0,
    ));

    // -1: bad magic, truncated length, non-zero flags
    let mut bad_magic = pos_loop.clone();
    put_u64(&mut bad_magic, 0, 0xDEAD_BEEF);
    cases.push(("cfg_neg_bad_magic", bad_magic, CFG_MIN_LEN, 0, -1));
    cases.push((
        "cfg_neg_trunc_len",
        pos_loop.clone(),
        CFG_MIN_LEN - 1,
        0,
        -1,
    ));
    cases.push(("cfg_neg_nonzero_flags", pos_loop, CFG_MIN_LEN, 1, -1));

    // -2: duplicate entry loc, invalid savedCs register
    let mut dup_loc = build_6arg_ops();
    dup_loc.entry_eqs.push(LocEq {
        loc_id: u32::from(REG_RDI),
        val_tag: 1,
        val_data: 0,
    });
    dup_loc.entry_spans[0].1 = dup_loc.entry_spans[0].1.saturating_add(1);
    cases.push((
        "cfg_neg_dup_entry_loc",
        encode(&dup_loc),
        CFG_MIN_LEN,
        0,
        -2,
    ));

    let mut bad_cs = build_6arg_ops();
    bad_cs.entry_eqs.push(LocEq {
        loc_id: u32::from(REG_RAX),
        val_tag: 2,
        val_data: u64::from(REG_RAX),
    });
    bad_cs.entry_spans[0].1 = bad_cs.entry_spans[0].1.saturating_add(1);
    cases.push((
        "cfg_neg_bad_saved_cs_reg",
        encode(&bad_cs),
        CFG_MIN_LEN,
        0,
        -2,
    ));

    // -3: entry contract violation (arbitrary stackMem0) -> Site 1 call_sw fail
    let mut sm0 = build_6arg_ops();
    sm0.entry_eqs.push(LocEq {
        loc_id: 14,
        val_tag: 3,
        val_data: 0,
    });
    sm0.entry_spans[0].1 = sm0.entry_spans[0].1.saturating_add(1);
    cases.push(("cfg_neg_entry_stackmem0", encode(&sm0), CFG_MIN_LEN, 0, -3));

    // -4: uninitialized reload
    let mut uninit_rl = build_split_loop();
    uninit_rl.tgt_ops[3].src1 = 2;
    uninit_rl.peak_stack_bytes = 24;
    cases.push((
        "cfg_neg_uninit_reload",
        encode(&uninit_rl),
        CFG_MIN_LEN,
        0,
        -4,
    ));

    // -5: peak stack exceeded
    let mut ov_stk = build_split_loop();
    ov_stk.peak_stack_bytes = 8;
    cases.push((
        "cfg_neg_peak_stack_exceeded",
        encode(&ov_stk),
        CFG_MIN_LEN,
        0,
        -5,
    ));

    // -6: binOp in inserted block
    let mut ins_alu = build_split_loop();
    ins_alu.tgt_ops[0] = TgtOp {
        kind: 4,
        bin_op: 0,
        dst_or_slot: REG_RAX,
        src1: REG_RDI,
        src2_or_dst2: REG_RSI,
        par_src2: 0,
        reserved: 0,
        imm: 0,
    };
    cases.push((
        "cfg_neg_binop_in_inserted",
        encode(&ins_alu),
        CFG_MIN_LEN,
        0,
        -6,
    ));

    // -7: parCopy2 interference
    let mut par_int = build_parcopy_cs();
    par_int.tgt_ops[2].src2_or_dst2 = REG_RBX;
    cases.push((
        "cfg_neg_parcopy_interference",
        encode(&par_int),
        CFG_MIN_LEN,
        0,
        -7,
    ));

    // -8: callee-saved clobber at ret
    let mut cs_clob = build_parcopy_cs();
    cs_clob.tgt_blocks[2].ops_len = 2;
    cases.push((
        "cfg_neg_callee_saved_clobber",
        encode(&cs_clob),
        CFG_MIN_LEN,
        0,
        -8,
    ));

    // -9: inserted rank cycle (Site 2 rank check -> -2 -> -9)
    let mut rk_cyc = build_parcopy_cs();
    rk_cyc.tgt_blocks[1].origin_rank = 2;
    cases.push((
        "cfg_neg_inserted_rank_cycle",
        encode(&rk_cyc),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    // -9: broken inserted edge entailment (Site 2 entailment fail)
    let mut bad_ins_ent = build_split_loop();
    append_eq_to_block(
        &mut bad_ins_ent,
        1,
        LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 77,
        },
    );
    cases.push((
        "cfg_neg_inserted_edge_entail_fail",
        encode(&bad_ins_ent),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    // -9: broken fromSrc jmp edge entailment (Site 3 entailment fail)
    let mut bad_jmp_ent = build_split_loop();
    append_eq_to_block(
        &mut bad_jmp_ent,
        2,
        LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 123,
        },
    );
    cases.push((
        "cfg_neg_jmp_edge_entail_fail",
        encode(&bad_jmp_ent),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    // -9: broken fromSrc branch then edge entailment (Site 4 entailment fail)
    let mut bad_br_then = build_split_loop();
    append_eq_to_block(
        &mut bad_br_then,
        3,
        LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 99,
        },
    );
    cases.push((
        "cfg_neg_branch_then_entail_fail",
        encode(&bad_br_then),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    // -9: broken fromSrc branch else edge entailment (Site 5 entailment fail)
    let mut bad_br_else = build_split_loop();
    append_eq_to_block(
        &mut bad_br_else,
        4,
        LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 88,
        },
    );
    cases.push((
        "cfg_neg_branch_else_entail_fail",
        encode(&bad_br_else),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    let witness_len = original
        .entry_pre()
        .readable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(CFG_BUF_LEN))
        .unwrap_or(CFG_BUF_LEN);
    let orig_work_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let prom_work_len = promoted
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let cmp_work_len = orig_work_len.min(prom_work_len);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let mut vectors_checked: u64 = 0;
    for (label, witness_bytes, len_arg, flags, expected_rc) in &cases {
        let mut orig_regions = [
            PromoteMemRegion::new(WITNESS_BASE, witness_len),
            PromoteMemRegion::new(WORK_BASE, orig_work_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(WITNESS_BASE, witness_len),
            PromoteMemRegion::new(WORK_BASE, prom_work_len),
        ];
        let copy_len = witness_bytes.len().min(witness_len);
        orig_regions[0].bytes[..copy_len].copy_from_slice(&witness_bytes[..copy_len]);
        let witness_snapshot = orig_regions[0].bytes.clone();
        prom_regions[0].bytes.copy_from_slice(&witness_snapshot);
        orig_regions[1].bytes.fill(0xCC);
        prom_regions[1].bytes.fill(0xCC);

        let orig_rc = promote_eval_prog(
            original,
            [WITNESS_BASE, WORK_BASE, *len_arg, *flags],
            &mut orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [WITNESS_BASE, WORK_BASE, *len_arg, *flags],
            &mut prom_regions,
            callees,
            0,
        )?;
        ensure_promote_return_eq(label, *expected_rc, orig_rc, prom_rc)?;
        ensure_promote_eq(
            &orig_regions[1].bytes[..cmp_work_len],
            &prom_regions[1].bytes[..cmp_work_len],
            || format!("{label}: %work scratch/audit buffer [0..{cmp_work_len}) diverged"),
        )?;
        ensure_cli_ok(
            orig_regions[0].bytes == witness_snapshot && prom_regions[0].bytes == witness_snapshot,
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || format!("{label}: read-only %witness buffer was mutated"),
        )?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

fn run_sql_btree_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const DB_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const DB_LEN: usize = 524_288;
    const IO_LEN: usize = 256;
    const IO_SENTINEL: u8 = 0xA5;

    const OP_INIT_DB: u64 = 1;
    const OP_INSERT_ROW: u64 = 2;
    const OP_POINT_LOOKUP: u64 = 3;
    const OP_RANGE_SCAN_AGG: u64 = 4;
    const OP_UPDATE_ROW: u64 = 5;
    const OP_DELETE_ROW: u64 = 6;
    const OP_VALIDATE_DB: u64 = 7;

    let db_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(DB_LEN))
        .unwrap_or(DB_LEN);
    let io_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(IO_LEN))
        .unwrap_or(IO_LEN);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let put_le64 = |buf: &mut [u8], off: usize, v: i64| {
        buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
    };
    let get_le64 = |buf: &[u8], off: usize| -> i64 { read_le_u64(buf, off) as i64 };
    let get_be16 = |buf: &[u8], off: usize| -> u16 { u16::from_be_bytes([buf[off], buf[off + 1]]) };
    let put_be16 = |buf: &mut [u8], off: usize, v: u16| {
        buf[off..off + 2].copy_from_slice(&v.to_be_bytes());
    };
    let put_be32 = |buf: &mut [u8], off: usize, v: u32| {
        buf[off..off + 4].copy_from_slice(&v.to_be_bytes());
    };

    let run_step = |label: &str,
                    op: u64,
                    io_a: i64,
                    io_b: i64,
                    expected_rc: i64,
                    orig_regions: &mut [PromoteMemRegion],
                    prom_regions: &mut [PromoteMemRegion]|
     -> Result<(), CliError> {
        orig_regions[1].bytes.fill(IO_SENTINEL);
        prom_regions[1].bytes.fill(IO_SENTINEL);
        put_le64(&mut orig_regions[1].bytes, 0, io_a);
        put_le64(&mut orig_regions[1].bytes, 8, io_b);
        put_le64(&mut prom_regions[1].bytes, 0, io_a);
        put_le64(&mut prom_regions[1].bytes, 8, io_b);

        let orig_rc = promote_eval_prog(
            original,
            [DB_BASE, IO_BASE, op, 0],
            orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [DB_BASE, IO_BASE, op, 0],
            prom_regions,
            callees,
            0,
        )?;

        ensure_promote_return_eq(label, expected_rc, orig_rc, prom_rc)?;
        ensure_promote_eq(&orig_regions[1].bytes, &prom_regions[1].bytes, || {
            format!("{label}: %io buffer [0..{io_len}) diverged")
        })?;
        ensure_cli_ok(
            !prom_regions[1].bytes[48..io_len]
                .iter()
                .any(|&b| b != IO_SENTINEL),
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || format!("{label}: promoted kernel leaked scratch bytes into %io[48..{io_len})"),
        )?;
        if orig_regions[0].bytes != prom_regions[0].bytes {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: %db arena [0..{db_len}) diverged"),
            ));
        }
        Ok(())
    };

    let mut vectors_checked: u64 = 0;

    // 1. Single-leaf lifecycle across 1-byte..9-byte varints (positive + negative i64 rowids).
    let mut orig_s1 = [
        PromoteMemRegion::new(DB_BASE, db_len),
        PromoteMemRegion::new(IO_BASE, io_len),
    ];
    let mut prom_s1 = [
        PromoteMemRegion::new(DB_BASE, db_len),
        PromoteMemRegion::new(IO_BASE, io_len),
    ];

    run_step(
        "sql_init_db",
        OP_INIT_DB,
        0,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);
    run_step(
        "sql_validate_empty",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);
    run_step(
        "sql_unknown_op_99",
        99,
        0,
        0,
        -1,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);
    run_step(
        "sql_lookup_empty",
        OP_POINT_LOOKUP,
        42,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    let diverse_rows: [(i64, i64); 10] = [
        (i64::MIN, -1000),
        (-42, -420),
        (-1, -1),
        (0, 0),
        (1, 10),
        (127, 1270),
        (128, 1280),
        (16_384, 163_840),
        (1_000_000, 999),
        (i64::MAX, 7_777_777),
    ];
    for &(rowid, val) in &diverse_rows {
        run_step(
            "sql_insert_diverse",
            OP_INSERT_ROW,
            rowid,
            val,
            1,
            &mut orig_s1,
            &mut prom_s1,
        )?;
    }
    vectors_checked = vectors_checked.saturating_add(1);

    // Duplicate rowid -> -2.
    run_step(
        "sql_insert_dup_rowid",
        OP_INSERT_ROW,
        -42,
        9999,
        -2,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Point lookups (existing 9-byte negative, 1-byte, 9-byte i64::MAX, absent).
    for &(rowid, expected_val) in &[
        (i64::MIN, -1000i64),
        (-1, -1),
        (128, 1280),
        (i64::MAX, 7_777_777),
    ] {
        run_step(
            "sql_lookup_diverse",
            OP_POINT_LOOKUP,
            rowid,
            0,
            1,
            &mut orig_s1,
            &mut prom_s1,
        )?;
        let got_val = get_le64(&prom_s1[1].bytes, 8);
        ensure_promote_eq(&got_val, &expected_val, || {
            format!("sql_lookup_diverse({rowid}): val mismatch (got={got_val}, expected={expected_val})")
        })?;
    }
    run_step(
        "sql_lookup_absent",
        OP_POINT_LOOKUP,
        555,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Update row in-place & absent update.
    run_step(
        "sql_update_present",
        OP_UPDATE_ROW,
        128,
        4242,
        1,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    run_step(
        "sql_update_absent",
        OP_UPDATE_ROW,
        555,
        4242,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Range scan aggregation on single leaf.
    run_step(
        "sql_range_agg_single_leaf",
        OP_RANGE_SCAN_AGG,
        -500,
        5000,
        7,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    if get_le64(&prom_s1[1].bytes, 16) != 7
        || get_le64(&prom_s1[1].bytes, 24) != (-420 - 1 + 0 + 10 + 1270 + 4242 + 999)
        || get_le64(&prom_s1[1].bytes, 32) != -420
        || get_le64(&prom_s1[1].bytes, 40) != 4242
    {
        return Err(CliError::fail(
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            "sql_range_agg_single_leaf: aggregate (count/sum/min/max) mismatch",
        ));
    }
    vectors_checked = vectors_checked.saturating_add(1);

    // Delete from single leaf (exercises leaf compaction Sites 6 & 7) + absent delete + validate.
    run_step(
        "sql_delete_single_leaf",
        OP_DELETE_ROW,
        -42,
        0,
        1,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    run_step(
        "sql_delete_absent",
        OP_DELETE_ROW,
        -42,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    run_step(
        "sql_validate_single_leaf",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // 2. Multi-page B-Tree split suite (Case 1 first split + Case 2 interior splits into 4 leaves).
    let mut orig_mp = [
        PromoteMemRegion::new(DB_BASE, db_len),
        PromoteMemRegion::new(IO_BASE, io_len),
    ];
    let mut prom_mp = [
        PromoteMemRegion::new(DB_BASE, db_len),
        PromoteMemRegion::new(IO_BASE, io_len),
    ];
    run_step(
        "sql_mp_init",
        OP_INIT_DB,
        0,
        0,
        0,
        &mut orig_mp,
        &mut prom_mp,
    )?;

    const BASE_9B_ROWID: i64 = 1i64 << 56;
    let insert_seq_rows = |label: &str,
                           range: std::ops::Range<i64>,
                           orig_db: &mut [PromoteMemRegion; 2],
                           prom_db: &mut [PromoteMemRegion; 2]|
     -> Result<(), CliError> {
        for idx in range {
            run_step(
                label,
                OP_INSERT_ROW,
                BASE_9B_ROWID + idx * 10,
                idx * 3 - 200,
                1,
                orig_db,
                prom_db,
            )?;
        }
        Ok(())
    };
    insert_seq_rows("sql_mp_fill_leaf", 0..177, &mut orig_mp, &mut prom_mp)?;

    // Snapshot full single leaf for `-3` (arena full) negative control before Case 1 split.
    let full_leaf_snapshot = orig_mp[0].bytes.clone();
    {
        let mut orig_full = [
            PromoteMemRegion::new(DB_BASE, db_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_full = [
            PromoteMemRegion::new(DB_BASE, db_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        orig_full[0].bytes.copy_from_slice(&full_leaf_snapshot);
        prom_full[0].bytes.copy_from_slice(&full_leaf_snapshot);
        put_be32(&mut orig_full[0].bytes, 28, 127);
        put_be32(&mut prom_full[0].bytes, 28, 127);
        run_step(
            "sql_neg_arena_full_split",
            OP_INSERT_ROW,
            BASE_9B_ROWID + 177 * 10,
            500,
            -3,
            &mut orig_full,
            &mut prom_full,
        )?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    // 178th insert triggers Case 1 split (Sites 11, 12, 13, 14).
    run_step(
        "sql_mp_split_case1",
        OP_INSERT_ROW,
        BASE_9B_ROWID + 177 * 10,
        177 * 3 - 200,
        1,
        &mut orig_mp,
        &mut prom_mp,
    )?;
    if prom_mp[0].bytes[4096] != 0x05 {
        return Err(CliError::fail(
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            "sql_mp_split_case1: Page 2 did not promote to 0x05 interior root",
        ));
    }
    vectors_checked = vectors_checked.saturating_add(1);

    // Insert 100 more rows into right leaf -> Case 2 split (Sites 1, 9, 10, 13, 14) -> 3 leaves.
    insert_seq_rows("sql_mp_split_case2", 178..278, &mut orig_mp, &mut prom_mp)?;
    // Insert 95 rows into left leaf (interleaved keys) -> non-rightmost Case 2 split -> 4 leaves.
    for idx in 0..95i64 {
        let rowid = BASE_9B_ROWID + idx * 10 + 1;
        let val = idx - 50;
        run_step(
            "sql_mp_split_case2_left",
            OP_INSERT_ROW,
            rowid,
            val,
            1,
            &mut orig_mp,
            &mut prom_mp,
        )?;
    }
    let interior_cell_cnt = get_be16(&prom_mp[0].bytes, 4099);
    ensure_cli_ok(
        interior_cell_cnt >= 2,
        "E_PROMOTE_DIFFERENTIAL_MISMATCH",
        || {
            format!(
                "sql_mp_split_case2: expected >= 2 interior separator cells, got {interior_cell_cnt}"
            )
        },
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Multi-page validate (Sites 17, 18, 19, 20), point lookups across leaves, and range agg (Sites 15, 16).
    run_step(
        "sql_mp_validate",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_mp,
        &mut prom_mp,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    for &(rowid, expected_val) in &[
        (BASE_9B_ROWID, -200i64),
        (BASE_9B_ROWID + 50 * 10 + 1, 0),
        (BASE_9B_ROWID + 200 * 10, 400),
        (BASE_9B_ROWID + 277 * 10, 631),
    ] {
        run_step(
            "sql_mp_lookup",
            OP_POINT_LOOKUP,
            rowid,
            0,
            1,
            &mut orig_mp,
            &mut prom_mp,
        )?;
        if get_le64(&prom_mp[1].bytes, 8) != expected_val {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("sql_mp_lookup({rowid}): unexpected val"),
            ));
        }
    }
    vectors_checked = vectors_checked.saturating_add(1);

    run_step(
        "sql_mp_range_agg_all",
        OP_RANGE_SCAN_AGG,
        i64::MIN,
        i64::MAX,
        278 + 95,
        &mut orig_mp,
        &mut prom_mp,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Save clean 4-leaf multi-page DB snapshot for adversarial corruption controls (-10..-18).
    let multipage_snapshot = orig_mp[0].bytes.clone();

    // 3. Empty a non-root child leaf to trigger interior rebuild (Site 8) + freelist unlink, then validate.
    let mut deleted_any_leaf = false;
    let initial_interior_k = get_be16(&prom_mp[0].bytes, 4099);
    for idx in (160..278i64).rev() {
        let rowid = BASE_9B_ROWID + idx * 10;
        run_step(
            "sql_mp_delete_empty_leaf",
            OP_DELETE_ROW,
            rowid,
            0,
            1,
            &mut orig_mp,
            &mut prom_mp,
        )?;
        if get_be16(&prom_mp[0].bytes, 4099) < initial_interior_k {
            deleted_any_leaf = true;
            break;
        }
    }
    if !deleted_any_leaf {
        return Err(CliError::fail(
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            "sql_mp_delete_empty_leaf: failed to trigger non-root leaf unlink / Site 8",
        ));
    }
    run_step(
        "sql_mp_validate_after_unlink",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_mp,
        &mut prom_mp,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // 4. Adversarial corruption & page-boundary varint OOB suite (-10..-18).
    let run_corrupt = |label: &str,
                       op: u64,
                       io_a: i64,
                       expected_rc: i64,
                       mutate: &dyn Fn(&mut [u8])|
     -> Result<(), CliError> {
        let mut orig_c = [
            PromoteMemRegion::new(DB_BASE, db_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_c = [
            PromoteMemRegion::new(DB_BASE, db_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        orig_c[0].bytes.copy_from_slice(&multipage_snapshot);
        mutate(&mut orig_c[0].bytes);
        prom_c[0].bytes.copy_from_slice(&orig_c[0].bytes);
        run_step(label, op, io_a, 0, expected_rc, &mut orig_c, &mut prom_c)
    };

    // -10: bad header magic
    run_corrupt("sql_neg_bad_magic", OP_VALIDATE_DB, 0, -10, &|db| {
        db[0] ^= 0xFF;
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -11: bad page size
    run_corrupt("sql_neg_bad_page_size", OP_VALIDATE_DB, 0, -11, &|db| {
        put_be16(db, 16, 2048);
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -12: page_count < 2 and fcc != version_valid_for
    run_corrupt("sql_neg_bad_page_count", OP_VALIDATE_DB, 0, -12, &|db| {
        put_be32(db, 28, 1);
    })?;
    run_corrupt("sql_neg_fcc_mismatch", OP_VALIDATE_DB, 0, -12, &|db| {
        put_be32(db, 92, 0);
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -13: invalid Page 1 sqlite_master header
    run_corrupt("sql_neg_bad_page1_hdr", OP_VALIDATE_DB, 0, -13, &|db| {
        db[100] = 0x05;
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -14: invalid Page 2 root type
    run_corrupt("sql_neg_bad_page2_type", OP_VALIDATE_DB, 0, -14, &|db| {
        db[4096] = 0x0A;
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -15 & -16: interior Page 2 key varint truncated at 4096 B boundary (Site 1 -> -15, Site 17 -> -16)
    let trunc_interior_key = |db: &mut [u8]| {
        put_be16(db, 4108, 4091);
        put_be32(db, 4096 + 4091, 3);
        db[4096 + 4095] = 0x80;
    };
    run_corrupt(
        "sql_neg_interior_varint_oob_lookup",
        OP_POINT_LOOKUP,
        BASE_9B_ROWID,
        -15,
        &trunc_interior_key,
    )?;
    run_corrupt(
        "sql_neg_interior_varint_oob_validate",
        OP_VALIDATE_DB,
        0,
        -16,
        &trunc_interior_key,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -16: interior separator keys not strictly ascending
    run_corrupt(
        "sql_neg_interior_sep_order",
        OP_VALIDATE_DB,
        0,
        -16,
        &|db| {
            let p0 = get_be16(db, 4108);
            let p1 = get_be16(db, 4110);
            put_be16(db, 4108, p1);
            put_be16(db, 4110, p0);
        },
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -17: leaf cell payload_size & rowid varints truncated at 4096 B boundary
    let leaf3_off: usize = 8192;
    let corrupt_leaf_tail = |db: &mut [u8], cell_ptr: u16, tail: &[u8]| {
        let cnt = usize::from(get_be16(db, leaf3_off + 3));
        let mid = cnt / 2;
        put_be16(db, leaf3_off + 8 + mid * 2, cell_ptr);
        put_be16(db, leaf3_off + 8, cell_ptr);
        let start = leaf3_off + usize::from(cell_ptr);
        db[start..start + tail.len()].copy_from_slice(tail);
    };
    let trunc_leaf_pl = |db: &mut [u8]| corrupt_leaf_tail(db, 4095, &[0x80]);
    run_corrupt(
        "sql_neg_leaf_pl_varint_oob_lookup",
        OP_POINT_LOOKUP,
        BASE_9B_ROWID,
        -17,
        &trunc_leaf_pl,
    )?;
    run_corrupt(
        "sql_neg_leaf_pl_varint_oob_agg",
        OP_RANGE_SCAN_AGG,
        i64::MIN,
        -17,
        &trunc_leaf_pl,
    )?;
    run_corrupt(
        "sql_neg_leaf_pl_varint_oob_validate",
        OP_VALIDATE_DB,
        0,
        -17,
        &trunc_leaf_pl,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    let trunc_leaf_rowid = |db: &mut [u8]| corrupt_leaf_tail(db, 4094, &[11, 0x80]);
    run_corrupt(
        "sql_neg_leaf_rowid_varint_oob_lookup",
        OP_POINT_LOOKUP,
        BASE_9B_ROWID,
        -17,
        &trunc_leaf_rowid,
    )?;
    run_corrupt(
        "sql_neg_leaf_rowid_varint_oob_agg",
        OP_RANGE_SCAN_AGG,
        i64::MIN,
        -17,
        &trunc_leaf_rowid,
    )?;
    run_corrupt(
        "sql_neg_leaf_rowid_varint_oob_validate",
        OP_VALIDATE_DB,
        0,
        -17,
        &trunc_leaf_rowid,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -18: leaf rowids out of ascending order
    run_corrupt("sql_neg_leaf_rowid_order", OP_VALIDATE_DB, 0, -18, &|db| {
        let p0 = get_be16(db, leaf3_off + 8);
        let p1 = get_be16(db, leaf3_off + 10);
        put_be16(db, leaf3_off + 8, p1);
        put_be16(db, leaf3_off + 10, p0);
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    Ok(vectors_checked)
}

fn run_sql_vdbe_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const SQL_BASE: u64 = 0x1000_0000;
    const VDBE_BASE: u64 = 0x2000_0000;
    const SQL_BUF_LEN: usize = 4096;
    const VDBE_BUF_LEN: usize = 1024;
    const SQL_SENTINEL: u8 = 0x5A;
    const VDBE_SENTINEL: u8 = 0xA5;
    const VDBE_MAGIC: u64 = 0x5644_4245_4E4F_424C;

    let sql_len = original
        .entry_pre()
        .readable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(SQL_BUF_LEN))
        .unwrap_or(SQL_BUF_LEN);
    let vdbe_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(VDBE_BUF_LEN))
        .unwrap_or(VDBE_BUF_LEN);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let get_le_u64 = read_le_u64;

    let build_multi_insert = |rows: usize| -> String {
        let mut q = String::from("INSERT INTO items VALUES ");
        for idx in 1..=rows {
            if idx > 1 {
                q.push_str(", ");
            }
            q.push_str(&format!("({idx}, {})", idx * 10));
        }
        q
    };
    let insert_24_rows = build_multi_insert(24);
    let insert_25_rows = build_multi_insert(25);

    struct SqlVdbeVector<'a> {
        label: &'a str,
        sql: &'a str,
        len_override: Option<u64>,
        expected_rc: i64,
        expected_kind: u64,
        expected_num_ops: u64,
    }

    let vectors: [SqlVdbeVector<'_>; 38] = [
        // Kind 1: CREATE_TABLE (Vein #29 Copy 1)
        SqlVdbeVector {
            label: "kind1_create_table_basic",
            sql: "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER NOT NULL)",
            len_override: None,
            expected_rc: 0,
            expected_kind: 1,
            expected_num_ops: 3,
        },
        SqlVdbeVector {
            label: "kind1_create_table_if_not_exists",
            sql: "CREATE TABLE IF NOT EXISTS metrics (id INTEGER, val INTEGER, extra INTEGER);",
            len_override: None,
            expected_rc: 0,
            expected_kind: 1,
            expected_num_ops: 3,
        },
        // Kind 2: INSERT (single, explicit cols, swapped cols, multi-row, max 24 rows)
        SqlVdbeVector {
            label: "kind2_insert_single",
            sql: "INSERT INTO items VALUES (1, 100)",
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind2_insert_explicit_cols",
            sql: "INSERT INTO items (id, val) VALUES (42, -999);",
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind2_insert_swapped_cols",
            sql: "INSERT INTO items (val, id) VALUES (555, 7)",
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind2_insert_multirow_3",
            sql: "INSERT INTO items VALUES (1, 10), (2, 20), (3, -30);",
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 6,
        },
        SqlVdbeVector {
            label: "kind2_insert_max_24_rows",
            sql: insert_24_rows.as_str(),
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 27,
        },
        // Kind 3: SELECT_POINT (Vein #29 Copy 2)
        SqlVdbeVector {
            label: "kind3_select_point_basic",
            sql: "SELECT * FROM items WHERE id = 42",
            len_override: None,
            expected_rc: 0,
            expected_kind: 3,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind3_select_point_min_sym_limit",
            sql: "SELECT id, val FROM items WHERE id = -9223372036854775807 LIMIT 1;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 3,
            expected_num_ops: 4,
        },
        // Kind 4: SELECT_RANGE_AGG (Vein #29 Copy 3)
        SqlVdbeVector {
            label: "kind4_select_agg_count_star",
            sql: "SELECT COUNT(*) FROM items",
            len_override: None,
            expected_rc: 0,
            expected_kind: 4,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind4_select_agg_all_between",
            sql: "SELECT COUNT(id), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -100 AND 500",
            len_override: None,
            expected_rc: 0,
            expected_kind: 4,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind4_select_agg_strict_bounds",
            sql: "SELECT SUM(val), MAX(val) FROM items WHERE val > 10 AND val < 100;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 4,
            expected_num_ops: 4,
        },
        // Kind 5: SELECT_SCAN (Vein #29 Copy 4)
        SqlVdbeVector {
            label: "kind5_select_scan_full",
            sql: "SELECT * FROM items",
            len_override: None,
            expected_rc: 0,
            expected_kind: 5,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind5_select_scan_where_order_desc_limit",
            sql: " \t\r\n sElEcT val, id FrOm Items WhErE val >= 0 AnD val <= 1000 OrDeR bY val DeSc LiMiT 25 ; ",
            len_override: None,
            expected_rc: 0,
            expected_kind: 5,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind5_select_scan_order_asc_limit0",
            sql: "SELECT id FROM items ORDER BY id ASC LIMIT 0",
            len_override: None,
            expected_rc: 0,
            expected_kind: 5,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind5_select_scan_val_eq",
            sql: "SELECT * FROM items WHERE val = 77",
            len_override: None,
            expected_rc: 0,
            expected_kind: 5,
            expected_num_ops: 4,
        },
        // Kind 6: UPDATE (Vein #29 Copy 5)
        SqlVdbeVector {
            label: "kind6_update_basic",
            sql: "UPDATE items SET val = 9999 WHERE id = 42",
            len_override: None,
            expected_rc: 0,
            expected_kind: 6,
            expected_num_ops: 5,
        },
        SqlVdbeVector {
            label: "kind6_update_negative_val",
            sql: "UPDATE items SET val = -1234567890 WHERE id = 0;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 6,
            expected_num_ops: 5,
        },
        // Kind 7: DELETE (Vein #29 Copy 6)
        SqlVdbeVector {
            label: "kind7_delete_basic",
            sql: "DELETE FROM items WHERE id = 42",
            len_override: None,
            expected_rc: 0,
            expected_kind: 7,
            expected_num_ops: 5,
        },
        SqlVdbeVector {
            label: "kind7_delete_i64_max",
            sql: "DELETE FROM items WHERE id = 9223372036854775807;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 7,
            expected_num_ops: 5,
        },
        // Kinds 8..=11: BEGIN, COMMIT, ROLLBACK, PRAGMA_INTEGRITY_CHECK
        SqlVdbeVector {
            label: "kind8_begin_tx",
            sql: "BEGIN TRANSACTION;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 8,
            expected_num_ops: 3,
        },
        SqlVdbeVector {
            label: "kind9_commit_tx",
            sql: "COMMIT",
            len_override: None,
            expected_rc: 0,
            expected_kind: 9,
            expected_num_ops: 3,
        },
        SqlVdbeVector {
            label: "kind10_rollback_tx",
            sql: "ROLLBACK TRANSACTION",
            len_override: None,
            expected_rc: 0,
            expected_kind: 10,
            expected_num_ops: 3,
        },
        SqlVdbeVector {
            label: "kind11_pragma_integrity_check",
            sql: "pragma INTEGRITY_CHECK;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 11,
            expected_num_ops: 3,
        },
        // Negative / fail-closed controls (-100..-109) + Site 1 / Site 3 rollback verification
        SqlVdbeVector {
            label: "neg_100_len_oob_4097",
            sql: "BEGIN",
            len_override: Some(4097),
            expected_rc: -100,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_101_empty_sql",
            sql: "",
            len_override: None,
            expected_rc: -101,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_101_whitespace_only",
            sql: "   \t\r\n   ",
            len_override: None,
            expected_rc: -101,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_102_unknown_keyword_drop",
            sql: "DROP TABLE items",
            len_override: None,
            expected_rc: -102,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_103_syntax_missing_proj",
            sql: "SELECT FROM items",
            len_override: None,
            expected_rc: -103,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_103_illegal_char",
            sql: "SELECT * FROM items WHERE id = @",
            len_override: None,
            expected_rc: -103,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_103_partial_multirow_insert_rollback",
            sql: "INSERT INTO items VALUES (1, 10), (2, 20), (3, ",
            len_override: None,
            expected_rc: -103,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_104_int_overflow_pos",
            sql: "SELECT * FROM items WHERE id = 9223372036854775808",
            len_override: None,
            expected_rc: -104,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_104_strict_gt_i64_max",
            sql: "SELECT * FROM items WHERE val > 9223372036854775807",
            len_override: None,
            expected_rc: -104,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_105_unsupported_join",
            sql: "SELECT * FROM items JOIN other",
            len_override: None,
            expected_rc: -105,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_105_unconditional_delete",
            sql: "DELETE FROM items",
            len_override: None,
            expected_rc: -105,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_105_insert_25_rows_overflow_rollback",
            sql: insert_25_rows.as_str(),
            len_override: None,
            expected_rc: -105,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_109_trailing_stmt_after_semi",
            sql: "BEGIN; SELECT * FROM items",
            len_override: None,
            expected_rc: -109,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_109_trailing_garbage_insert_rollback",
            sql: "INSERT INTO items VALUES (1, 10), (2, 20); GARBAGE",
            len_override: None,
            expected_rc: -109,
            expected_kind: 0,
            expected_num_ops: 0,
        },
    ];

    let mut vectors_checked: u64 = 0;
    for vec_case in &vectors {
        let mut orig_regions = [
            PromoteMemRegion::new(SQL_BASE, sql_len),
            PromoteMemRegion::new(VDBE_BASE, vdbe_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(SQL_BASE, sql_len),
            PromoteMemRegion::new(VDBE_BASE, vdbe_len),
        ];

        orig_regions[0].bytes.fill(SQL_SENTINEL);
        let sql_bytes = vec_case.sql.as_bytes();
        let copy_len = sql_bytes.len().min(sql_len);
        orig_regions[0].bytes[..copy_len].copy_from_slice(&sql_bytes[..copy_len]);
        let sql_snapshot = orig_regions[0].bytes.clone();
        prom_regions[0].bytes.copy_from_slice(&sql_snapshot);

        // Pre-fill output buffer with 0xA5 sentinel to prove exact write footprint parity.
        orig_regions[1].bytes.fill(VDBE_SENTINEL);
        prom_regions[1].bytes.fill(VDBE_SENTINEL);

        let len_arg = vec_case
            .len_override
            .unwrap_or_else(|| u64::try_from(sql_bytes.len()).unwrap_or(0));

        let orig_rc = promote_eval_prog(
            original,
            [SQL_BASE, VDBE_BASE, len_arg, 0],
            &mut orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [SQL_BASE, VDBE_BASE, len_arg, 0],
            &mut prom_regions,
            callees,
            0,
        )?;

        verify_diff_rc_and_ro_buf(
            vec_case.label,
            vec_case.expected_rc,
            orig_rc,
            prom_rc,
            &orig_regions[0].bytes,
            &prom_regions[0].bytes,
            &sql_snapshot,
            "%sql buffer",
        )?;
        ensure_cli_ok(
            orig_regions[1].bytes == prom_regions[1].bytes,
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || {
                format!(
                    "{}: 1024 B %vdbe_out buffer diverged between original and promoted",
                    vec_case.label
                )
            },
        )?;
        if vec_case.expected_rc == 0 {
            let magic = get_le_u64(&prom_regions[1].bytes, 0);
            let kind = get_le_u64(&prom_regions[1].bytes, 8);
            let num_ops = get_le_u64(&prom_regions[1].bytes, 48);
            if magic != VDBE_MAGIC
                || kind != vec_case.expected_kind
                || num_ops != vec_case.expected_num_ops
            {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!(
                        "{}: VDBE header mismatch (magic=0x{magic:x}, kind={kind}, num_ops={num_ops})",
                        vec_case.label
                    ),
                ));
            }
        } else if prom_regions[1].bytes[..64].iter().any(|&b| b != 0) {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!(
                    "{}: error path failed to zero %vdbe_out[0..64)",
                    vec_case.label
                ),
            ));
        }
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

pub(crate) fn cmd_store_promote(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::reflective_ablation::{
        compute_candidate_spec_id, compute_promotion_receipt_blake3, compute_why_provenance_blake3,
        verify_promotion_receipt_integrity, verify_why_provenance_integrity,
        ReflectivePromotionReceipt, ReflectiveWhyProvenance, ACTION_PROMOTE_STORE_NODE,
        REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1, REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1,
    };

    let mut original_path: Option<PathBuf> = None;
    let mut promoted_path: Option<PathBuf> = None;
    let mut callee_path: Option<PathBuf> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut profile: Option<PromoteDifferentialProfile> = None;

    let flags = vec![
        (
            "--original",
            CliFlagTarget::path("a .nssa file path", &mut original_path),
        ),
        (
            "--promoted",
            CliFlagTarget::path("a .nssa file path", &mut promoted_path),
        ),
        (
            "--callee",
            CliFlagTarget::path("a .nssa file path", &mut callee_path),
        ),
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
        (
            "--profile",
            CliFlagTarget::custom("a profile name", |val, _| {
                if profile.is_some() {
                    return Err(CliError::usage(
                        "duplicate `--profile` option for `noble store promote`",
                    ));
                }
                profile = Some(PromoteDifferentialProfile::parse(val)?);
                Ok(())
            }),
        ),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble store promote", flags, CliPositionalPath::None)?
    else {
        println!(
            "usage: noble store promote --original <ORIG.nssa> --promoted <PROMOTED.nssa> --callee <CALLEE.nssa> --store-dir <DIR> [--profile <auto|blake3-streaming|lms-verify|json-utf8|tv-regalloc|sql-btree|sql-vdbe|generic>] [--json]"
        );
        return Ok(());
    };

    let original_path = original_path.ok_or_else(|| {
        CliError::usage("`noble store promote` requires `--original <ORIG.nssa>`")
    })?;
    let promoted_path = promoted_path.ok_or_else(|| {
        CliError::usage("`noble store promote` requires `--promoted <PROMOTED.nssa>`")
    })?;
    let callee_path = callee_path.ok_or_else(|| {
        CliError::usage("`noble store promote` requires `--callee <CALLEE.nssa>`")
    })?;
    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store promote` requires `--store-dir <DIR>`"))?;

    let original_bytes =
        read_regular_file_bounded(&original_path, MAX_GUARD_NSSA_BYTES, "original .nssa")?;
    let promoted_bytes =
        read_regular_file_bounded(&promoted_path, MAX_GUARD_NSSA_BYTES, "promoted .nssa")?;
    let callee_bytes =
        read_regular_file_bounded(&callee_path, MAX_GUARD_NSSA_BYTES, "callee .nssa")?;

    let original_src = String::from_utf8(original_bytes).map_err(|e| {
        CliError::fail(
            "E_PROMOTE_UTF8",
            format!("original .nssa is not UTF-8: {e}"),
        )
    })?;
    let promoted_src = String::from_utf8(promoted_bytes).map_err(|e| {
        CliError::fail(
            "E_PROMOTE_UTF8",
            format!("promoted .nssa is not UTF-8: {e}"),
        )
    })?;
    let callee_src = String::from_utf8(callee_bytes)
        .map_err(|e| CliError::fail("E_PROMOTE_UTF8", format!("callee .nssa is not UTF-8: {e}")))?;

    // 1. Parse all 3 `.nssa` files via `noble-ssa-ast` (`parse_store_world_ssa`).
    let callee_prog = noble_ssa_ast::parse_store_world_ssa(&callee_src).map_err(|e| {
        CliError::fail(
            "E_PROMOTE_PARSE",
            format!("failed parsing callee `{}`: {e}", callee_path.display()),
        )
    })?;
    let original_prog = noble_ssa_ast::parse_store_world_ssa(&original_src).map_err(|e| {
        CliError::fail(
            "E_PROMOTE_PARSE",
            format!("failed parsing original `{}`: {e}", original_path.display()),
        )
    })?;
    let resolver = PromoteCalleeResolver {
        callee: &callee_prog,
    };
    let promoted_prog = noble_ssa_ast::parse_store_world_ssa_with_resolver(
        &promoted_src,
        &resolver,
    )
    .map_err(|e| {
        if e.code == "E_PROMOTE_CALLEE_HASH_MISMATCH" || e.code == "E_SW_CALLEE_UNKNOWN_HASH" {
            CliError::fail(
                "E_PROMOTE_CALLEE_HASH_MISMATCH",
                format!(
                    "promoted `{}` callee hash mismatch: {}",
                    promoted_path.display(),
                    e.message
                ),
            )
        } else {
            CliError::fail(
                "E_PROMOTE_PARSE",
                format!("failed parsing promoted `{}`: {e}", promoted_path.display()),
            )
        }
    })?;

    // 2. Verify `promoted` explicitly imports `call_sw @<callee_name>#<exact_callee_ssa_blake3>`.
    let callee_name = callee_prog.fn_name();
    let callee_ssa_blake3 = callee_prog.ssa_blake3();
    let has_exact_import = promoted_prog
        .sw_imports()
        .iter()
        .any(|imp| imp.import_id_hex.as_str() == callee_ssa_blake3);
    if !has_exact_import
        || !promoted_source_calls_exact_callee(&promoted_src, callee_name, callee_ssa_blake3)
    {
        return Err(CliError::fail(
            "E_PROMOTE_CALLEE_HASH_MISMATCH",
            format!(
                "promoted `{}` must import `call_sw @{callee_name}#{callee_ssa_blake3}(...)`",
                promoted_path.display()
            ),
        ));
    }

    // 3. Verify strictly positive real non-whitespace byte savings.
    let (original_lines, original_non_ws_bytes) = count_nssa_lines_and_non_ws_bytes(&original_src);
    let (promoted_lines, promoted_non_ws_bytes) = count_nssa_lines_and_non_ws_bytes(&promoted_src);
    ensure_cli_ok(
        promoted_non_ws_bytes < original_non_ws_bytes,
        "E_PROMOTE_NO_SUBTRACTIVE_GAIN",
        || {
            format!(
                "promoted non-ws bytes ({promoted_non_ws_bytes}) must be strictly smaller than original ({original_non_ws_bytes})"
            )
        },
    )?;
    let saved_non_ws_bytes = original_non_ws_bytes.saturating_sub(promoted_non_ws_bytes);
    let saved_lines = original_lines.saturating_sub(promoted_lines);

    // 4. Evaluate BOTH original and promoted backed by an in-memory callee store containing `callee`.
    let mut callee_store: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();
    callee_store.insert(callee_ssa_blake3.to_string(), &callee_prog);

    let resolved_profile = profile
        .unwrap_or(PromoteDifferentialProfile::Auto)
        .resolve(callee_name, original_prog.fn_name());
    let differential_vectors_checked = match resolved_profile {
        ResolvedPromoteProfile::Blake3Streaming => {
            run_blake3_streaming_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::LmsVerify => {
            run_lms_verify_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::JsonUtf8 => {
            run_json_utf8_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::TvRegalloc => {
            run_tv_regalloc_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::SqlBtree => {
            run_sql_btree_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::SqlVdbe => {
            run_sql_vdbe_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::Generic => {
            run_generic_store_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
    };

    // 5. Build, verify, and atomically persist ReflectivePromotionReceipt + ReflectiveWhyProvenance.
    let spec_id = compute_candidate_spec_id(callee_name, callee_ssa_blake3);
    let mut receipt = ReflectivePromotionReceipt {
        schema: REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1.to_string(),
        spec_id: spec_id.clone(),
        callee_name: callee_name.to_string(),
        callee_ssa_blake3: callee_ssa_blake3.to_string(),
        original_caller_path: original_path.display().to_string(),
        promoted_caller_path: promoted_path.display().to_string(),
        original_non_ws_bytes,
        promoted_non_ws_bytes,
        saved_non_ws_bytes,
        original_lines,
        promoted_lines,
        saved_lines,
        differential_vectors_checked,
        differential_parity_passed: true,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_promotion_receipt_blake3(&receipt);
    verify_promotion_receipt_integrity(&receipt).map_err(|e| {
        CliError::fail(
            e.code,
            format!(
                "internal promotion receipt self-check failed: {}",
                e.message
            ),
        )
    })?;

    reject_symlink_if_exists(&store_dir, "store dir")?;
    let promotions_dir = store_dir.join("promotions");
    let provenance_dir = store_dir.join("provenance");
    reject_symlink_if_exists(&promotions_dir, "store promotions dir")?;
    reject_symlink_if_exists(&provenance_dir, "store provenance dir")?;

    let receipt_path = promotions_dir.join(format!("{spec_id}.json"));
    let receipt_bytes = serde_json::to_vec_pretty(&receipt)
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
    write_file_atomic_checked(&receipt_path, &receipt_bytes)?;

    let (provenance_copies, rejected_alternatives) = match resolved_profile {
        ResolvedPromoteProfile::Blake3Streaming => (
            2u64,
            vec![
                "Inline copy-paste of compression core across streaming kernels (bloats proof surface and risks silent drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::LmsVerify => (
            5u64,
            vec![
                "Inline 3x duplication of 24-round Keccak-f[1600] permutation loops and FIPS 202 tables inside lms_verify.nssa (bloats proof surface and duplicates keccak_f1600.nssa)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::JsonUtf8 => (
            3u64,
            vec![
                "Inline duplication of the RFC 3629 multi-byte UTF-8 validation DFA across utf8_validate_simd.nssa, utf8_validate.nssa, and json_scan_validate.nssa (bloats proof surface and risks subtle surrogate/overlong drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::TvRegalloc => (
            5u64,
            vec![
                "Inline 5x duplication of entry-equation entailment and inserted-block rank verification loops inside tv_cfg_regalloc.nssa (bloats verifier proof surface and risks silent edge-entailment drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::SqlBtree => (
            20u64,
            vec![
                "Inline 20x duplication of page-bounded SQLite3 9-byte varint decode loops (including all 10 Vein #5 copies) inside sql_pager_btree.nssa (bloats pager proof surface and risks subtle page-boundary OOB drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::SqlVdbe => (
            11u64,
            vec![
                "Inline 11x duplication of flat VDBE bytecode emission blocks (including all 6 Vein #29 table-op blocks plus INSERT, BEGIN, COMMIT, ROLLBACK, PRAGMA_INTEGRITY_CHECK, header zeroing, and error-path INSERT rollback) inside sql_parser_vdbe.nssa (bloats parser proof surface and risks subtle VDBE ABI drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::Generic => (
            2u64,
            vec![
                "Inline copy-paste of repeated kernel core across callers (bloats proof surface and risks silent drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
    };

    let mut prov = ReflectiveWhyProvenance {
        schema: REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1.to_string(),
        spec_id: spec_id.clone(),
        candidate_name: callee_name.to_string(),
        created_utc: format_utc_timestamp_now(),
        motivating_friction: format!(
            "Verified reflective store-node promotion of `{}` -> `{}` via call_sw @{callee_name}#{callee_ssa_blake3} (saved {saved_lines} lines / {saved_non_ws_bytes} non-ws bytes; differential parity passed across {differential_vectors_checked} vectors)",
            original_path.display(),
            promoted_path.display()
        ),
        required_invariant: format!(
            "Exact alpha-normalized call_sw binding to `{callee_name}` (`ssa_blake3={callee_ssa_blake3}`), strictly disjoint callee writable extents, positive subtractive non-ws byte reduction ({original_non_ws_bytes} -> {promoted_non_ws_bytes}), and 100% bit-for-bit output/state parity across {differential_vectors_checked} deterministic differential vectors."
        ),
        copies: provenance_copies,
        est_removable_lines: saved_lines,
        est_removable_non_ws_bytes: saved_non_ws_bytes,
        rejected_alternatives,
        ablation_witness_blake3: receipt.receipt_blake3.clone(),
        counterexample_if_removed: format!(
            "Mutating or removing store node `{callee_name}` (`{callee_ssa_blake3}`) fails closed with E_PROMOTE_CALLEE_HASH_MISMATCH / E_SW_STORE_MISSING_DEPENDENCY and forfeits {saved_non_ws_bytes} non-ws bytes ({saved_lines} lines) of verified subtractive savings."
        ),
        recommended_action: ACTION_PROMOTE_STORE_NODE.to_string(),
        provenance_blake3: String::new(),
    };
    prov.provenance_blake3 = compute_why_provenance_blake3(&prov);
    verify_why_provenance_integrity(&prov).map_err(|e| {
        CliError::fail(
            e.code,
            format!(
                "internal promotion provenance self-check failed: {}",
                e.message
            ),
        )
    })?;

    let prov_path = provenance_dir.join(format!("{spec_id}.json"));
    let prov_bytes = serde_json::to_vec_pretty(&prov)
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
    write_file_atomic_checked(&prov_path, &prov_bytes)?;

    match format {
        OutputFormat::Json => emit_json_value(&receipt)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE PROMOTE (VERIFIED): callee={} ssa_blake3={}",
                receipt.callee_name, receipt.callee_ssa_blake3
            );
            println!(
                "  subtractive savings : -{} non-ws bytes ({} -> {}), -{} lines ({} -> {})",
                receipt.saved_non_ws_bytes,
                receipt.original_non_ws_bytes,
                receipt.promoted_non_ws_bytes,
                receipt.saved_lines,
                receipt.original_lines,
                receipt.promoted_lines
            );
            println!(
                "  differential parity : passed ({} vectors)",
                receipt.differential_vectors_checked
            );
            println!("  spec_id             : {}", receipt.spec_id);
            println!("  receipt_blake3      : {}", receipt.receipt_blake3);
            println!("  receipt_path        : {}", receipt_path.display());
            println!("  provenance_path     : {}", prov_path.display());
        }
    }
    Ok(())
}

pub(crate) fn cmd_store_optimize_loop(args: &[String]) -> Result<(), CliError> {
    use noble_tools::rsi_store_loop::{
        parse_stage1_tcb_role, run_autonomous_rsi_store_loop, AutonomousRsiLoopConfig,
        DEFAULT_RSI_DST_SEED, DEFAULT_RSI_DST_VECTOR_COUNT, MIN_RSI_DST_VECTOR_COUNT,
    };

    let mut kernel_path: Option<PathBuf> = None;
    let mut role_raw: Option<String> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut inject_mutant = false;
    let mut dst_seed = DEFAULT_RSI_DST_SEED;
    let mut dst_vector_count = DEFAULT_RSI_DST_VECTOR_COUNT;
    let mut format = OutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--kernel" => take_unique_path_arg(
                args,
                &mut i,
                &mut kernel_path,
                "--kernel",
                "a .nssa file path",
                "noble store optimize-loop",
            )?,
            "--role" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--role requires a Stage-1 TCB role name"))?;
                if role_raw.is_some() {
                    return Err(CliError::usage(
                        "duplicate `--role` option for `noble store optimize-loop`",
                    ));
                }
                role_raw = Some(val.clone());
                i += 2;
            }
            "--store-dir" => take_unique_path_arg(
                args,
                &mut i,
                &mut store_dir,
                "--store-dir",
                "a directory path",
                "noble store optimize-loop",
            )?,
            "--inject-mutant" => {
                inject_mutant = true;
                i += 1;
            }
            "--seed" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--seed requires a u64 value"))?;
                dst_seed = val
                    .parse::<u64>()
                    .map_err(|_| CliError::usage(format!("invalid u64 `{val}` for `--seed`")))?;
                i += 2;
            }
            "--vectors" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--vectors requires a positive integer"))?;
                dst_vector_count = val.parse::<usize>().map_err(|_| {
                    CliError::usage(format!("invalid usize `{val}` for `--vectors`"))
                })?;
                if dst_vector_count < MIN_RSI_DST_VECTOR_COUNT {
                    return Err(CliError::usage(format!(
                        "`--vectors` must be >= {MIN_RSI_DST_VECTOR_COUNT}"
                    )));
                }
                i += 2;
            }
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            "-h" | "--help" => {
                println!(
                    "usage: noble store optimize-loop --kernel <PATH.nssa> --role <ROLE> --store-dir <DIR> [--inject-mutant] [--seed <u64>] [--vectors <N>] [--json]"
                );
                return Ok(());
            }
            other => {
                if let Some(val) = other.strip_prefix("--kernel=") {
                    set_unique_path(
                        &mut kernel_path,
                        "--kernel",
                        val,
                        "noble store optimize-loop",
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--role=") {
                    if role_raw.is_some() {
                        return Err(CliError::usage(
                            "duplicate `--role` option for `noble store optimize-loop`",
                        ));
                    }
                    role_raw = Some(val.to_string());
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--store-dir=") {
                    set_unique_path(
                        &mut store_dir,
                        "--store-dir",
                        val,
                        "noble store optimize-loop",
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--seed=") {
                    dst_seed = val.parse::<u64>().map_err(|_| {
                        CliError::usage(format!("invalid u64 `{val}` for `--seed=`"))
                    })?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--vectors=") {
                    dst_vector_count = val.parse::<usize>().map_err(|_| {
                        CliError::usage(format!("invalid usize `{val}` for `--vectors=`"))
                    })?;
                    if dst_vector_count < MIN_RSI_DST_VECTOR_COUNT {
                        return Err(CliError::usage(format!(
                            "`--vectors` must be >= {MIN_RSI_DST_VECTOR_COUNT}"
                        )));
                    }
                    i += 1;
                } else {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble store optimize-loop`"
                    )));
                }
            }
        }
    }

    let kernel_path = kernel_path.ok_or_else(|| {
        CliError::usage("`noble store optimize-loop` requires `--kernel <PATH.nssa>`")
    })?;
    let role_raw = role_raw
        .ok_or_else(|| CliError::usage("`noble store optimize-loop` requires `--role <ROLE>`"))?;
    let store_dir = store_dir.ok_or_else(|| {
        CliError::usage("`noble store optimize-loop` requires `--store-dir <DIR>`")
    })?;
    let role = parse_stage1_tcb_role(&role_raw).map_err(|msg| CliError::usage(msg))?;

    let config = AutonomousRsiLoopConfig {
        kernel_path,
        role,
        store_dir,
        inject_mutant,
        dst_seed,
        dst_vector_count,
    };
    let receipt = run_autonomous_rsi_store_loop(&config)
        .map_err(|msg| CliError::fail("E_STORE_OPTIMIZE_LOOP", msg))?;

    match format {
        OutputFormat::Json => emit_json_value(&receipt)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE OPTIMIZE-LOOP (VERIFIED): role={} fn={} gen {} -> {}",
                receipt.role,
                receipt.kernel_fn_name,
                receipt.hotswap_old_generation,
                receipt.hotswap_new_generation
            );
            println!(
                "  spec_id (immutable) : {} (preserved={})",
                receipt.spec_id, receipt.spec_id_preserved
            );
            println!(
                "  code size (x86-64)  : {} B -> {} B (saved {} B, pareto={})",
                receipt.baseline_code_bytes,
                receipt.candidate_code_bytes,
                receipt.code_bytes_saved,
                receipt.pareto_improved
            );
            println!(
                "  ChaosControl DST    : passed={} mutant_killed={} lean_skipped={} kill_us={} shrunk_len={}",
                receipt.dst_vectors_passed,
                receipt.dst_mutant_killed,
                receipt.dst_mutant_lean_skipped,
                receipt.dst_mutant_kill_us,
                receipt.dst_shrunk_counterexample_len
            );
            println!(
                "  W^X hot-swap        : old_revoked={} active_rx={} revoked_rx={} gen1_live={} gen2_live={}",
                receipt.old_generation_revoked,
                receipt.active_rx_regions_after_hotswap,
                receipt.revoked_rx_regions_after_hotswap,
                receipt.gen1_live_vectors_verified,
                receipt.gen2_live_vectors_verified
            );
            println!("  receipt_blake3      : {}", receipt.receipt_blake3);
        }
    }
    Ok(())
}
