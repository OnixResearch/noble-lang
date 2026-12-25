#![forbid(unsafe_code)]
//! Live E2E tests for Noble's Vein #8 Verifier Store-Node Promotion:
//! - `kernels/verify/tv_cfg_entail_check.nssa` (`noble_tv_cfg_entail_check`) leaf store node
//! - `kernels/verify/tv_cfg_regalloc_store.nssa` (`tv_cfg_regalloc_store_check`)
//!   calling `noble_tv_cfg_entail_check` via `call_sw` at all 5 entailment sites
//! - `noble store promote --original <orig> --promoted <promoted> --callee <callee> --store-dir <dir>`
//! - `noble spec why <spec_id> --store-dir <dir>` verified provenance roundtrip & fail-closed controls

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use noble_ssa_ast::{
    parse_store_world_ssa, parse_store_world_ssa_with_resolver, AstError, CalleeLookup,
    ResolvedBuiltinCallee, ResolvedSwImport, ResolvedSwTarget, ScalarBinOp, StoreWorldSsaProgram,
    StoreWorldStmt,
};
use noble_store_core::reflective_ablation::{
    verify_promotion_receipt_integrity, verify_why_provenance_integrity,
    ReflectivePromotionReceipt, ReflectiveWhyProvenance, ACTION_PROMOTE_STORE_NODE,
    E_PROMOTION_RECEIPT_DIGEST_MISMATCH, REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1,
    REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1,
};

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn unique_test_dir(tag: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!(
        "noble-store-tv-regalloc-promotion-e2e-{tag}-{}-{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

struct SingleCalleeResolver<'a> {
    callee: &'a StoreWorldSsaProgram,
}

impl CalleeLookup for SingleCalleeResolver<'_> {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        _arity: usize,
        _callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        Err(AstError::new(
            "E_CALL_UNKNOWN_HASH",
            format!("no builtin `{hash_selector}`"),
        ))
    }

    fn resolve_sw(
        &self,
        hash_selector: &str,
        arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedSwTarget, AstError> {
        if hash_selector.trim() != self.callee.ssa_blake3() {
            return Err(AstError::new(
                "E_SW_CALLEE_UNKNOWN_HASH",
                format!(
                    "hash `{hash_selector}` != callee ssa_blake3 `{}`",
                    self.callee.ssa_blake3()
                ),
            ));
        }
        if arity != self.callee.arity() {
            return Err(AstError::new(
                "E_SW_CALLEE_ARITY_MISMATCH",
                format!("arity {arity} != {}", self.callee.arity()),
            ));
        }
        Ok(ResolvedSwTarget::V2Import(ResolvedSwImport {
            callee_idx,
            diagnostic_label: self.callee.fn_name().to_string(),
            import_id_hex: self.callee.ssa_blake3_hex().clone(),
            depth: self.callee.depth(),
            arity: self.callee.arity(),
            static_stack_bytes: self.callee.static_stack_bound_bytes(),
            entry_pre: self.callee.entry_pre().clone(),
        }))
    }
}

struct MemRegion {
    base: u64,
    bytes: Vec<u8>,
}

impl MemRegion {
    fn new(base: u64, len: usize) -> Self {
        Self {
            base,
            bytes: vec![0u8; len],
        }
    }

    fn contains(&self, addr: u64, len: u64) -> bool {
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
enum Flow {
    Continue,
    Break,
}

fn mem_read(regions: &[MemRegion], addr: u64, len: usize) -> [u8; 8] {
    let len_u64 = u64::try_from(len).expect("len u64");
    let end = addr.checked_add(len_u64).expect("addr overflow");
    for reg in regions {
        let reg_end = reg.base + u64::try_from(reg.bytes.len()).expect("reg len");
        if addr >= reg.base && end <= reg_end {
            let off = usize::try_from(addr - reg.base).expect("off usize");
            let mut out = [0u8; 8];
            out[..len].copy_from_slice(&reg.bytes[off..off + len]);
            return out;
        }
    }
    panic!("OOB {len}-byte read at 0x{addr:x}");
}

fn mem_write(regions: &mut [MemRegion], addr: u64, data: &[u8]) {
    let len = data.len();
    let len_u64 = u64::try_from(len).expect("len u64");
    let end = addr.checked_add(len_u64).expect("addr overflow");
    for reg in regions {
        let reg_end = reg.base + u64::try_from(reg.bytes.len()).expect("reg len");
        if addr >= reg.base && end <= reg_end {
            let off = usize::try_from(addr - reg.base).expect("off usize");
            reg.bytes[off..off + len].copy_from_slice(data);
            return;
        }
    }
    panic!("OOB {len}-byte write at 0x{addr:x}");
}

fn eval_binop(op: ScalarBinOp, a: u64, b: u64) -> u64 {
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

fn eval_stmt(
    stmt: &StoreWorldStmt,
    slots: &mut [u64],
    regions: &mut [MemRegion],
    sw_store: &BTreeMap<String, &StoreWorldSsaProgram>,
    depth: usize,
) -> Flow {
    match stmt {
        StoreWorldStmt::Nop => Flow::Continue,
        StoreWorldStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Flow::Continue
        }
        StoreWorldStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Flow::Continue
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = eval_binop(*op, slots[*lhs], slots[*rhs]);
            Flow::Continue
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            slots[*dst] = u64::from_le_bytes(mem_read(regions, addr, width.byte_len()));
            Flow::Continue
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let raw = mem_read(regions, addr, n);
            let mut acc = 0u64;
            for b in &raw[..n] {
                acc = (acc << 8) | u64::from(*b);
            }
            slots[*dst] = acc;
            Flow::Continue
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let le = slots[*val].to_le_bytes();
            mem_write(regions, addr, &le[..n]);
            Flow::Continue
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let be = slots[*val].to_be_bytes();
            mem_write(regions, addr, &be[8 - n..8]);
            Flow::Continue
        }
        StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash,
            args: _,
        } => panic!("unexpected builtin call #{callee_hash}"),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash,
            args,
        } => {
            assert!(depth < 64, "call_sw depth overflow");
            let callee = *sw_store
                .get(callee_hash.as_str())
                .unwrap_or_else(|| panic!("callee #{callee_hash} missing in store"));
            let mut call_args = [0u64; 4];
            for (i, &s) in args.iter().take(4).enumerate() {
                call_args[i] = slots[s];
            }
            for &(arg_idx, extent_len) in &callee.entry_pre().readable_const {
                let ptr = call_args[arg_idx];
                assert!(
                    regions.iter().any(|r| r.contains(ptr, extent_len)),
                    "callee readable arg {arg_idx} [0x{ptr:x}..+{extent_len}) OOB"
                );
            }
            let mut spans = Vec::new();
            for &(arg_idx, extent_len) in &callee.entry_pre().writable_const {
                let ptr = call_args[arg_idx];
                assert!(
                    regions.iter().any(|r| r.contains(ptr, extent_len)),
                    "callee writable arg {arg_idx} [0x{ptr:x}..+{extent_len}) OOB"
                );
                let end = ptr + extent_len;
                for &(prev_s, prev_e) in &spans {
                    assert!(
                        !(ptr < prev_e && prev_s < end),
                        "callee writable args alias: [0x{ptr:x}..0x{end:x}) vs [0x{prev_s:x}..0x{prev_e:x})"
                    );
                }
                spans.push((ptr, end));
            }
            slots[*dst] =
                eval_store_world_ssa_with_store(callee, call_args, regions, sw_store, depth + 1);
            Flow::Continue
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_stmt(then_body, slots, regions, sw_store, depth)
            } else {
                eval_stmt(else_body, slots, regions, sw_store, depth)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = slots[*count_slot];
            assert!(cnt <= 1_000_000, "for loop cap exceeded: {cnt}");
            slots[*iter_slot] = 0;
            for i in 0..cnt {
                match eval_stmt(body, slots, regions, sw_store, depth) {
                    Flow::Continue => slots[*iter_slot] = i.wrapping_add(1),
                    Flow::Break => break,
                }
            }
            Flow::Continue
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if slots[*cond_slot] != 0 {
                Flow::Break
            } else {
                Flow::Continue
            }
        }
        StoreWorldStmt::Pair(a, b) => match eval_stmt(a, slots, regions, sw_store, depth) {
            Flow::Continue => eval_stmt(b, slots, regions, sw_store, depth),
            Flow::Break => Flow::Break,
        },
    }
}

fn eval_store_world_ssa_with_store(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    regions: &mut [MemRegion],
    sw_store: &BTreeMap<String, &StoreWorldSsaProgram>,
    depth: usize,
) -> u64 {
    let mut slots = vec![0u64; prog.num_slots()];
    let n = prog.arity().min(4);
    slots[..n].copy_from_slice(&args[..n]);
    match eval_stmt(prog.body(), &mut slots, regions, sw_store, depth) {
        Flow::Continue => slots[prog.ret_slot()],
        Flow::Break => panic!("break_if escaped top-level body"),
    }
}

fn count_lines_and_non_ws_bytes(src: &str) -> (u64, u64) {
    let lines = u64::try_from(src.lines().count()).unwrap_or(0);
    let non_ws = src
        .lines()
        .map(|line| {
            let code = match line.find("//") {
                Some(pos) => &line[..pos],
                None => line,
            };
            u64::try_from(code.bytes().filter(|b| !b.is_ascii_whitespace()).count()).unwrap_or(0)
        })
        .sum();
    (lines, non_ws)
}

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

fn put_u16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

#[derive(Clone, Copy)]
struct CfgSrcOpRec {
    kind: u16,
    bin_op: u16,
    dst: u32,
    lhs: u32,
    rhs: u32,
    imm: u64,
}

#[derive(Clone, Copy)]
struct CfgSrcBlkRec {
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
struct CfgTgtOpRec {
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
struct CfgTgtBlkRec {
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
struct CfgLocEqRec {
    loc_id: u32,
    val_tag: u32,
    val_data: u64,
}

struct CfgWitnessBuilder {
    arity: u64,
    src_entry: u64,
    tgt_entry: u64,
    peak_stack_bytes: u64,
    src_blocks: Vec<CfgSrcBlkRec>,
    tgt_blocks: Vec<CfgTgtBlkRec>,
    entry_spans: Vec<(u32, u32)>,
    src_ops: Vec<CfgSrcOpRec>,
    tgt_ops: Vec<CfgTgtOpRec>,
    entry_eqs: Vec<CfgLocEqRec>,
}

impl CfgWitnessBuilder {
    fn encode(&self) -> Vec<u8> {
        let mut buf = vec![0u8; CFG_BUF_LEN];
        put_u64(&mut buf, 0, CFG_MAGIC);
        put_u64(&mut buf, 8, self.arity);
        put_u64(&mut buf, 16, self.src_entry);
        put_u64(&mut buf, 24, self.tgt_entry);
        put_u64(&mut buf, 32, self.src_blocks.len() as u64);
        put_u64(&mut buf, 40, self.tgt_blocks.len() as u64);
        put_u64(&mut buf, 48, self.peak_stack_bytes);
        let counts = (self.src_ops.len() as u64)
            | ((self.tgt_ops.len() as u64) << 16)
            | ((self.entry_eqs.len() as u64) << 32);
        put_u64(&mut buf, 56, counts);

        for (i, sb) in self.src_blocks.iter().enumerate() {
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
        for (i, tb) in self.tgt_blocks.iter().enumerate() {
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
        for (i, &(st, ln)) in self.entry_spans.iter().enumerate() {
            let b = 2112 + i * 8;
            put_u32(&mut buf, b, st);
            put_u32(&mut buf, b + 4, ln);
        }
        for (i, op) in self.src_ops.iter().enumerate() {
            let b = 2368 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u32(&mut buf, b + 4, op.dst);
            put_u32(&mut buf, b + 8, op.lhs);
            put_u32(&mut buf, b + 12, op.rhs);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, op) in self.tgt_ops.iter().enumerate() {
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
        for (i, eq) in self.entry_eqs.iter().enumerate() {
            let b = 20_800 + i * 16;
            put_u32(&mut buf, b, eq.loc_id);
            put_u32(&mut buf, b + 4, eq.val_tag);
            put_u64(&mut buf, b + 8, eq.val_data);
        }
        buf
    }

    fn append_eq_to_block(&mut self, blk_idx: usize, extra: CfgLocEqRec) {
        let (st, ln) = self.entry_spans[blk_idx];
        let mut copy = self.entry_eqs[st as usize..(st + ln) as usize].to_vec();
        copy.push(extra);
        let new_st = self.entry_eqs.len() as u32;
        let new_ln = copy.len() as u32;
        self.entry_eqs.extend(copy);
        self.entry_spans[blk_idx] = (new_st, new_ln);
    }
}

fn cs_eqs() -> Vec<CfgLocEqRec> {
    CALLEE_SAVED_REGS
        .iter()
        .map(|&r| CfgLocEqRec {
            loc_id: u32::from(r),
            val_tag: 2,
            val_data: u64::from(r),
        })
        .collect()
}

fn build_cfg_pos_split_loop_hoisted_spill() -> CfgWitnessBuilder {
    let mut eqs = Vec::new();
    let mut spans = Vec::new();

    let s0 = eqs.len() as u32;
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RDI),
        val_tag: 1,
        val_data: 0,
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RSI),
        val_tag: 1,
        val_data: 1,
    });
    eqs.extend(cs_eqs());
    spans.push((s0, eqs.len() as u32 - s0));

    let s1 = eqs.len() as u32;
    eqs.push(CfgLocEqRec {
        loc_id: 14,
        val_tag: 1,
        val_data: 0,
    });
    eqs.push(CfgLocEqRec {
        loc_id: 15,
        val_tag: 1,
        val_data: 1,
    });
    eqs.extend(cs_eqs());
    spans.push((s1, eqs.len() as u32 - s1));

    let s2 = eqs.len() as u32;
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RAX),
        val_tag: 1,
        val_data: 2,
    });
    eqs.push(CfgLocEqRec {
        loc_id: 14,
        val_tag: 1,
        val_data: 0,
    });
    eqs.push(CfgLocEqRec {
        loc_id: 15,
        val_tag: 1,
        val_data: 1,
    });
    eqs.extend(cs_eqs());
    spans.push((s2, eqs.len() as u32 - s2));

    let s3 = eqs.len() as u32;
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RAX),
        val_tag: 1,
        val_data: 2,
    });
    eqs.push(CfgLocEqRec {
        loc_id: 14,
        val_tag: 1,
        val_data: 0,
    });
    eqs.push(CfgLocEqRec {
        loc_id: 15,
        val_tag: 1,
        val_data: 1,
    });
    eqs.extend(cs_eqs());
    spans.push((s3, eqs.len() as u32 - s3));

    let s4 = eqs.len() as u32;
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RAX),
        val_tag: 1,
        val_data: 2,
    });
    eqs.extend(cs_eqs());
    spans.push((s4, eqs.len() as u32 - s4));

    CfgWitnessBuilder {
        arity: 2,
        src_entry: 0,
        tgt_entry: 0,
        peak_stack_bytes: 16,
        src_blocks: vec![
            CfgSrcBlkRec {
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
            CfgSrcBlkRec {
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
            CfgSrcBlkRec {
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
            CfgSrcBlkRec {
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
            CfgTgtBlkRec {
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
            CfgTgtBlkRec {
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
            CfgTgtBlkRec {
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
            CfgTgtBlkRec {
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
            CfgTgtBlkRec {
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
            CfgSrcOpRec {
                kind: 0,
                bin_op: 0,
                dst: 2,
                lhs: 0,
                rhs: 0,
                imm: 0,
            },
            CfgSrcOpRec {
                kind: 2,
                bin_op: 0,
                dst: 2,
                lhs: 2,
                rhs: 1,
                imm: 0,
            },
        ],
        tgt_ops: vec![
            CfgTgtOpRec {
                kind: 2,
                bin_op: 0,
                dst_or_slot: 0,
                src1: REG_RDI,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 2,
                bin_op: 0,
                dst_or_slot: 1,
                src1: REG_RSI,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 1,
                bin_op: 0,
                dst_or_slot: REG_RAX,
                src1: 0,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 3,
                bin_op: 0,
                dst_or_slot: REG_RCX,
                src1: 0,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 3,
                bin_op: 0,
                dst_or_slot: REG_RDX,
                src1: 1,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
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
}

fn build_cfg_pos_parcopy_and_cs_spill() -> CfgWitnessBuilder {
    let mut eqs = Vec::new();
    let mut spans = Vec::new();

    let s0 = eqs.len() as u32;
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RDI),
        val_tag: 1,
        val_data: 0,
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RSI),
        val_tag: 1,
        val_data: 1,
    });
    eqs.extend(cs_eqs());
    spans.push((s0, eqs.len() as u32 - s0));

    let s1 = eqs.len() as u32;
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RBX),
        val_tag: 1,
        val_data: 0,
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R12),
        val_tag: 1,
        val_data: 1,
    });
    eqs.push(CfgLocEqRec {
        loc_id: 14,
        val_tag: 2,
        val_data: u64::from(REG_RBX),
    });
    eqs.push(CfgLocEqRec {
        loc_id: 15,
        val_tag: 2,
        val_data: u64::from(REG_R12),
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R13),
        val_tag: 2,
        val_data: u64::from(REG_R13),
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R14),
        val_tag: 2,
        val_data: u64::from(REG_R14),
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R15),
        val_tag: 2,
        val_data: u64::from(REG_R15),
    });
    spans.push((s1, eqs.len() as u32 - s1));

    let s2 = eqs.len() as u32;
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R10),
        val_tag: 1,
        val_data: 1,
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R11),
        val_tag: 1,
        val_data: 0,
    });
    eqs.push(CfgLocEqRec {
        loc_id: 14,
        val_tag: 2,
        val_data: u64::from(REG_RBX),
    });
    eqs.push(CfgLocEqRec {
        loc_id: 15,
        val_tag: 2,
        val_data: u64::from(REG_R12),
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R13),
        val_tag: 2,
        val_data: u64::from(REG_R13),
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R14),
        val_tag: 2,
        val_data: u64::from(REG_R14),
    });
    eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_R15),
        val_tag: 2,
        val_data: u64::from(REG_R15),
    });
    spans.push((s2, eqs.len() as u32 - s2));

    CfgWitnessBuilder {
        arity: 2,
        src_entry: 0,
        tgt_entry: 0,
        peak_stack_bytes: 16,
        src_blocks: vec![CfgSrcBlkRec {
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
            CfgTgtBlkRec {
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
            CfgTgtBlkRec {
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
            CfgTgtBlkRec {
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
        src_ops: vec![CfgSrcOpRec {
            kind: 2,
            bin_op: 5,
            dst: 2,
            lhs: 0,
            rhs: 1,
            imm: 0,
        }],
        tgt_ops: vec![
            CfgTgtOpRec {
                kind: 2,
                bin_op: 0,
                dst_or_slot: 0,
                src1: REG_RBX,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 2,
                bin_op: 0,
                dst_or_slot: 1,
                src1: REG_R12,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 5,
                bin_op: 0,
                dst_or_slot: REG_RBX,
                src1: REG_RDI,
                src2_or_dst2: REG_R12,
                par_src2: REG_RSI,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 5,
                bin_op: 0,
                dst_or_slot: REG_R10,
                src1: REG_R12,
                src2_or_dst2: REG_R11,
                par_src2: REG_RBX,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 4,
                bin_op: 5,
                dst_or_slot: REG_RAX,
                src1: REG_R11,
                src2_or_dst2: REG_R10,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 3,
                bin_op: 0,
                dst_or_slot: REG_RBX,
                src1: 0,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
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
}

fn build_cfg_pos_6arg_copy_all_ops() -> CfgWitnessBuilder {
    let mut eqs = Vec::new();
    for (i, &r) in ABI_ARG_REGS.iter().enumerate() {
        eqs.push(CfgLocEqRec {
            loc_id: u32::from(r),
            val_tag: 1,
            val_data: i as u64,
        });
    }
    eqs.extend(cs_eqs());
    let len0 = eqs.len() as u32;
    CfgWitnessBuilder {
        arity: 6,
        src_entry: 0,
        tgt_entry: 0,
        peak_stack_bytes: 0,
        src_blocks: vec![CfgSrcBlkRec {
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
        tgt_blocks: vec![CfgTgtBlkRec {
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
            CfgSrcOpRec {
                kind: 2,
                bin_op: 0,
                dst: 6,
                lhs: 0,
                rhs: 1,
                imm: 0,
            },
            CfgSrcOpRec {
                kind: 2,
                bin_op: 2,
                dst: 7,
                lhs: 2,
                rhs: 3,
                imm: 0,
            },
            CfgSrcOpRec {
                kind: 2,
                bin_op: 5,
                dst: 8,
                lhs: 4,
                rhs: 5,
                imm: 0,
            },
            CfgSrcOpRec {
                kind: 2,
                bin_op: 3,
                dst: 9,
                lhs: 6,
                rhs: 7,
                imm: 0,
            },
            CfgSrcOpRec {
                kind: 1,
                bin_op: 0,
                dst: 10,
                lhs: 9,
                rhs: 0,
                imm: 0,
            },
        ],
        tgt_ops: vec![
            CfgTgtOpRec {
                kind: 4,
                bin_op: 0,
                dst_or_slot: REG_R10,
                src1: REG_RDI,
                src2_or_dst2: REG_RSI,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 4,
                bin_op: 2,
                dst_or_slot: REG_R11,
                src1: REG_RDX,
                src2_or_dst2: REG_RCX,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 4,
                bin_op: 5,
                dst_or_slot: REG_R8,
                src1: REG_R8,
                src2_or_dst2: REG_R9,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 4,
                bin_op: 3,
                dst_or_slot: REG_R10,
                src1: REG_R10,
                src2_or_dst2: REG_R11,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
                kind: 0,
                bin_op: 0,
                dst_or_slot: REG_RDX,
                src1: REG_R10,
                src2_or_dst2: 0,
                par_src2: 0,
                reserved: 0,
                imm: 0,
            },
            CfgTgtOpRec {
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
}

#[test]
fn tv_cfg_regalloc_store_linked_matches_original_bit_for_bit() {
    let root = repo_root();
    let callee_src = fs::read_to_string(root.join("kernels/verify/tv_cfg_entail_check.nssa"))
        .expect("read tv_cfg_entail_check.nssa");
    let orig_src = fs::read_to_string(root.join("kernels/verify/tv_cfg_regalloc.nssa"))
        .expect("read tv_cfg_regalloc.nssa");
    let promoted_src = fs::read_to_string(root.join("kernels/verify/tv_cfg_regalloc_store.nssa"))
        .expect("read tv_cfg_regalloc_store.nssa");

    let callee_prog = parse_store_world_ssa(&callee_src).expect("parse tv_cfg_entail_check.nssa");
    let orig_prog = parse_store_world_ssa(&orig_src).expect("parse tv_cfg_regalloc.nssa");
    let resolver = SingleCalleeResolver {
        callee: &callee_prog,
    };
    let promoted_prog = parse_store_world_ssa_with_resolver(&promoted_src, &resolver)
        .expect("parse tv_cfg_regalloc_store.nssa with callee resolver");

    assert_eq!(callee_prog.fn_name(), "noble_tv_cfg_entail_check");
    assert_eq!(promoted_prog.fn_name(), "tv_cfg_regalloc_store_check");
    assert_eq!(
        promoted_prog.sw_imports().len(),
        1,
        "promoted kernel must have exactly 1 deduplicated call_sw store import across all 5 sites"
    );
    assert_eq!(
        promoted_prog.sw_imports()[0].import_id_hex.as_str(),
        callee_prog.ssa_blake3(),
        "call_sw import hash must match noble_tv_cfg_entail_check exact ssa_blake3"
    );
    assert_eq!(
        callee_prog.entry_pre().readable_const,
        vec![(0, 32_768)],
        "tv_cfg_entail_check must declare 32,768 B read-only %witness"
    );
    assert_eq!(
        callee_prog.entry_pre().writable_const,
        vec![(1, 4_096)],
        "tv_cfg_entail_check must declare 4,096 B %work matching tv_cfg_regalloc ABI"
    );
    assert_eq!(
        promoted_prog.entry_pre().readable_const,
        vec![(0, 32_768)],
        "tv_cfg_regalloc_store must preserve exact 32,768 B readable %witness ABI"
    );
    assert_eq!(
        promoted_prog.entry_pre().writable_const,
        vec![(1, 4_096)],
        "tv_cfg_regalloc_store must preserve exact 4,096 B writable %work ABI"
    );

    let (orig_lines, orig_non_ws) = count_lines_and_non_ws_bytes(&orig_src);
    let (prom_lines, prom_non_ws) = count_lines_and_non_ws_bytes(&promoted_src);
    let saved_non_ws = orig_non_ws.saturating_sub(prom_non_ws);
    let saved_lines = orig_lines.saturating_sub(prom_lines);
    assert!(
        orig_non_ws > prom_non_ws && saved_non_ws >= 2000,
        "promoted kernel must save >= 2,000 real non_ws_bytes (orig={orig_non_ws}, prom={prom_non_ws}, saved={saved_non_ws})"
    );
    assert!(
        orig_lines > prom_lines && saved_lines >= 100,
        "promoted kernel must save >= 100 lines (orig={orig_lines}, prom={prom_lines}, saved={saved_lines})"
    );

    let empty_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    let mut sw_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    sw_store.insert(callee_prog.ssa_blake3().to_string(), &callee_prog);

    const WITNESS_BASE: u64 = 0x1000_0000;
    const WORK_BASE: u64 = 0x2000_0000;
    const NO_RANK_CHECK: u64 = 0x1_0000_0000;

    // 0. Standalone leaf sanity checks for `noble_tv_cfg_entail_check` (zero writes to %witness or %work).
    {
        let base_w = build_cfg_pos_parcopy_and_cs_spill().encode();
        let mut work_ok = vec![0u8; 4_096];
        // Populate abs_env matching T1 entry equations of parcopy_and_cs_spill
        put_u64(&mut work_ok, usize::from(REG_RBX) * 16, 1);
        put_u64(&mut work_ok, usize::from(REG_RBX) * 16 + 8, 0);
        put_u64(&mut work_ok, usize::from(REG_R12) * 16, 1);
        put_u64(&mut work_ok, usize::from(REG_R12) * 16 + 8, 1);
        put_u64(&mut work_ok, 14 * 16, 2);
        put_u64(&mut work_ok, 14 * 16 + 8, u64::from(REG_RBX));
        put_u64(&mut work_ok, 15 * 16, 2);
        put_u64(&mut work_ok, 15 * 16 + 8, u64::from(REG_R12));
        for &r in &[REG_R13, REG_R14, REG_R15] {
            put_u64(&mut work_ok, usize::from(r) * 16, 2);
            put_u64(&mut work_ok, usize::from(r) * 16 + 8, u64::from(r));
        }

        let mut work_mismatch = work_ok.clone();
        put_u64(&mut work_mismatch, usize::from(REG_RBX) * 16 + 8, 99);

        let mut bad_span_w = base_w.clone();
        put_u32(&mut bad_span_w, 2112 + 8, 500);
        put_u32(&mut bad_span_w, 2112 + 12, 20);

        let mut bad_loc_w = base_w.clone();
        let t1_st = u32::from_le_bytes(bad_loc_w[2112 + 8..2112 + 12].try_into().unwrap()) as usize;
        put_u32(&mut bad_loc_w, 20_800 + t1_st * 16, 46);

        let leaf_cases: [(&str, &[u8], &[u8], u64, u64, i64); 7] = [
            ("leaf_valid_no_rank", &base_w, &work_ok, 1, NO_RANK_CHECK, 0),
            ("leaf_valid_rank_dec", &base_w, &work_ok, 1, 2, 0),
            ("leaf_rank_cycle_eq", &base_w, &work_ok, 1, 1, -2),
            ("leaf_entail_mismatch", &base_w, &work_mismatch, 1, 2, -9),
            (
                "leaf_oob_succ_idx",
                &base_w,
                &work_ok,
                32,
                NO_RANK_CHECK,
                -1,
            ),
            (
                "leaf_oob_eq_span",
                &bad_span_w,
                &work_ok,
                1,
                NO_RANK_CHECK,
                -1,
            ),
            (
                "leaf_oob_eq_loc",
                &bad_loc_w,
                &work_ok,
                1,
                NO_RANK_CHECK,
                -1,
            ),
        ];

        for (label, wit, wrk, succ_idx, cur_rank, expected_rc) in leaf_cases {
            let mut mem = [
                MemRegion::new(WITNESS_BASE, CFG_BUF_LEN),
                MemRegion::new(WORK_BASE, 4_096),
            ];
            mem[0].bytes.copy_from_slice(wit);
            mem[1].bytes.copy_from_slice(wrk);
            let wit_before = mem[0].bytes.clone();
            let wrk_before = mem[1].bytes.clone();

            let got = eval_store_world_ssa_with_store(
                &callee_prog,
                [WITNESS_BASE, WORK_BASE, succ_idx, cur_rank],
                &mut mem,
                &empty_store,
                0,
            );
            assert_eq!(got as i64, expected_rc, "{label}: leaf rc mismatch");
            assert_eq!(mem[0].bytes, wit_before, "{label}: leaf mutated %witness");
            assert_eq!(mem[1].bytes, wrk_before, "{label}: leaf mutated %work");
        }
    }

    // 1. Differential parity across 22 valid + adversarial (-1..-9 + all 5 call_sw sites) vectors.
    let mut vectors: Vec<(&str, Vec<u8>, u64, u64, i64)> = Vec::new();
    let pos1 = build_cfg_pos_split_loop_hoisted_spill().encode();
    let pos2 = build_cfg_pos_parcopy_and_cs_spill().encode();
    let pos3 = build_cfg_pos_6arg_copy_all_ops().encode();
    vectors.push(("cfg_pos_split_loop_spill", pos1.clone(), CFG_MIN_LEN, 0, 0));
    vectors.push(("cfg_pos_parcopy_cs_spill", pos2, CFG_MIN_LEN, 0, 0));
    vectors.push(("cfg_pos_6arg_all_ops", pos3, CFG_MIN_LEN, 0, 0));
    vectors.push(("cfg_pos_max_len_32768", pos1.clone(), 32_768, 0, 0));

    // -1: E_HDR_INVALID
    let mut bad_magic = pos1.clone();
    put_u64(&mut bad_magic, 0, 0xDEAD_BEEF);
    vectors.push(("cfg_neg_bad_magic", bad_magic, CFG_MIN_LEN, 0, -1));
    vectors.push(("cfg_neg_trunc_len", pos1.clone(), CFG_MIN_LEN - 1, 0, -1));
    vectors.push(("cfg_neg_nonzero_flags", pos1, CFG_MIN_LEN, 1, -1));

    // -2: E_ENTRY_EQ_INVALID
    let mut dup_w = build_cfg_pos_6arg_copy_all_ops();
    dup_w.entry_eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RDI),
        val_tag: 1,
        val_data: 0,
    });
    dup_w.entry_spans[0].1 += 1;
    vectors.push(("cfg_neg_dup_entry_loc", dup_w.encode(), CFG_MIN_LEN, 0, -2));

    let mut bad_cs = build_cfg_pos_6arg_copy_all_ops();
    bad_cs.entry_eqs.push(CfgLocEqRec {
        loc_id: u32::from(REG_RAX),
        val_tag: 2,
        val_data: u64::from(REG_RAX),
    });
    bad_cs.entry_spans[0].1 += 1;
    vectors.push((
        "cfg_neg_bad_saved_cs_reg",
        bad_cs.encode(),
        CFG_MIN_LEN,
        0,
        -2,
    ));

    // -3: E_ENTRY_CONTRACT_FAIL (Site 1 call_sw failure)
    let mut sm0 = build_cfg_pos_6arg_copy_all_ops();
    sm0.entry_eqs.push(CfgLocEqRec {
        loc_id: 14,
        val_tag: 3,
        val_data: 0,
    });
    sm0.entry_spans[0].1 += 1;
    vectors.push(("cfg_neg_entry_stackmem0", sm0.encode(), CFG_MIN_LEN, 0, -3));

    // -4: E_UNINIT_READ
    let mut uninit_rl = build_cfg_pos_split_loop_hoisted_spill();
    uninit_rl.tgt_ops[3].src1 = 2;
    uninit_rl.peak_stack_bytes = 24;
    vectors.push((
        "cfg_neg_uninit_reload",
        uninit_rl.encode(),
        CFG_MIN_LEN,
        0,
        -4,
    ));

    let mut uninit_mv = build_cfg_pos_6arg_copy_all_ops();
    uninit_mv.tgt_ops[5].src1 = REG_RAX;
    vectors.push(("cfg_neg_uninit_mov", uninit_mv.encode(), CFG_MIN_LEN, 0, -4));

    // -5: E_STACK_BOUND_EXCEEDED
    let mut ov_stk = build_cfg_pos_split_loop_hoisted_spill();
    ov_stk.peak_stack_bytes = 8;
    vectors.push((
        "cfg_neg_peak_stack_exceeded",
        ov_stk.encode(),
        CFG_MIN_LEN,
        0,
        -5,
    ));

    // -6: E_OP_MISMATCH
    let mut ins_alu = build_cfg_pos_split_loop_hoisted_spill();
    ins_alu.tgt_ops[0] = CfgTgtOpRec {
        kind: 4,
        bin_op: 0,
        dst_or_slot: REG_RAX,
        src1: REG_RDI,
        src2_or_dst2: REG_RSI,
        par_src2: 0,
        reserved: 0,
        imm: 0,
    };
    vectors.push((
        "cfg_neg_binop_in_inserted",
        ins_alu.encode(),
        CFG_MIN_LEN,
        0,
        -6,
    ));

    let mut uncons = build_cfg_pos_6arg_copy_all_ops();
    uncons.tgt_blocks[0].ops_len = 4;
    vectors.push((
        "cfg_neg_unconsumed_src_op",
        uncons.encode(),
        CFG_MIN_LEN,
        0,
        -6,
    ));

    let mut bad_alu = build_cfg_pos_6arg_copy_all_ops();
    bad_alu.tgt_ops[0].bin_op = 1;
    vectors.push(("cfg_neg_wrong_alu_op", bad_alu.encode(), CFG_MIN_LEN, 0, -6));

    // -7: E_PARCOPY_INTERFERENCE
    let mut par_int = build_cfg_pos_parcopy_and_cs_spill();
    par_int.tgt_ops[2].src2_or_dst2 = REG_RBX;
    vectors.push((
        "cfg_neg_parcopy_interference",
        par_int.encode(),
        CFG_MIN_LEN,
        0,
        -7,
    ));

    // -8: E_CALLEE_SAVED_CLOBBER
    let mut cs_clob = build_cfg_pos_parcopy_and_cs_spill();
    cs_clob.tgt_blocks[2].ops_len = 2;
    vectors.push((
        "cfg_neg_callee_saved_clobber",
        cs_clob.encode(),
        CFG_MIN_LEN,
        0,
        -8,
    ));

    // -9: E_EDGE_ENTAIL_OR_RANK_FAIL across ALL 4 remaining call_sw sites (Sites 2, 3, 4, 5)
    let mut rk_cyc = build_cfg_pos_parcopy_and_cs_spill();
    rk_cyc.tgt_blocks[1].origin_rank = 2;
    vectors.push((
        "cfg_neg_inserted_rank_cycle",
        rk_cyc.encode(),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    let mut bad_ins_ent = build_cfg_pos_split_loop_hoisted_spill();
    bad_ins_ent.append_eq_to_block(
        1,
        CfgLocEqRec {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 77,
        },
    );
    vectors.push((
        "cfg_neg_inserted_edge_entail_fail",
        bad_ins_ent.encode(),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    let mut bad_jmp_ent = build_cfg_pos_split_loop_hoisted_spill();
    bad_jmp_ent.append_eq_to_block(
        2,
        CfgLocEqRec {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 123,
        },
    );
    vectors.push((
        "cfg_neg_jmp_edge_entail_fail",
        bad_jmp_ent.encode(),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    let mut bad_br_then = build_cfg_pos_split_loop_hoisted_spill();
    bad_br_then.append_eq_to_block(
        3,
        CfgLocEqRec {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 99,
        },
    );
    vectors.push((
        "cfg_neg_branch_then_entail_fail",
        bad_br_then.encode(),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    let mut bad_br_else = build_cfg_pos_split_loop_hoisted_spill();
    bad_br_else.append_eq_to_block(
        4,
        CfgLocEqRec {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 88,
        },
    );
    vectors.push((
        "cfg_neg_branch_else_entail_fail",
        bad_br_else.encode(),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    assert!(
        vectors.len() >= 15,
        "must check >= 15 differential vectors, got {}",
        vectors.len()
    );

    for (label, witness_bytes, len_arg, flags, expected_rc) in &vectors {
        let mut orig_mem = [
            MemRegion::new(WITNESS_BASE, CFG_BUF_LEN),
            MemRegion::new(WORK_BASE, 4_096),
        ];
        let mut prom_mem = [
            MemRegion::new(WITNESS_BASE, CFG_BUF_LEN),
            MemRegion::new(WORK_BASE, 4_096),
        ];

        orig_mem[0].bytes.copy_from_slice(witness_bytes);
        let witness_snapshot = orig_mem[0].bytes.clone();
        prom_mem[0].bytes.copy_from_slice(&witness_snapshot);
        orig_mem[1].bytes.fill(0xCC);
        prom_mem[1].bytes.fill(0xCC);

        let orig_rc = eval_store_world_ssa_with_store(
            &orig_prog,
            [WITNESS_BASE, WORK_BASE, *len_arg, *flags],
            &mut orig_mem,
            &empty_store,
            0,
        );
        let prom_rc = eval_store_world_ssa_with_store(
            &promoted_prog,
            [WITNESS_BASE, WORK_BASE, *len_arg, *flags],
            &mut prom_mem,
            &sw_store,
            0,
        );

        assert_eq!(
            orig_rc as i64, *expected_rc,
            "{label}: original tv_cfg_regalloc.nssa rc mismatch"
        );
        assert_eq!(
            prom_rc as i64, *expected_rc,
            "{label}: promoted tv_cfg_regalloc_store.nssa rc mismatch"
        );
        assert_eq!(
            orig_mem[1].bytes, prom_mem[1].bytes,
            "{label}: full 4,096 B %work scratch/audit state diverged"
        );
        assert_eq!(
            orig_mem[0].bytes, witness_snapshot,
            "{label}: original mutated read-only %witness"
        );
        assert_eq!(
            prom_mem[0].bytes, witness_snapshot,
            "{label}: promoted mutated read-only %witness"
        );
    }
}

#[test]
fn noble_store_promote_tv_regalloc_cli_and_why_provenance_e2e_with_negative_controls() {
    let root = repo_root();
    let orig_path = root.join("kernels/verify/tv_cfg_regalloc.nssa");
    let promoted_path = root.join("kernels/verify/tv_cfg_regalloc_store.nssa");
    let callee_path = root.join("kernels/verify/tv_cfg_entail_check.nssa");
    let tmp_dir = unique_test_dir("cli");
    let store_dir = tmp_dir.join("store");

    // 1. Run `noble store promote` live (auto-detecting `noble_tv_cfg_entail_check` -> tv-regalloc).
    let out = Command::new(noble_bin())
        .arg("store")
        .arg("promote")
        .arg("--original")
        .arg(&orig_path)
        .arg("--promoted")
        .arg(&promoted_path)
        .arg("--callee")
        .arg(&callee_path)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store promote");
    assert!(
        out.status.success(),
        "`noble store promote` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let receipt: ReflectivePromotionReceipt =
        serde_json::from_slice(&out.stdout).expect("parse ReflectivePromotionReceipt JSON");
    assert_eq!(receipt.schema, REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1);
    assert_eq!(receipt.callee_name, "noble_tv_cfg_entail_check");
    assert!(
        receipt.saved_non_ws_bytes >= 2000,
        "expected saved_non_ws_bytes >= 2000, got {}",
        receipt.saved_non_ws_bytes
    );
    assert!(
        receipt.saved_lines >= 100,
        "expected saved_lines >= 100, got {}",
        receipt.saved_lines
    );
    assert!(receipt.differential_parity_passed);
    assert!(
        receipt.differential_vectors_checked >= 12,
        "expected >= 12 CFG/RegAlloc differential vectors, got {}",
        receipt.differential_vectors_checked
    );
    verify_promotion_receipt_integrity(&receipt)
        .expect("promotion receipt BLAKE3 integrity must verify");

    // Confirm persisted receipt file matches stdout bit-for-bit.
    let persisted_receipt_path = store_dir
        .join("promotions")
        .join(format!("{}.json", receipt.spec_id));
    assert!(
        persisted_receipt_path.is_file(),
        "persisted promotion receipt `{}` must exist",
        persisted_receipt_path.display()
    );
    let persisted_receipt: ReflectivePromotionReceipt = serde_json::from_slice(
        &fs::read(&persisted_receipt_path).expect("read persisted promotion receipt"),
    )
    .expect("parse persisted promotion receipt");
    assert_eq!(persisted_receipt, receipt);

    // 1b. Confirm explicit `--profile tv-regalloc` produces the exact same deterministic receipt!
    let store_dir_explicit = tmp_dir.join("store-explicit");
    let out_explicit = Command::new(noble_bin())
        .arg("store")
        .arg("promote")
        .arg("--original")
        .arg(&orig_path)
        .arg("--promoted")
        .arg(&promoted_path)
        .arg("--callee")
        .arg(&callee_path)
        .arg("--store-dir")
        .arg(&store_dir_explicit)
        .arg("--profile")
        .arg("tv-regalloc")
        .arg("--json")
        .output()
        .expect("spawn noble store promote --profile tv-regalloc");
    assert!(
        out_explicit.status.success(),
        "`noble store promote --profile tv-regalloc` failed ({}):\nstderr:\n{}",
        out_explicit.status,
        String::from_utf8_lossy(&out_explicit.stderr)
    );
    let receipt_explicit: ReflectivePromotionReceipt =
        serde_json::from_slice(&out_explicit.stdout).expect("parse explicit profile receipt");
    assert_eq!(receipt_explicit, receipt);

    // 2. Verify `noble spec why` roundtrip by BOTH exact spec_id and callee_name!
    for lookup in [receipt.spec_id.as_str(), receipt.callee_name.as_str()] {
        let why_out = Command::new(noble_bin())
            .arg("spec")
            .arg("why")
            .arg(lookup)
            .arg("--store-dir")
            .arg(&store_dir)
            .arg("--json")
            .output()
            .expect("spawn noble spec why");
        assert!(
            why_out.status.success(),
            "`noble spec why {lookup}` failed ({}):\nstdout:\n{}\nstderr:\n{}",
            why_out.status,
            String::from_utf8_lossy(&why_out.stdout),
            String::from_utf8_lossy(&why_out.stderr)
        );
        let prov: ReflectiveWhyProvenance =
            serde_json::from_slice(&why_out.stdout).expect("parse ReflectiveWhyProvenance JSON");
        assert_eq!(prov.schema, REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1);
        assert_eq!(prov.spec_id, receipt.spec_id);
        assert_eq!(prov.candidate_name, "noble_tv_cfg_entail_check");
        assert_eq!(prov.recommended_action, ACTION_PROMOTE_STORE_NODE);
        assert_eq!(prov.est_removable_non_ws_bytes, receipt.saved_non_ws_bytes);
        assert_eq!(prov.est_removable_lines, receipt.saved_lines);
        assert_eq!(prov.ablation_witness_blake3, receipt.receipt_blake3);
        verify_why_provenance_integrity(&prov)
            .expect("persisted promotion provenance must pass BLAKE3 check");
    }

    // 3. Negative Control A: Wrong callee hash MUST fail closed with E_PROMOTE_CALLEE_HASH_MISMATCH!
    let bad_hash_promoted = tmp_dir.join("bad_hash_promoted.nssa");
    let promoted_src = fs::read_to_string(&promoted_path).expect("read promoted .nssa");
    let wrong_hash = format!(
        "{}{}",
        if receipt.callee_ssa_blake3.starts_with('0') {
            "1"
        } else {
            "0"
        },
        &receipt.callee_ssa_blake3[1..]
    );
    let bad_hash_src = promoted_src.replacen(&receipt.callee_ssa_blake3, &wrong_hash, 1);
    assert_ne!(bad_hash_src, promoted_src, "must mutate callee hash");
    fs::write(&bad_hash_promoted, bad_hash_src).expect("write bad hash promoted .nssa");

    let bad_hash_out = Command::new(noble_bin())
        .arg("store")
        .arg("promote")
        .arg("--original")
        .arg(&orig_path)
        .arg("--promoted")
        .arg(&bad_hash_promoted)
        .arg("--callee")
        .arg(&callee_path)
        .arg("--store-dir")
        .arg(tmp_dir.join("store-bad-hash"))
        .arg("--profile")
        .arg("tv-regalloc")
        .arg("--json")
        .output()
        .expect("spawn bad hash promote");
    assert!(
        !bad_hash_out.status.success(),
        "wrong callee hash MUST fail closed"
    );
    let bad_hash_stderr = String::from_utf8_lossy(&bad_hash_out.stderr);
    assert!(
        bad_hash_stderr.contains("E_PROMOTE_CALLEE_HASH_MISMATCH"),
        "expected E_PROMOTE_CALLEE_HASH_MISMATCH, got stderr:\n{bad_hash_stderr}"
    );

    // 4. Negative Control B: No subtractive gain (promoted >= original non-ws bytes) MUST fail closed!
    let bloated_promoted = tmp_dir.join("bloated_promoted.nssa");
    let mut padding = String::new();
    for idx in 0..250usize {
        padding.push_str(&format!("  %pad_{idx} = const {idx}\n"));
    }
    let bloated_src = promoted_src.replacen("  ret %err", &format!("{padding}  ret %err"), 1);
    assert_ne!(bloated_src, promoted_src, "must inject padding");
    fs::write(&bloated_promoted, bloated_src).expect("write bloated promoted .nssa");

    let bloated_out = Command::new(noble_bin())
        .arg("store")
        .arg("promote")
        .arg("--original")
        .arg(&orig_path)
        .arg("--promoted")
        .arg(&bloated_promoted)
        .arg("--callee")
        .arg(&callee_path)
        .arg("--store-dir")
        .arg(tmp_dir.join("store-bloated"))
        .arg("--profile")
        .arg("tv-regalloc")
        .arg("--json")
        .output()
        .expect("spawn bloated promote");
    assert!(
        !bloated_out.status.success(),
        "non-subtractive promotion MUST fail closed"
    );
    let bloated_stderr = String::from_utf8_lossy(&bloated_out.stderr);
    assert!(
        bloated_stderr.contains("E_PROMOTE_NO_SUBTRACTIVE_GAIN"),
        "expected E_PROMOTE_NO_SUBTRACTIVE_GAIN, got stderr:\n{bloated_stderr}"
    );

    // 5. Negative Control C: 1-byte tampered promotion receipt MUST fail closed!
    let mut tampered_receipt = receipt.clone();
    tampered_receipt.differential_vectors_checked = tampered_receipt
        .differential_vectors_checked
        .saturating_add(1);
    let err = verify_promotion_receipt_integrity(&tampered_receipt)
        .expect_err("tampered promotion receipt MUST fail BLAKE3 verification");
    assert_eq!(err.code, E_PROMOTION_RECEIPT_DIGEST_MISMATCH);

    let _ = fs::remove_dir_all(&tmp_dir);
}
