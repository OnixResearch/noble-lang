#![forbid(unsafe_code)]
//! Live E2E tests for Noble's Vein #29 SQLite3 Parser -> Flat VDBE Bytecode Emitter
//! Store-Node Promotion:
//! - `kernels/sqlite/sql_vdbe_emit_program.nssa` (`noble_sql_vdbe_emit_program`) leaf store node
//! - `kernels/sqlite/sql_parser_vdbe_store.nssa` (`sql_parse_to_vdbe_store`)
//!   calling `noble_sql_vdbe_emit_program` via `call_sw` across entry header zeroing,
//!   all 11 statement-kind bytecode emitters (eliminating all 6 Vein #29 duplicated blocks
//!   plus INSERT/TX/PRAGMA emitters), and error-path INSERT rollback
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
        "noble-store-sql-vdbe-promotion-e2e-{tag}-{}-{nanos}",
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

const SQL_BASE: u64 = 0x1000_0000;
const VDBE_BASE: u64 = 0x2000_0000;
const SQL_LEN: usize = 4096;
const VDBE_LEN: usize = 1024;
const SQL_SENTINEL: u8 = 0x5A;
const VDBE_SENTINEL: u8 = 0xA5;
const VDBE_MAGIC: u64 = 0x5644_4245_4E4F_424C;

fn put_le_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn get_le_u64(buf: &[u8], off: usize) -> u64 {
    let mut raw = [0u8; 8];
    raw.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(raw)
}

fn read_vdbe_op(buf: &[u8], op_idx: usize) -> [u64; 4] {
    let off = 64 + op_idx * 32;
    [
        get_le_u64(buf, off),
        get_le_u64(buf, off + 8),
        get_le_u64(buf, off + 16),
        get_le_u64(buf, off + 24),
    ]
}

fn build_multi_insert(rows: usize) -> String {
    let mut q = String::from("INSERT INTO items VALUES ");
    for idx in 1..=rows {
        if idx > 1 {
            q.push_str(", ");
        }
        q.push_str(&format!("({idx}, {})", idx * 10));
    }
    q
}

#[test]
fn sql_vdbe_emit_program_leaf_standalone_vectors() {
    let root = repo_root();
    let callee_src = fs::read_to_string(root.join("kernels/sqlite/sql_vdbe_emit_program.nssa"))
        .expect("read sql_vdbe_emit_program.nssa");
    let callee_prog = parse_store_world_ssa(&callee_src).expect("parse sql_vdbe_emit_program.nssa");

    assert_eq!(callee_prog.fn_name(), "noble_sql_vdbe_emit_program");
    assert!(callee_prog.entry_pre().readable_const.is_empty());
    assert_eq!(callee_prog.entry_pre().writable_const, vec![(0, 1024)]);

    let empty_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    let tbl_hash: u64 = 0x1122_3344_5566_7788;

    // 1. Positive emit vectors for all 11 statement kinds (1..=11).
    let kind_cases: [(&str, u64, u64, u64, [u64; 4], &[[u64; 4]]); 11] = [
        (
            "kind1_create_table",
            1,
            tbl_hash,
            0,
            [3, 0, 1, u64::MAX],
            &[[1, 0, 0, 0], [2, tbl_hash, 3, 1], [13, 0, 0, 0]],
        ),
        (
            "kind2_insert_0_rows",
            2,
            tbl_hash,
            0,
            [10, 20, 0, 0],
            &[[1, 0, 0, 0], [2, tbl_hash, 0, 0], [13, 0, 0, 0]],
        ),
        (
            "kind3_select_point",
            3,
            tbl_hash,
            0,
            [42, 0, 1, u64::MAX],
            &[
                [1, 0, 0, 0],
                [2, tbl_hash, 0, 0],
                [3, 42, 0, 0],
                [13, 0, 0, 0],
            ],
        ),
        (
            "kind4_select_range_agg",
            4,
            tbl_hash,
            0,
            [(-10i64) as u64, 500, 0x0F, 1],
            &[
                [1, 0, 0, 0],
                [2, tbl_hash, 0, 0],
                [7, (-10i64) as u64, 500, 0x0F],
                [13, 0, 0, 0],
            ],
        ),
        (
            "kind5_select_scan",
            5,
            tbl_hash,
            0,
            [0, 1000, 0x0F, 25],
            &[
                [1, 0, 0, 0],
                [2, tbl_hash, 0, 0],
                [8, 0, 1000, 25],
                [13, 0, 0, 0],
            ],
        ),
        (
            "kind6_update",
            6,
            tbl_hash,
            0,
            [42, 9999, 0, u64::MAX],
            &[
                [1, 0, 0, 0],
                [2, tbl_hash, 0, 0],
                [3, 42, 0, 0],
                [5, 42, 9999, 0],
                [13, 0, 0, 0],
            ],
        ),
        (
            "kind7_delete",
            7,
            tbl_hash,
            0,
            [77, 0, 0, u64::MAX],
            &[
                [1, 0, 0, 0],
                [2, tbl_hash, 0, 0],
                [3, 77, 0, 0],
                [6, 77, 0, 0],
                [13, 0, 0, 0],
            ],
        ),
        (
            "kind8_begin",
            8,
            0,
            0,
            [0, 0, 0, u64::MAX],
            &[[1, 0, 0, 0], [9, 0, 0, 0], [13, 0, 0, 0]],
        ),
        (
            "kind9_commit",
            9,
            0,
            0,
            [0, 0, 0, u64::MAX],
            &[[1, 0, 0, 0], [10, 0, 0, 0], [13, 0, 0, 0]],
        ),
        (
            "kind10_rollback",
            10,
            0,
            0,
            [0, 0, 0, u64::MAX],
            &[[1, 0, 0, 0], [11, 0, 0, 0], [13, 0, 0, 0]],
        ),
        (
            "kind11_pragma_integrity_check",
            11,
            0,
            0,
            [0, 0, 0, u64::MAX],
            &[[1, 0, 0, 0], [12, 0, 0, 0], [13, 0, 0, 0]],
        ),
    ];

    for (label, kind, th, ins_rows, hdr_args, expected_ops) in kind_cases {
        let mut mem = [MemRegion::new(VDBE_BASE, VDBE_LEN)];
        mem[0].bytes.fill(VDBE_SENTINEL);
        put_le_u64(&mut mem[0].bytes, 16, hdr_args[0]);
        put_le_u64(&mut mem[0].bytes, 24, hdr_args[1]);
        put_le_u64(&mut mem[0].bytes, 32, hdr_args[2]);
        put_le_u64(&mut mem[0].bytes, 40, hdr_args[3]);

        let rc = eval_store_world_ssa_with_store(
            &callee_prog,
            [VDBE_BASE, kind, th, ins_rows],
            &mut mem,
            &empty_store,
            0,
        );
        let exp_ops_u64 = u64::try_from(expected_ops.len()).expect("ops len");
        assert_eq!(rc, exp_ops_u64, "{label}: num_ops return mismatch");
        assert_eq!(get_le_u64(&mem[0].bytes, 0), VDBE_MAGIC, "{label}: magic");
        assert_eq!(get_le_u64(&mem[0].bytes, 8), kind, "{label}: stmt_kind");
        assert_eq!(get_le_u64(&mem[0].bytes, 16), hdr_args[0], "{label}: arg0");
        assert_eq!(get_le_u64(&mem[0].bytes, 24), hdr_args[1], "{label}: arg1");
        assert_eq!(get_le_u64(&mem[0].bytes, 32), hdr_args[2], "{label}: arg2");
        assert_eq!(get_le_u64(&mem[0].bytes, 40), hdr_args[3], "{label}: arg3");
        assert_eq!(
            get_le_u64(&mem[0].bytes, 48),
            exp_ops_u64,
            "{label}: num_ops"
        );
        assert_eq!(get_le_u64(&mem[0].bytes, 56), th, "{label}: table_hash");
        for (i, exp_op) in expected_ops.iter().enumerate() {
            assert_eq!(read_vdbe_op(&mem[0].bytes, i), *exp_op, "{label}: op[{i}]");
        }
        let tail_start = 64 + expected_ops.len() * 32;
        assert!(
            mem[0].bytes[tail_start..VDBE_LEN]
                .iter()
                .all(|&b| b == VDBE_SENTINEL),
            "{label}: leaf mutated untouched tail [{tail_start}..{VDBE_LEN})"
        );
    }

    // 2. Kind 2 multi-row INSERT at max capacity (ins_rows = 24 -> num_ops = 27, halt @ 896).
    {
        let mut mem = [MemRegion::new(VDBE_BASE, VDBE_LEN)];
        mem[0].bytes.fill(VDBE_SENTINEL);
        put_le_u64(&mut mem[0].bytes, 16, 1);
        put_le_u64(&mut mem[0].bytes, 24, 10);
        put_le_u64(&mut mem[0].bytes, 32, 0);
        put_le_u64(&mut mem[0].bytes, 40, 24);
        for row in 0..24usize {
            let off = 128 + row * 32;
            put_le_u64(&mut mem[0].bytes, off, 4);
            put_le_u64(&mut mem[0].bytes, off + 8, (row + 1) as u64);
            put_le_u64(&mut mem[0].bytes, off + 16, ((row + 1) * 10) as u64);
            put_le_u64(&mut mem[0].bytes, off + 24, row as u64);
        }
        let rc = eval_store_world_ssa_with_store(
            &callee_prog,
            [VDBE_BASE, 2, tbl_hash, 24],
            &mut mem,
            &empty_store,
            0,
        );
        assert_eq!(rc, 27);
        assert_eq!(read_vdbe_op(&mem[0].bytes, 0), [1, 0, 0, 0]);
        assert_eq!(read_vdbe_op(&mem[0].bytes, 1), [2, tbl_hash, 0, 0]);
        for row in 0..24usize {
            assert_eq!(
                read_vdbe_op(&mem[0].bytes, 2 + row),
                [4, (row + 1) as u64, ((row + 1) * 10) as u64, row as u64]
            );
        }
        assert_eq!(read_vdbe_op(&mem[0].bytes, 26), [13, 0, 0, 0]);
        assert!(mem[0].bytes[928..VDBE_LEN]
            .iter()
            .all(|&b| b == VDBE_SENTINEL));
    }

    // 3. Mode 0 fail-closed header zero + partial INSERT op rollback (0, 2, and 24 rows).
    for ins_rows in [0u64, 2, 24] {
        let mut mem = [MemRegion::new(VDBE_BASE, VDBE_LEN)];
        mem[0].bytes.fill(VDBE_SENTINEL);
        let rc = eval_store_world_ssa_with_store(
            &callee_prog,
            [VDBE_BASE, 0, 0, ins_rows],
            &mut mem,
            &empty_store,
            0,
        );
        assert_eq!(rc, 0, "rollback ins_rows={ins_rows}");
        assert!(mem[0].bytes[..64].iter().all(|&b| b == 0));
        assert!(mem[0].bytes[64..128].iter().all(|&b| b == VDBE_SENTINEL));
        let scrub_end = 128 + usize::try_from(ins_rows).expect("rows") * 32;
        assert!(mem[0].bytes[128..scrub_end].iter().all(|&b| b == 0));
        assert!(mem[0].bytes[scrub_end..VDBE_LEN]
            .iter()
            .all(|&b| b == VDBE_SENTINEL));
    }

    // 4. Negative fail-closed controls: out-of-range stmt_kind or ins_rows > 24 -> -1 + zero header.
    let neg_cases: [(&str, u64, u64); 4] = [
        ("neg_stmt_kind_12", 12, 0),
        ("neg_stmt_kind_u64_max", u64::MAX, 0),
        ("neg_ins_rows_25", 2, 25),
        ("neg_ins_rows_u64_max", 0, u64::MAX),
    ];
    for (label, bad_kind, bad_rows) in neg_cases {
        let mut mem = [MemRegion::new(VDBE_BASE, VDBE_LEN)];
        mem[0].bytes.fill(VDBE_SENTINEL);
        let rc = eval_store_world_ssa_with_store(
            &callee_prog,
            [VDBE_BASE, bad_kind, tbl_hash, bad_rows],
            &mut mem,
            &empty_store,
            0,
        );
        assert_eq!(rc as i64, -1, "{label}: expected -1");
        assert!(
            mem[0].bytes[..64].iter().all(|&b| b == 0),
            "{label}: expected zeroed header [0..64)"
        );
        assert!(
            mem[0].bytes[64..VDBE_LEN]
                .iter()
                .all(|&b| b == VDBE_SENTINEL),
            "{label}: invalid-args path must not touch [64..1024)"
        );
    }
}

#[test]
fn sql_parser_vdbe_store_linked_matches_original_bit_for_bit() {
    let root = repo_root();
    let callee_src = fs::read_to_string(root.join("kernels/sqlite/sql_vdbe_emit_program.nssa"))
        .expect("read sql_vdbe_emit_program.nssa");
    let orig_src = fs::read_to_string(root.join("kernels/sqlite/sql_parser_vdbe.nssa"))
        .expect("read sql_parser_vdbe.nssa");
    let promoted_src = fs::read_to_string(root.join("kernels/sqlite/sql_parser_vdbe_store.nssa"))
        .expect("read sql_parser_vdbe_store.nssa");

    let callee_prog = parse_store_world_ssa(&callee_src).expect("parse sql_vdbe_emit_program.nssa");
    let orig_prog = parse_store_world_ssa(&orig_src).expect("parse sql_parser_vdbe.nssa");
    let resolver = SingleCalleeResolver {
        callee: &callee_prog,
    };
    let promoted_prog = parse_store_world_ssa_with_resolver(&promoted_src, &resolver)
        .expect("parse sql_parser_vdbe_store.nssa with callee resolver");

    assert_eq!(callee_prog.fn_name(), "noble_sql_vdbe_emit_program");
    assert_eq!(promoted_prog.fn_name(), "sql_parse_to_vdbe_store");
    assert_eq!(
        promoted_prog.sw_imports().len(),
        1,
        "promoted kernel must have exactly 1 deduplicated call_sw store import across all 3 sites"
    );
    assert_eq!(
        promoted_prog.sw_imports()[0].import_id_hex.as_str(),
        callee_prog.ssa_blake3(),
        "call_sw import hash must match noble_sql_vdbe_emit_program exact ssa_blake3"
    );
    assert_eq!(
        promoted_prog.entry_pre().readable_const,
        vec![(0, 4096)],
        "sql_parse_to_vdbe_store must preserve exact 4,096 B readable %sql ABI"
    );
    assert_eq!(
        promoted_prog.entry_pre().writable_const,
        vec![(1, 1024)],
        "sql_parse_to_vdbe_store must preserve exact 1,024 B writable %vdbe_out ABI"
    );

    let (orig_lines, orig_non_ws) = count_lines_and_non_ws_bytes(&orig_src);
    let (prom_lines, prom_non_ws) = count_lines_and_non_ws_bytes(&promoted_src);
    let saved_non_ws = orig_non_ws.saturating_sub(prom_non_ws);
    let saved_lines = orig_lines.saturating_sub(prom_lines);
    assert!(
        orig_non_ws > prom_non_ws && saved_non_ws >= 1500,
        "promoted kernel must save >= 1,500 real non_ws_bytes (orig={orig_non_ws}, prom={prom_non_ws}, saved={saved_non_ws})"
    );
    assert!(
        orig_lines > prom_lines && saved_lines >= 150,
        "promoted kernel must save >= 150 lines (orig={orig_lines}, prom={prom_lines}, saved={saved_lines})"
    );

    let empty_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    let mut sw_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    sw_store.insert(callee_prog.ssa_blake3().to_string(), &callee_prog);

    let insert_24_rows = build_multi_insert(24);
    let insert_25_rows = build_multi_insert(25);

    let cases: [(&str, &str, Option<u64>, i64); 36] = [
        (
            "create_basic",
            "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER NOT NULL)",
            None,
            0,
        ),
        (
            "create_if_not_exists",
            "CREATE TABLE IF NOT EXISTS metrics (id INTEGER, val INTEGER, extra INTEGER);",
            None,
            0,
        ),
        ("insert_1", "INSERT INTO items VALUES (1, 100)", None, 0),
        (
            "insert_cols",
            "INSERT INTO items (id, val) VALUES (42, -999);",
            None,
            0,
        ),
        (
            "insert_swap",
            "INSERT INTO items (val, id) VALUES (555, 7)",
            None,
            0,
        ),
        (
            "insert_3",
            "INSERT INTO items VALUES (1, 10), (2, 20), (3, -30);",
            None,
            0,
        ),
        ("insert_24_max", insert_24_rows.as_str(), None, 0),
        ("select_point", "SELECT * FROM items WHERE id = 42", None, 0),
        (
            "select_point_min_sym",
            "SELECT id, val FROM items WHERE id = -9223372036854775807 LIMIT 1;",
            None,
            0,
        ),
        ("select_agg_cnt", "SELECT COUNT(*) FROM items", None, 0),
        (
            "select_agg_all_between",
            "SELECT COUNT(id), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -100 AND 500",
            None,
            0,
        ),
        (
            "select_agg_strict",
            "SELECT SUM(val), MAX(val) FROM items WHERE val > 10 AND val < 100;",
            None,
            0,
        ),
        ("select_scan_all", "SELECT * FROM items", None, 0),
        (
            "select_scan_complex",
            " \t\r\n sElEcT val, id FrOm Items WhErE val >= 0 AnD val <= 1000 OrDeR bY val DeSc LiMiT 25 ; ",
            None,
            0,
        ),
        (
            "select_scan_order_asc",
            "SELECT id FROM items ORDER BY id ASC LIMIT 0",
            None,
            0,
        ),
        (
            "select_scan_val_eq",
            "SELECT * FROM items WHERE val = 77",
            None,
            0,
        ),
        (
            "update_basic",
            "UPDATE items SET val = 9999 WHERE id = 42",
            None,
            0,
        ),
        (
            "update_neg",
            "UPDATE items SET val = -1234567890 WHERE id = 0;",
            None,
            0,
        ),
        ("delete_basic", "DELETE FROM items WHERE id = 42", None, 0),
        (
            "delete_i64_max",
            "DELETE FROM items WHERE id = 9223372036854775807;",
            None,
            0,
        ),
        ("tx_begin", "BEGIN TRANSACTION;", None, 0),
        ("tx_commit", "COMMIT", None, 0),
        ("tx_rollback", "ROLLBACK TRANSACTION", None, 0),
        ("pragma_ic", "pragma INTEGRITY_CHECK;", None, 0),
        ("err_len_4097", "BEGIN", Some(4097), -100),
        ("err_empty", "", None, -101),
        ("err_ws", "   \t\r\n ", None, -101),
        ("err_unknown_kw", "DROP TABLE items", None, -102),
        ("err_syntax", "SELECT FROM items", None, -103),
        (
            "err_partial_insert_rollback",
            "INSERT INTO items VALUES (1, 10), (2, 20), (3, ",
            None,
            -103,
        ),
        (
            "err_int_overflow",
            "SELECT * FROM items WHERE id = 9223372036854775808",
            None,
            -104,
        ),
        (
            "err_unsupported_join",
            "SELECT * FROM items JOIN other",
            None,
            -105,
        ),
        ("err_uncond_delete", "DELETE FROM items", None, -105),
        (
            "err_insert_25_rollback",
            insert_25_rows.as_str(),
            None,
            -105,
        ),
        ("err_trailing_stmt", "BEGIN; SELECT * FROM items", None, -109),
        (
            "err_trailing_insert_rollback",
            "INSERT INTO items VALUES (1, 10), (2, 20); GARBAGE",
            None,
            -109,
        ),
    ];

    for (label, sql, len_override, expected_rc) in cases {
        let mut orig_mem = [
            MemRegion::new(SQL_BASE, SQL_LEN),
            MemRegion::new(VDBE_BASE, VDBE_LEN),
        ];
        let mut prom_mem = [
            MemRegion::new(SQL_BASE, SQL_LEN),
            MemRegion::new(VDBE_BASE, VDBE_LEN),
        ];

        orig_mem[0].bytes.fill(SQL_SENTINEL);
        let raw = sql.as_bytes();
        orig_mem[0].bytes[..raw.len()].copy_from_slice(raw);
        let sql_snapshot = orig_mem[0].bytes.clone();
        prom_mem[0].bytes.copy_from_slice(&sql_snapshot);

        orig_mem[1].bytes.fill(VDBE_SENTINEL);
        prom_mem[1].bytes.fill(VDBE_SENTINEL);

        let len_arg = len_override.unwrap_or_else(|| u64::try_from(raw.len()).expect("len"));
        let orig_rc = eval_store_world_ssa_with_store(
            &orig_prog,
            [SQL_BASE, VDBE_BASE, len_arg, 0],
            &mut orig_mem,
            &empty_store,
            0,
        );
        let prom_rc = eval_store_world_ssa_with_store(
            &promoted_prog,
            [SQL_BASE, VDBE_BASE, len_arg, 0],
            &mut prom_mem,
            &sw_store,
            0,
        );
        assert_eq!(orig_rc as i64, expected_rc, "{label}: original rc mismatch");
        assert_eq!(prom_rc as i64, expected_rc, "{label}: promoted rc mismatch");
        assert_eq!(
            orig_mem[0].bytes, sql_snapshot,
            "{label}: original mutated %sql"
        );
        assert_eq!(
            prom_mem[0].bytes, sql_snapshot,
            "{label}: promoted mutated %sql"
        );
        assert_eq!(
            orig_mem[1].bytes, prom_mem[1].bytes,
            "{label}: 1024 B %vdbe_out diverged bit-for-bit"
        );
        if expected_rc < 0 {
            assert!(
                prom_mem[1].bytes[..64].iter().all(|&b| b == 0),
                "{label}: error path did not zero header [0..64)"
            );
        }
    }
}

#[test]
fn noble_store_promote_sql_vdbe_cli_and_why_provenance_e2e_with_negative_controls() {
    let root = repo_root();
    let orig_path = root.join("kernels/sqlite/sql_parser_vdbe.nssa");
    let promoted_path = root.join("kernels/sqlite/sql_parser_vdbe_store.nssa");
    let callee_path = root.join("kernels/sqlite/sql_vdbe_emit_program.nssa");
    let tmp_dir = unique_test_dir("cli");
    let store_dir = tmp_dir.join("store");

    // 1. Run `noble store promote` live (auto-detecting `noble_sql_vdbe_emit_program` -> sql-vdbe).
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
    assert_eq!(receipt.callee_name, "noble_sql_vdbe_emit_program");
    assert!(
        receipt.saved_non_ws_bytes >= 1500,
        "expected saved_non_ws_bytes >= 1500, got {}",
        receipt.saved_non_ws_bytes
    );
    assert!(
        receipt.saved_lines >= 150,
        "expected saved_lines >= 150, got {}",
        receipt.saved_lines
    );
    assert!(receipt.differential_parity_passed);
    assert!(
        receipt.differential_vectors_checked >= 30,
        "expected >= 30 SQL VDBE differential vectors, got {}",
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

    // 1b. Confirm explicit `--profile sql-vdbe` produces the exact same deterministic receipt.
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
        .arg("sql-vdbe")
        .arg("--json")
        .output()
        .expect("spawn noble store promote --profile sql-vdbe");
    assert!(
        out_explicit.status.success(),
        "`noble store promote --profile sql-vdbe` failed ({}):\nstderr:\n{}",
        out_explicit.status,
        String::from_utf8_lossy(&out_explicit.stderr)
    );
    let receipt_explicit: ReflectivePromotionReceipt =
        serde_json::from_slice(&out_explicit.stdout).expect("parse explicit profile receipt");
    assert_eq!(receipt_explicit, receipt);

    // 2. Verify `noble spec why` roundtrip by BOTH exact spec_id and callee_name.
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
        assert_eq!(prov.candidate_name, "noble_sql_vdbe_emit_program");
        assert_eq!(prov.recommended_action, ACTION_PROMOTE_STORE_NODE);
        assert_eq!(prov.est_removable_non_ws_bytes, receipt.saved_non_ws_bytes);
        assert_eq!(prov.est_removable_lines, receipt.saved_lines);
        assert_eq!(prov.ablation_witness_blake3, receipt.receipt_blake3);
        verify_why_provenance_integrity(&prov)
            .expect("persisted promotion provenance must pass BLAKE3 check");
    }

    // 3. Negative Control A: Wrong callee hash MUST fail closed with E_PROMOTE_CALLEE_HASH_MISMATCH.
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
        .arg("sql-vdbe")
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

    // 4. Negative Control B: No subtractive gain (promoted >= original non-ws bytes) MUST fail closed.
    let bloated_promoted = tmp_dir.join("bloated_promoted.nssa");
    let mut padding = String::new();
    for idx in 0..400usize {
        padding.push_str(&format!("  %pad_{idx} = const {idx}\n"));
    }
    let bloated_src = promoted_src.replacen("  ret %rc", &format!("{padding}  ret %rc"), 1);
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
        .arg("sql-vdbe")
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

    // 5. Negative Control C: 1-byte tampered promotion receipt MUST fail closed.
    let mut tampered_receipt = receipt.clone();
    tampered_receipt.differential_vectors_checked = tampered_receipt
        .differential_vectors_checked
        .saturating_add(1);
    let err = verify_promotion_receipt_integrity(&tampered_receipt)
        .expect_err("tampered promotion receipt MUST fail BLAKE3 verification");
    assert_eq!(err.code, E_PROMOTION_RECEIPT_DIGEST_MISMATCH);

    let _ = fs::remove_dir_all(&tmp_dir);
}
