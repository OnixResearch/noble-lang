#![forbid(unsafe_code)]
//! Live E2E tests for Noble's Vein #5 SQLite3 B-Tree Pager Store-Node Promotion:
//! - `kernels/sqlite/sql_btree_varint_decode.nssa` (`noble_sql_btree_varint_decode`) leaf store node
//! - `kernels/sqlite/sql_pager_btree_store.nssa` (`sql_pager_btree_store_exec`)
//!   calling `noble_sql_btree_varint_decode` via `call_sw` at all 20 varint decode sites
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
        "noble-store-sql-btree-promotion-e2e-{tag}-{}-{nanos}",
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

fn put_le64(buf: &mut [u8], off: usize, v: i64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn get_le64(buf: &[u8], off: usize) -> i64 {
    let mut raw = [0u8; 8];
    raw.copy_from_slice(&buf[off..off + 8]);
    i64::from_le_bytes(raw)
}

fn get_le_u64(buf: &[u8], off: usize) -> u64 {
    let mut raw = [0u8; 8];
    raw.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(raw)
}

fn get_be16(buf: &[u8], off: usize) -> u16 {
    u16::from_be_bytes([buf[off], buf[off + 1]])
}

fn put_be16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_be_bytes());
}

fn put_be32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_be_bytes());
}

fn encode_sqlite_varint(val: u64) -> Vec<u8> {
    if val >= (1u64 << 56) {
        let mut out = Vec::with_capacity(9);
        for k in 0..8usize {
            let shift = 57 - k * 7;
            out.push(((val >> shift) as u8 & 0x7F) | 0x80);
        }
        out.push((val & 0xFF) as u8);
        return out;
    }
    let mut len = 1usize;
    let mut tmp = val >> 7;
    while tmp != 0 {
        len += 1;
        tmp >>= 7;
    }
    let mut out = Vec::with_capacity(len);
    for k in 0..len {
        let rem = len - 1 - k;
        let mut b = ((val >> (rem * 7)) & 0x7F) as u8;
        if rem != 0 {
            b |= 0x80;
        }
        out.push(b);
    }
    out
}

#[test]
fn sql_btree_varint_decode_leaf_standalone_vectors() {
    let root = repo_root();
    let callee_src = fs::read_to_string(root.join("kernels/sqlite/sql_btree_varint_decode.nssa"))
        .expect("read sql_btree_varint_decode.nssa");
    let callee_prog =
        parse_store_world_ssa(&callee_src).expect("parse sql_btree_varint_decode.nssa");

    assert_eq!(callee_prog.fn_name(), "noble_sql_btree_varint_decode");
    assert_eq!(callee_prog.entry_pre().readable_const, vec![(0, 524_288)]);
    assert_eq!(callee_prog.entry_pre().writable_const, vec![(1, 256)]);

    let empty_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();

    // Positive tests: 1-byte..9-byte encodings across low, mid, and last page (520_192).
    let positive_cases: [(&str, u64, u64, u64); 13] = [
        ("varint_0", 0, 0, 0),
        ("varint_1", 4096, 12, 1),
        ("varint_127_max_1b", 4096, 4095, 127),
        ("varint_128_min_2b", 8192, 100, 128),
        ("varint_16383_max_2b", 8192, 4094, 16_383),
        ("varint_16384_min_3b", 12_288, 200, 16_384),
        ("varint_1m_3b", 12_288, 500, 1_000_000),
        ("varint_28bit_4b", 16_384, 300, (1u64 << 28) - 1),
        ("varint_56bit_max_8b", 16_384, 4088, (1u64 << 56) - 1),
        ("varint_56bit_min_9b", 520_192, 4087, 1u64 << 56),
        ("varint_i64_max_9b", 520_192, 0, i64::MAX as u64),
        ("varint_i64_min_9b", 520_192, 16, i64::MIN as u64),
        ("varint_neg1_all_ones_9b", 520_192, 4087, u64::MAX),
    ];

    for (label, page_off, rel_off, val) in positive_cases {
        let encoded = encode_sqlite_varint(val);
        let mut mem = [
            MemRegion::new(DB_BASE, DB_LEN),
            MemRegion::new(IO_BASE, IO_LEN),
        ];
        mem[1].bytes.fill(IO_SENTINEL);
        let abs = usize::try_from(page_off + rel_off).expect("abs");
        mem[0].bytes[abs..abs + encoded.len()].copy_from_slice(&encoded);
        let db_before = mem[0].bytes.clone();

        let rc = eval_store_world_ssa_with_store(
            &callee_prog,
            [DB_BASE, IO_BASE, page_off, rel_off],
            &mut mem,
            &empty_store,
            0,
        );
        assert_eq!(
            rc,
            u64::try_from(encoded.len()).expect("len"),
            "{label}: unexpected varint length"
        );
        assert_eq!(
            get_le_u64(&mem[1].bytes, 248),
            val,
            "{label}: decoded u64 mismatch"
        );
        assert_eq!(mem[0].bytes, db_before, "{label}: leaf mutated %db");
        assert!(
            mem[1].bytes[..248].iter().all(|&b| b == IO_SENTINEL),
            "{label}: leaf mutated %io[0..248)"
        );
    }

    // Negative / fail-closed controls: OOB page_off, OOB rel_off, page-boundary truncation.
    let mut trunc_mem_2b = vec![0u8; DB_LEN];
    trunc_mem_2b[4096 + 4095] = 0x80;
    trunc_mem_2b[8192] = 0x01; // next page byte MUST NOT be read!

    let mut trunc_mem_9b = vec![0u8; DB_LEN];
    for i in 0..8usize {
        trunc_mem_9b[4096 + 4088 + i] = 0x80;
    }
    trunc_mem_9b[8192] = 0x7F; // next page byte MUST NOT be read!

    let neg_cases: [(&str, Option<&[u8]>, u64, u64); 6] = [
        ("neg_page_off_520193", None, 520_193, 0),
        ("neg_page_off_u64_max", None, u64::MAX, 0),
        ("neg_rel_off_4096", None, 4096, 4096),
        ("neg_rel_off_u64_max", None, 4096, u64::MAX),
        ("neg_trunc_2b_at_4095", Some(&trunc_mem_2b), 4096, 4095),
        ("neg_trunc_9b_at_4088", Some(&trunc_mem_9b), 4096, 4088),
    ];

    for (label, custom_db, page_off, rel_off) in neg_cases {
        let mut mem = [
            MemRegion::new(DB_BASE, DB_LEN),
            MemRegion::new(IO_BASE, IO_LEN),
        ];
        if let Some(bytes) = custom_db {
            mem[0].bytes.copy_from_slice(bytes);
        }
        mem[1].bytes.fill(IO_SENTINEL);
        let db_before = mem[0].bytes.clone();

        let rc = eval_store_world_ssa_with_store(
            &callee_prog,
            [DB_BASE, IO_BASE, page_off, rel_off],
            &mut mem,
            &empty_store,
            0,
        );
        assert_eq!(rc as i64, -1, "{label}: expected -1 fail-closed return");
        assert_eq!(
            get_le_u64(&mem[1].bytes, 248),
            0,
            "{label}: expected zeroed %io[248..256) on error"
        );
        assert_eq!(mem[0].bytes, db_before, "{label}: leaf mutated %db");
        assert!(
            mem[1].bytes[..248].iter().all(|&b| b == IO_SENTINEL),
            "{label}: leaf mutated %io[0..248)"
        );
    }
}

#[test]
fn sql_pager_btree_store_linked_matches_original_bit_for_bit() {
    let root = repo_root();
    let callee_src = fs::read_to_string(root.join("kernels/sqlite/sql_btree_varint_decode.nssa"))
        .expect("read sql_btree_varint_decode.nssa");
    let orig_src = fs::read_to_string(root.join("kernels/sqlite/sql_pager_btree.nssa"))
        .expect("read sql_pager_btree.nssa");
    let promoted_src = fs::read_to_string(root.join("kernels/sqlite/sql_pager_btree_store.nssa"))
        .expect("read sql_pager_btree_store.nssa");

    let callee_prog =
        parse_store_world_ssa(&callee_src).expect("parse sql_btree_varint_decode.nssa");
    let orig_prog = parse_store_world_ssa(&orig_src).expect("parse sql_pager_btree.nssa");
    let resolver = SingleCalleeResolver {
        callee: &callee_prog,
    };
    let promoted_prog = parse_store_world_ssa_with_resolver(&promoted_src, &resolver)
        .expect("parse sql_pager_btree_store.nssa with callee resolver");

    assert_eq!(callee_prog.fn_name(), "noble_sql_btree_varint_decode");
    assert_eq!(promoted_prog.fn_name(), "sql_pager_btree_store_exec");
    assert_eq!(
        promoted_prog.sw_imports().len(),
        1,
        "promoted kernel must have exactly 1 deduplicated call_sw store import across all 20 sites"
    );
    assert_eq!(
        promoted_prog.sw_imports()[0].import_id_hex.as_str(),
        callee_prog.ssa_blake3(),
        "call_sw import hash must match noble_sql_btree_varint_decode exact ssa_blake3"
    );
    assert_eq!(
        promoted_prog.entry_pre().writable_const,
        vec![(0, 524_288), (1, 256)],
        "sql_pager_btree_store_exec must preserve exact 524,288 B %db / 256 B %io ABI"
    );

    let (orig_lines, orig_non_ws) = count_lines_and_non_ws_bytes(&orig_src);
    let (prom_lines, prom_non_ws) = count_lines_and_non_ws_bytes(&promoted_src);
    let saved_non_ws = orig_non_ws.saturating_sub(prom_non_ws);
    let saved_lines = orig_lines.saturating_sub(prom_lines);
    assert!(
        orig_non_ws > prom_non_ws && saved_non_ws >= 3000,
        "promoted kernel must save >= 3,000 real non_ws_bytes (orig={orig_non_ws}, prom={prom_non_ws}, saved={saved_non_ws})"
    );
    assert!(
        orig_lines > prom_lines && saved_lines >= 300,
        "promoted kernel must save >= 300 lines (orig={orig_lines}, prom={prom_lines}, saved={saved_lines})"
    );

    let empty_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    let mut sw_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    sw_store.insert(callee_prog.ssa_blake3().to_string(), &callee_prog);

    let run_step = |label: &str,
                    op: u64,
                    io_a: i64,
                    io_b: i64,
                    expected_rc: i64,
                    orig_mem: &mut [MemRegion; 2],
                    prom_mem: &mut [MemRegion; 2]| {
        orig_mem[1].bytes.fill(IO_SENTINEL);
        prom_mem[1].bytes.fill(IO_SENTINEL);
        put_le64(&mut orig_mem[1].bytes, 0, io_a);
        put_le64(&mut orig_mem[1].bytes, 8, io_b);
        put_le64(&mut prom_mem[1].bytes, 0, io_a);
        put_le64(&mut prom_mem[1].bytes, 8, io_b);

        let orig_rc = eval_store_world_ssa_with_store(
            &orig_prog,
            [DB_BASE, IO_BASE, op, 0],
            orig_mem,
            &empty_store,
            0,
        );
        let prom_rc = eval_store_world_ssa_with_store(
            &promoted_prog,
            [DB_BASE, IO_BASE, op, 0],
            prom_mem,
            &sw_store,
            0,
        );
        assert_eq!(orig_rc as i64, expected_rc, "{label}: original rc mismatch");
        assert_eq!(prom_rc as i64, expected_rc, "{label}: promoted rc mismatch");
        assert_eq!(
            orig_mem[1].bytes, prom_mem[1].bytes,
            "{label}: 256 B %io diverged"
        );
        assert!(
            prom_mem[1].bytes[48..IO_LEN]
                .iter()
                .all(|&b| b == IO_SENTINEL),
            "{label}: promoted kernel leaked scratch bytes into %io[48..256)"
        );
        assert_eq!(
            orig_mem[0].bytes, prom_mem[0].bytes,
            "{label}: 524,288 B %db diverged"
        );
    };

    // 1. Full multi-page insert -> split Case 1 -> split Case 2 -> lookup -> update -> range agg
    //    -> delete to empty child leaf -> interior root collapse back to 0x0D leaf!
    let mut orig_mem = [
        MemRegion::new(DB_BASE, DB_LEN),
        MemRegion::new(IO_BASE, IO_LEN),
    ];
    let mut prom_mem = [
        MemRegion::new(DB_BASE, DB_LEN),
        MemRegion::new(IO_BASE, IO_LEN),
    ];
    run_step("init", OP_INIT_DB, 0, 0, 0, &mut orig_mem, &mut prom_mem);
    run_step(
        "validate_empty",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_mem,
        &mut prom_mem,
    );
    run_step("unknown_op", 99, 0, 0, -1, &mut orig_mem, &mut prom_mem);

    const BASE_9B_ROWID: i64 = 1i64 << 56;
    for idx in 0..278i64 {
        let rowid = BASE_9B_ROWID + idx * 10;
        let val = idx * 5 - 300;
        run_step(
            "insert_9b",
            OP_INSERT_ROW,
            rowid,
            val,
            1,
            &mut orig_mem,
            &mut prom_mem,
        );
    }
    // Duplicate rowid on multi-page B-Tree -> -2
    run_step(
        "dup_rowid",
        OP_INSERT_ROW,
        BASE_9B_ROWID + 100 * 10,
        0,
        -2,
        &mut orig_mem,
        &mut prom_mem,
    );
    // Update & verify via point lookup
    run_step(
        "update_mp",
        OP_UPDATE_ROW,
        BASE_9B_ROWID + 100 * 10,
        99_999,
        1,
        &mut orig_mem,
        &mut prom_mem,
    );
    run_step(
        "lookup_mp_updated",
        OP_POINT_LOOKUP,
        BASE_9B_ROWID + 100 * 10,
        0,
        1,
        &mut orig_mem,
        &mut prom_mem,
    );
    assert_eq!(get_le64(&prom_mem[1].bytes, 8), 99_999);

    // Range scan aggregation across all leaves
    run_step(
        "range_agg_mp",
        OP_RANGE_SCAN_AGG,
        i64::MIN,
        i64::MAX,
        278,
        &mut orig_mem,
        &mut prom_mem,
    );
    assert_eq!(get_le64(&prom_mem[1].bytes, 16), 278);

    // Validate multi-page 0x05 interior B-Tree
    assert_eq!(prom_mem[0].bytes[4096], 0x05);
    assert!(get_be16(&prom_mem[0].bytes, 4099) >= 2);
    run_step(
        "validate_mp",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_mem,
        &mut prom_mem,
    );

    let mp_snapshot = orig_mem[0].bytes.clone();

    // Delete enough rows to unlink multiple leaves AND collapse 0x05 interior root back into 0x0D leaf!
    for idx in (88..278i64).rev() {
        let rowid = BASE_9B_ROWID + idx * 10;
        run_step(
            "delete_collapse",
            OP_DELETE_ROW,
            rowid,
            0,
            1,
            &mut orig_mem,
            &mut prom_mem,
        );
    }
    assert_eq!(
        prom_mem[0].bytes[4096], 0x0D,
        "emptying all right leaves must collapse Page 2 back into 0x0D leaf"
    );
    run_step(
        "validate_after_collapse",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_mem,
        &mut prom_mem,
    );

    // 2. Adversarial corruption controls covering -10..-18 and page-boundary varint OOBs.
    let run_corrupt = |label: &str, op: u64, io_a: i64, expected_rc: i64, f: &dyn Fn(&mut [u8])| {
        let mut oc = [
            MemRegion::new(DB_BASE, DB_LEN),
            MemRegion::new(IO_BASE, IO_LEN),
        ];
        let mut pc = [
            MemRegion::new(DB_BASE, DB_LEN),
            MemRegion::new(IO_BASE, IO_LEN),
        ];
        oc[0].bytes.copy_from_slice(&mp_snapshot);
        f(&mut oc[0].bytes);
        pc[0].bytes.copy_from_slice(&oc[0].bytes);
        run_step(label, op, io_a, 0, expected_rc, &mut oc, &mut pc);
    };

    run_corrupt("neg_bad_magic", OP_VALIDATE_DB, 0, -10, &|db| {
        db[0] ^= 0xFF;
    });
    run_corrupt("neg_bad_pgsz", OP_VALIDATE_DB, 0, -11, &|db| {
        put_be16(db, 16, 1024);
    });
    run_corrupt("neg_bad_pgcnt", OP_VALIDATE_DB, 0, -12, &|db| {
        put_be32(db, 28, 1);
    });
    run_corrupt("neg_bad_p1", OP_VALIDATE_DB, 0, -13, &|db| {
        db[100] = 0x05;
    });
    run_corrupt("neg_bad_p2", OP_VALIDATE_DB, 0, -14, &|db| {
        db[4096] = 0x0A;
    });
    run_corrupt(
        "neg_int_varint_oob_lookup",
        OP_POINT_LOOKUP,
        BASE_9B_ROWID,
        -15,
        &|db| {
            put_be16(db, 4108, 4091);
            put_be32(db, 4096 + 4091, 3);
            db[4096 + 4095] = 0x80;
        },
    );
    run_corrupt(
        "neg_int_varint_oob_validate",
        OP_VALIDATE_DB,
        0,
        -16,
        &|db| {
            put_be16(db, 4108, 4091);
            put_be32(db, 4096 + 4091, 3);
            db[4096 + 4095] = 0x80;
        },
    );
    run_corrupt(
        "neg_leaf_varint_oob_validate",
        OP_VALIDATE_DB,
        0,
        -17,
        &|db| {
            put_be16(db, 8192 + 8, 4095);
            db[8192 + 4095] = 0x80;
        },
    );
    run_corrupt("neg_leaf_order", OP_VALIDATE_DB, 0, -18, &|db| {
        let p0 = get_be16(db, 8192 + 8);
        let p1 = get_be16(db, 8192 + 10);
        put_be16(db, 8192 + 8, p1);
        put_be16(db, 8192 + 10, p0);
    });
}

#[test]
fn noble_store_promote_sql_btree_cli_and_why_provenance_e2e_with_negative_controls() {
    let root = repo_root();
    let orig_path = root.join("kernels/sqlite/sql_pager_btree.nssa");
    let promoted_path = root.join("kernels/sqlite/sql_pager_btree_store.nssa");
    let callee_path = root.join("kernels/sqlite/sql_btree_varint_decode.nssa");
    let tmp_dir = unique_test_dir("cli");
    let store_dir = tmp_dir.join("store");

    // 1. Run `noble store promote` live (auto-detecting `noble_sql_btree_varint_decode` -> sql-btree).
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
    assert_eq!(receipt.callee_name, "noble_sql_btree_varint_decode");
    assert!(
        receipt.saved_non_ws_bytes >= 3000,
        "expected saved_non_ws_bytes >= 3000, got {}",
        receipt.saved_non_ws_bytes
    );
    assert!(
        receipt.saved_lines >= 300,
        "expected saved_lines >= 300, got {}",
        receipt.saved_lines
    );
    assert!(receipt.differential_parity_passed);
    assert!(
        receipt.differential_vectors_checked >= 20,
        "expected >= 20 SQLite B-Tree differential vectors, got {}",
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

    // 1b. Confirm explicit `--profile sql-btree` produces the exact same deterministic receipt!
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
        .arg("sql-btree")
        .arg("--json")
        .output()
        .expect("spawn noble store promote --profile sql-btree");
    assert!(
        out_explicit.status.success(),
        "`noble store promote --profile sql-btree` failed ({}):\nstderr:\n{}",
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
        assert_eq!(prov.candidate_name, "noble_sql_btree_varint_decode");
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
        .arg("sql-btree")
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
        .arg("sql-btree")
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
