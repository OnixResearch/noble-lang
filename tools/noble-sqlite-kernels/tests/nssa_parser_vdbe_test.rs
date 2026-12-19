#![forbid(unsafe_code)]
//! Live x86-64 (`compile_store_world_ssa_fast`) + `wasm32` (`wasm_emit`) Compilation,
//! Bun `WebAssembly.validate`/Execution Parity, and AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF`
//! Poisoned-Stack Silicon Fuzzing (`>= 6,000` calls) for `kernels/sqlite/sql_parser_vdbe.nssa`.
//!
//! ZERO Rust SQL lexing/parsing/planning logic: every test feeds raw ASCII SQL bytes directly
//! into the compiled `.nssa` machine code (and `eval_store_world_ssa` / `wasm32`) and checks
//! the flat VDBE header + opcodes against ground-truth parameters used to format the query.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_lower::wasm_emit::{
    lower_store_world_to_wasm, validate_wasm_module_bytes, WasmEmitOptions, WasmImportPolicy,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const VDBE_MAGIC: u64 = 0x5644_4245_4E4F_424C;

const STMT_CREATE_TABLE: u64 = 1;
const STMT_INSERT: u64 = 2;
const STMT_SELECT_POINT: u64 = 3;
const STMT_SELECT_RANGE_AGG: u64 = 4;
const STMT_SELECT_SCAN: u64 = 5;
const STMT_UPDATE: u64 = 6;
const STMT_DELETE: u64 = 7;
const STMT_BEGIN: u64 = 8;
const STMT_COMMIT: u64 = 9;
const STMT_ROLLBACK: u64 = 10;
const STMT_PRAGMA_INTEGRITY_CHECK: u64 = 11;

const OP_INIT: u64 = 1;
const OP_OPEN_RW: u64 = 2;
const OP_SEEK_ROWID: u64 = 3;
const OP_INSERT: u64 = 4;
const OP_UPDATE: u64 = 5;
const OP_DELETE: u64 = 6;
const OP_SCAN_AGG: u64 = 7;
const OP_SCAN_ROWS: u64 = 8;
const OP_TX_BEGIN: u64 = 9;
const OP_TX_COMMIT: u64 = 10;
const OP_TX_ROLLBACK: u64 = 11;
const OP_VALIDATE: u64 = 12;
const OP_HALT: u64 = 13;

const I64_MAX_SYM: i64 = 9_223_372_036_854_775_807;
const I64_MIN_SYM: i64 = -9_223_372_036_854_775_807;

const KERNEL_REL_PATH: &str = "kernels/sqlite/sql_parser_vdbe.nssa";

#[derive(Clone, Debug, PartialEq, Eq)]
struct VdbeOp {
    opcode: u64,
    p1: i64,
    p2: i64,
    p3: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ExpectedVdbePlan {
    stmt_kind: u64,
    arg0: i64,
    arg1: i64,
    arg2: i64,
    arg3: i64,
    table_hash: u64,
    ops: Vec<VdbeOp>,
}

fn fnv1a_lower(ident: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in ident.bytes() {
        let lb = if b.is_ascii_uppercase() { b + 32 } else { b };
        h ^= u64::from(lb);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical repo root")
}

fn find_c_compiler() -> String {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn find_bun_bin() -> Option<String> {
    for env_key in ["BUN_BIN", "NOBLE_BUN_BIN"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && Path::new(trimmed).exists() {
                return Some(trimmed.to_string());
            }
        }
    }
    if Command::new("bun").arg("--version").output().is_ok() {
        return Some("bun".to_string());
    }
    None
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

fn hex_decode(hex: &str) -> Vec<u8> {
    assert_eq!(hex.len() % 2, 0, "odd hex length");
    let mut out = Vec::with_capacity(hex.len() / 2);
    let raw = hex.as_bytes();
    let mut i = 0usize;
    while i < raw.len() {
        let s = std::str::from_utf8(&raw[i..i + 2]).expect("ascii hex");
        out.push(u8::from_str_radix(s, 16).expect("valid hex byte"));
        i += 2;
    }
    out
}

fn mem_write_slice(mem: &mut BTreeMap<u64, u8>, base: u64, data: &[u8]) {
    for (i, &b) in data.iter().enumerate() {
        mem.insert(base + i as u64, b);
    }
}

fn mem_read_bytes(mem: &BTreeMap<u64, u8>, base: u64, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = mem.get(&(base + i as u64)).copied().unwrap_or(0);
    }
    out
}

fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    let arr: [u8; 8] = buf[off..off + 8].try_into().expect("8-byte u64 slice");
    u64::from_le_bytes(arr)
}

fn assert_vdbe_matches(label: &str, out: &[u8], exp: &ExpectedVdbePlan) {
    assert_eq!(read_u64_le(out, 0), VDBE_MAGIC, "{label}: magic mismatch");
    assert_eq!(
        read_u64_le(out, 8),
        exp.stmt_kind,
        "{label}: stmt_kind mismatch"
    );
    assert_eq!(
        read_u64_le(out, 16) as i64,
        exp.arg0,
        "{label}: arg0 mismatch"
    );
    assert_eq!(
        read_u64_le(out, 24) as i64,
        exp.arg1,
        "{label}: arg1 mismatch"
    );
    assert_eq!(
        read_u64_le(out, 32) as i64,
        exp.arg2,
        "{label}: arg2 mismatch"
    );
    assert_eq!(
        read_u64_le(out, 40) as i64,
        exp.arg3,
        "{label}: arg3 mismatch"
    );
    assert_eq!(
        read_u64_le(out, 48),
        exp.ops.len() as u64,
        "{label}: num_ops mismatch"
    );
    assert_eq!(
        read_u64_le(out, 56),
        exp.table_hash,
        "{label}: table_hash mismatch"
    );
    for (idx, op) in exp.ops.iter().enumerate() {
        let base = 64 + idx * 32;
        assert_eq!(
            read_u64_le(out, base),
            op.opcode,
            "{label}: op[{idx}].opcode mismatch"
        );
        assert_eq!(
            read_u64_le(out, base + 8) as i64,
            op.p1,
            "{label}: op[{idx}].p1 mismatch"
        );
        assert_eq!(
            read_u64_le(out, base + 16) as i64,
            op.p2,
            "{label}: op[{idx}].p2 mismatch"
        );
        assert_eq!(
            read_u64_le(out, base + 24) as i64,
            op.p3,
            "{label}: op[{idx}].p3 mismatch"
        );
    }
}

fn canonical_valid_cases() -> Vec<(String, ExpectedVdbePlan)> {
    let h_items = fnv1a_lower("items");
    let h_orders = fnv1a_lower("orders_v2");
    let h_long = fnv1a_lower("very_long_table_name_12345");
    let mut padded_4096 = " ".repeat(4090);
    padded_4096.push_str("COMMIT");
    assert_eq!(padded_4096.len(), 4096);
    vec![
        (
            "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER);".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_CREATE_TABLE,
                arg0: 2,
                arg1: 0,
                arg2: 0,
                arg3: -1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 2, p3: 1 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "CREATE TABLE Very_Long_Table_Name_12345 (id INT, val INT);".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_CREATE_TABLE,
                arg0: 2,
                arg1: 0,
                arg2: 0,
                arg3: -1,
                table_hash: h_long,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_long as i64, p2: 2, p3: 1 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            padded_4096,
            ExpectedVdbePlan {
                stmt_kind: STMT_COMMIT,
                arg0: 0,
                arg1: 0,
                arg2: 0,
                arg3: -1,
                table_hash: 0,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_TX_COMMIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "  create   table  IF not EXISTS  Orders_V2 (id INT NOT NULL, val INT, extra TEXT)  "
                .to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_CREATE_TABLE,
                arg0: 3,
                arg1: 0,
                arg2: 1,
                arg3: -1,
                table_hash: h_orders,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_orders as i64, p2: 3, p3: 1 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "INSERT INTO items VALUES (42, -99);".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_INSERT,
                arg0: 42,
                arg1: -99,
                arg2: 0,
                arg3: 1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_INSERT, p1: 42, p2: -99, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "insert into ITEMS (val, id) values (777, -12), (888, 999999999999)".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_INSERT,
                arg0: -12,
                arg1: 777,
                arg2: 0,
                arg3: 2,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_INSERT, p1: -12, p2: 777, p3: 0 },
                    VdbeOp { opcode: OP_INSERT, p1: 999_999_999_999, p2: 888, p3: 1 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "SELECT val FROM items WHERE id = -9223372036854775807;".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_SELECT_POINT,
                arg0: I64_MIN_SYM,
                arg1: 0,
                arg2: 1,
                arg3: -1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SEEK_ROWID, p1: I64_MIN_SYM, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "select COUNT(*), sum(val), MIN(val), max(val) from items where val between -500 and 9223372036854775807;"
                .to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_SELECT_RANGE_AGG,
                arg0: -500,
                arg1: I64_MAX_SYM,
                arg2: 0b1111,
                arg3: 1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SCAN_AGG, p1: -500, p2: I64_MAX_SYM, p3: 0b1111 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "SELECT COUNT(*), SUM(val) FROM items WHERE val >= -100 AND val <= 250".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_SELECT_RANGE_AGG,
                arg0: -100,
                arg1: 250,
                arg2: 0b0011,
                arg3: 1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SCAN_AGG, p1: -100, p2: 250, p3: 0b0011 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "SELECT MIN(val), MAX(val) FROM items WHERE val <= 250 AND val >= -100;".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_SELECT_RANGE_AGG,
                arg0: -100,
                arg1: 250,
                arg2: 0b1100,
                arg3: 1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SCAN_AGG, p1: -100, p2: 250, p3: 0b1100 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "SELECT COUNT(*) FROM items WHERE val > 10 AND val < 20".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_SELECT_RANGE_AGG,
                arg0: 11,
                arg1: 19,
                arg2: 0b0001,
                arg3: 1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SCAN_AGG, p1: 11, p2: 19, p3: 0b0001 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "SELECT COUNT(*) FROM items".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_SELECT_RANGE_AGG,
                arg0: I64_MIN_SYM,
                arg1: I64_MAX_SYM,
                arg2: 0b0001,
                arg3: 0,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SCAN_AGG, p1: I64_MIN_SYM, p2: I64_MAX_SYM, p3: 0b0001 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "SELECT id, val FROM items WHERE val >= 10 AND val <= 90 ORDER BY val DESC LIMIT 25;"
                .to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_SELECT_SCAN,
                arg0: 10,
                arg1: 90,
                arg2: 0b1111, // has_where(1) | order_desc(2) | has_order(4) | order_by_val(8)
                arg3: 25,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SCAN_ROWS, p1: 10, p2: 90, p3: 25 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "SELECT * FROM items ORDER BY id ASC".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_SELECT_SCAN,
                arg0: 0,
                arg1: 0,
                arg2: 0b0100, // has_order(4)
                arg3: -1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SCAN_ROWS, p1: 0, p2: 0, p3: -1 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "UPDATE items SET val = -12345 WHERE id = 77;".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_UPDATE,
                arg0: 77,
                arg1: -12345,
                arg2: 0,
                arg3: -1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SEEK_ROWID, p1: 77, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_UPDATE, p1: 77, p2: -12345, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "DELETE FROM items WHERE id = 999;".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_DELETE,
                arg0: 999,
                arg1: 0,
                arg2: 0,
                arg3: -1,
                table_hash: h_items,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_OPEN_RW, p1: h_items as i64, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_SEEK_ROWID, p1: 999, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_DELETE, p1: 999, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "\tBeGiN\nTrAnSaCtIoN\r\n;".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_BEGIN,
                arg0: 0,
                arg1: 0,
                arg2: 0,
                arg3: -1,
                table_hash: 0,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_TX_BEGIN, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "COMMIT".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_COMMIT,
                arg0: 0,
                arg1: 0,
                arg2: 0,
                arg3: -1,
                table_hash: 0,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_TX_COMMIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "rollback transaction ;".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_ROLLBACK,
                arg0: 0,
                arg1: 0,
                arg2: 0,
                arg3: -1,
                table_hash: 0,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_TX_ROLLBACK, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
        (
            "  pRaGmA   InTeGrItY_ChEcK ; ".to_string(),
            ExpectedVdbePlan {
                stmt_kind: STMT_PRAGMA_INTEGRITY_CHECK,
                arg0: 0,
                arg1: 0,
                arg2: 0,
                arg3: -1,
                table_hash: 0,
                ops: vec![
                    VdbeOp { opcode: OP_INIT, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_VALIDATE, p1: 0, p2: 0, p3: 0 },
                    VdbeOp { opcode: OP_HALT, p1: 0, p2: 0, p3: 0 },
                ],
            },
        ),
    ]
}

fn canonical_negative_cases() -> Vec<(&'static str, i64)> {
    vec![
        // -101: empty / whitespace-only
        ("", -101),
        ("   \t\r\n   ", -101),
        // -102: unknown SQL statement keyword
        ("DROP TABLE items;", -102),
        ("ATTACH DATABASE foo;", -102),
        ("ALTER TABLE items;", -102),
        ("VACUUM;", -102),
        ("EXPLAIN SELECT id FROM items;", -102),
        ("FROBNICATE items;", -102),
        // -103: syntax error / truncated SQL / illegal bytes
        (";", -103),
        ("SELECT", -103),
        ("SELECT id, val FROM", -103),
        ("SELECT COUNT(*) FROM items WHERE val BETWEEN 10 AND", -103),
        ("INSERT INTO items VALUES (1,", -103),
        ("INSERT INTO items VALUES (1, 2", -103),
        ("UPDATE items SET val = 5 WHERE id =", -103),
        ("DELETE FROM items WHERE", -103),
        ("CREATE TABLE items ()", -103),
        ("CREATE TABLE items (id INT,)", -103),
        ("PRAGMA", -103),
        ("SELECT id FROM items WHERE id = -", -103),
        ("SELECT id FROM items WHERE id = 123abc", -103),
        ("SELECT id FROM items ORDER BY id LIMIT -5", -103),
        ("SELECT SUM(*) FROM items", -103),
        ("INSERT INTO items VALUES (1, 2), (3, bad)", -103),
        ("BEGIN\0", -103),
        ("SELECT id FROM items @", -103),
        // -104: integer overflow outside -9223372036854775807..=9223372036854775807
        ("SELECT val FROM items WHERE id = 9223372036854775808", -104),
        ("SELECT val FROM items WHERE id = -9223372036854775808", -104),
        ("INSERT INTO items VALUES (1, 99999999999999999999)", -104),
        ("SELECT COUNT(*) FROM items WHERE val > 9223372036854775807", -104),
        ("SELECT COUNT(*) FROM items WHERE val < -9223372036854775807", -104),
        // -105: unsupported SQL construct
        ("SELECT AVG(val) FROM items", -105),
        ("SELECT id, val FROM items JOIN other", -105),
        ("SELECT id, val FROM items GROUP BY id", -105),
        ("SELECT id, val FROM items LIMIT 5 OFFSET 2", -105),
        ("SELECT id, val FROM items WHERE val = 'hello'", -105),
        ("SELECT id, val FROM items WHERE val = 1.5", -105),
        ("UPDATE items SET val = 5", -105),
        ("DELETE FROM items", -105),
        ("PRAGMA page_size", -105),
        ("INSERT INTO items SELECT id, val FROM other", -105),
        ("SELECT id, COUNT(*) FROM items", -105),
        ("SELECT id, val FROM items WHERE id >= 1 AND val <= 10", -105),
        // Wrong-column fail-closed negative controls (Invariant #13 structural AST fidelity):
        ("DELETE FROM items WHERE val = 10", -105),
        ("DELETE FROM items WHERE foo = 10", -105),
        ("UPDATE items SET id = 99 WHERE id = 10", -105),
        ("UPDATE items SET foo = 99 WHERE id = 10", -105),
        ("UPDATE items SET val = 99 WHERE val = 10", -105),
        ("UPDATE items SET val = 99 WHERE foo = 10", -105),
        ("UPDATE items SET id = 99 WHERE val = 10", -105),
        ("SELECT SUM(id) FROM items", -105),
        ("SELECT MIN(id) FROM items", -105),
        ("SELECT MAX(id) FROM items", -105),
        ("SELECT SUM(foo) FROM items", -105),
        ("SELECT COUNT(foo) FROM items", -105),
        ("SELECT foo FROM items", -105),
        ("SELECT id, foo FROM items", -105),
        ("SELECT COUNT(*) FROM items WHERE id BETWEEN 1 AND 10", -105),
        ("SELECT COUNT(*) FROM items WHERE id = 10", -105),
        ("SELECT id, val FROM items WHERE id >= 1 AND id <= 10", -105),
        ("SELECT id, val FROM items WHERE id BETWEEN 1 AND 10", -105),
        ("SELECT id, val FROM items WHERE foo = 5", -105),
        ("SELECT id, val FROM items WHERE id = 42 ORDER BY id DESC", -105),
        ("SELECT id, val FROM items WHERE id = 42 AND id = 43", -105),
        ("SELECT id, val FROM items WHERE val >= 1 AND id <= 10", -105),
        ("SELECT id, val FROM items ORDER BY foo", -105),
        ("SELECT id, val FROM items ORDER BY foo DESC", -105),
        ("INSERT INTO items (val, val) VALUES (1, 2)", -105),
        ("INSERT INTO items (id, id) VALUES (1, 2)", -105),
        ("INSERT INTO items (foo, bar) VALUES (1, 2)", -105),
        ("INSERT INTO items (id, foo) VALUES (1, 2)", -105),
        ("INSERT INTO items (val, foo) VALUES (1, 2)", -105),
        // -109: trailing garbage tokens (Invariant #13: whole-input exhaustion!)
        ("BEGIN; COMMIT;", -109),
        ("BEGIN; extra", -109),
        ("COMMIT extra", -109),
        ("ROLLBACK 123", -109),
        ("PRAGMA integrity_check bogus", -109),
        ("SELECT id, val FROM items; SELECT id, val FROM items;", -109),
        ("SELECT id, val FROM items GARBAGE", -109),
        ("DELETE FROM items WHERE id = 1 extra", -109),
        ("UPDATE items SET val = 2 WHERE id = 1 ; ;", -109),
        ("INSERT INTO items VALUES (1, 2) trailing", -109),
        ("CREATE TABLE items (id INT) trailing", -109),
        // > 24 multi-row INSERT exceeds flat 1024-byte VDBE op capacity -> -105
        (
            "INSERT INTO items VALUES (1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25)",
            -105,
        ),
    ]
}

fn bun_validate_and_exec_batch(
    wasm_bytes: &[u8],
    cases: &[(Vec<u8>, u64)],
) -> Vec<(i64, Vec<u8>)> {
    let bun = find_bun_bin().expect("bun binary");
    let wasm_hex = hex_encode(wasm_bytes);
    let cases_json: Vec<serde_json::Value> = cases
        .iter()
        .map(|(sql, sql_len)| {
            serde_json::json!({
                "sql_hex": hex_encode(sql),
                "sql_len": sql_len.to_string(),
            })
        })
        .collect();
    let payload = serde_json::json!({
        "wasm_hex": wasm_hex,
        "cases": cases_json,
    })
    .to_string();

    let script = r#"
const fs = require("fs");
const req = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
const wasmHex = req.wasm_hex;
const bytes = new Uint8Array(wasmHex.length / 2);
for (let i = 0; i < bytes.length; i++) {
  bytes[i] = parseInt(wasmHex.slice(i * 2, i * 2 + 2), 16);
}
if (!WebAssembly.validate(bytes)) {
  throw new Error("WebAssembly.validate returned false");
}
const mod = new WebAssembly.Module(bytes);
const inst = new WebAssembly.Instance(mod, {});
const mem = inst.exports.memory;
const u8 = new Uint8Array(mem.buffer);
const fn = inst.exports.sql_parse_to_vdbe;
if (typeof fn !== "function") {
  throw new Error("missing sql_parse_to_vdbe export");
}
const SQL_BASE = 4096;
const OUT_BASE = 16384;
const results = [];
for (const c of req.cases) {
  u8.fill(0xAA, OUT_BASE, OUT_BASE + 1024);
  const sh = c.sql_hex;
  const slen = sh.length / 2;
  for (let i = 0; i < slen; i++) {
    u8[SQL_BASE + i] = parseInt(sh.slice(i * 2, i * 2 + 2), 16);
  }
  const argLen = BigInt.asIntN(64, BigInt(c.sql_len));
  const rc = fn(BigInt(SQL_BASE), BigInt(OUT_BASE), argLen, 0n);
  let outHex = "";
  for (let i = 0; i < 256; i++) {
    outHex += u8[OUT_BASE + i].toString(16).padStart(2, "0");
  }
  results.push({ rc: rc.toString(), out_hex: outHex });
}
console.log(JSON.stringify(results));
"#;

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = std::env::temp_dir().join(format!(
        "noble_sql_parser_wasm_{}_{}.json",
        std::process::id(),
        seq
    ));
    std::fs::write(&tmp_path, &payload).expect("write wasm payload json");

    let out = Command::new(&bun)
        .arg("-e")
        .arg(script)
        .arg(&tmp_path)
        .output()
        .expect("spawn bun");
    let _ = std::fs::remove_file(&tmp_path);

    assert!(
        out.status.success(),
        "bun wasm parity script failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let parsed: Vec<serde_json::Value> =
        serde_json::from_slice(&out.stdout).expect("valid json from bun");
    parsed
        .into_iter()
        .map(|v| {
            let rc: i64 = v["rc"]
                .as_str()
                .expect("rc string")
                .parse()
                .expect("rc i64");
            let bytes = hex_decode(v["out_hex"].as_str().expect("out_hex string"));
            (rc, bytes)
        })
        .collect()
}

#[test]
fn nssa_sql_parser_vdbe_compiles_x86_64_and_wasm32_with_full_parity() {
    let root = repo_root();
    let src = std::fs::read_to_string(root.join(KERNEL_REL_PATH))
        .expect("read kernels/sqlite/sql_parser_vdbe.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let prog = parse_store_world_ssa(&src, &reg).expect("parse sql_parser_vdbe.nssa");
    assert_eq!(prog.fn_name(), "sql_parse_to_vdbe");
    assert_eq!(prog.arity(), 4);
    assert_eq!(prog.entry_pre().readable_const, vec![(0, 4096)]);
    assert_eq!(prog.entry_pre().writable_const, vec![(1, 1024)]);

    // 1. Compile directly to x86-64 via noble-lower optimizing compiler.
    let fast = compile_store_world_ssa_fast(&src, &reg)
        .expect("compile_store_world_ssa_fast(sql_parser_vdbe.nssa)");
    assert!(fast.text_len > 0, "compiled x86-64 text must be non-empty");
    assert_eq!(fast.fn_name, "sql_parse_to_vdbe");

    // 2. Compile directly to WebAssembly 1.0 (`wasm32`) and validate.
    let wasm_opts = WasmEmitOptions::defined_memory(2, Some(4)).expect("wasm memory opts");
    let wasm = lower_store_world_to_wasm(&prog, &wasm_opts)
        .expect("lower_store_world_to_wasm(sql_parser_vdbe)");
    validate_wasm_module_bytes(&wasm.wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("internal validate_wasm_module_bytes");
    assert!(!wasm.wasm_bytes.is_empty());

    eprintln!(
        "COMPILED sql_parser_vdbe.nssa: x86_64_bytes={} frame_bytes={} stack_bound={} wasm32_bytes={} ssa_blake3={} x86_blake3={} wasm_blake3={}",
        fast.text_len,
        fast.frame_bytes,
        fast.static_stack_bound_bytes,
        wasm.wasm_bytes.len(),
        fast.ssa_blake3,
        fast.text_blake3,
        wasm.metadata.wasm_raw_blake3,
    );

    // 3. Evaluate all canonical valid & negative cases in pure Rust reference evaluator
    //    AND verify bit-for-bit parity against live Bun WebAssembly.Instance if available.
    const SQL_BASE: u64 = 0x10000;
    const OUT_BASE: u64 = 0x40000;

    let valid_cases = canonical_valid_cases();
    let neg_cases = canonical_negative_cases();

    let mut wasm_batch: Vec<(Vec<u8>, u64)> = Vec::new();

    for (sql, exp) in &valid_cases {
        let mut mem = BTreeMap::new();
        mem_write_slice(&mut mem, SQL_BASE, sql.as_bytes());
        mem_write_slice(&mut mem, OUT_BASE, &[0xAAu8; 1024]);
        let rc = eval_store_world_ssa(
            &prog,
            [SQL_BASE, OUT_BASE, sql.len() as u64, 0],
            &mut mem,
        )
        .unwrap_or_else(|e| panic!("eval failed for `{sql}`: {e}"));
        assert_eq!(rc as i64, 0, "expected rc=0 for `{sql}`, got {}", rc as i64);
        let out_bytes = mem_read_bytes(&mem, OUT_BASE, 256);
        assert_vdbe_matches(sql, &out_bytes, exp);
        wasm_batch.push((sql.as_bytes().to_vec(), sql.len() as u64));
    }

    for &(sql, exp_rc) in &neg_cases {
        let mut mem = BTreeMap::new();
        mem_write_slice(&mut mem, SQL_BASE, sql.as_bytes());
        mem_write_slice(&mut mem, OUT_BASE, &[0xAAu8; 1024]);
        let rc = eval_store_world_ssa(
            &prog,
            [SQL_BASE, OUT_BASE, sql.len() as u64, 0],
            &mut mem,
        )
        .unwrap_or_else(|e| panic!("eval failed for negative `{sql}`: {e}"));
        assert_eq!(
            rc as i64, exp_rc,
            "negative `{sql}` expected {exp_rc}, got {}",
            rc as i64
        );
        let hdr = mem_read_bytes(&mem, OUT_BASE, 64);
        assert!(
            hdr.iter().all(|&b| b == 0),
            "negative `{sql}` must zero 64-byte VDBE header"
        );
        if sql.starts_with("INSERT INTO items VALUES (1, 2)") {
            let slot0 = mem_read_bytes(&mem, OUT_BASE + 128, 32);
            assert!(
                slot0.iter().all(|&b| b == 0),
                "failed multi-row INSERT `{sql}` must scrub streamed op slots"
            );
        }
        wasm_batch.push((sql.as_bytes().to_vec(), sql.len() as u64));
    }

    // Also test oversized sql_len > 4096 (-100) including wrapped negative u64::MAX.
    for bad_len in [4097u64, 8192, u64::MAX] {
        let mut mem = BTreeMap::new();
        mem_write_slice(&mut mem, OUT_BASE, &[0xAAu8; 1024]);
        let rc = eval_store_world_ssa(&prog, [SQL_BASE, OUT_BASE, bad_len, 0], &mut mem)
            .expect("eval oversized len");
        assert_eq!(rc as i64, -100, "bad_len={bad_len} expected -100");
        let hdr = mem_read_bytes(&mem, OUT_BASE, 64);
        assert!(hdr.iter().all(|&b| b == 0));
        wasm_batch.push((b"BEGIN".to_vec(), bad_len));
    }

    if find_bun_bin().is_some() {
        let wasm_results = bun_validate_and_exec_batch(&wasm.wasm_bytes, &wasm_batch);
        assert_eq!(wasm_results.len(), wasm_batch.len());
        let n_valid = valid_cases.len();
        for (i, (sql, exp)) in valid_cases.iter().enumerate() {
            let (rc, ref out_bytes) = wasm_results[i];
            assert_eq!(rc, 0, "wasm32 rc mismatch for `{sql}`");
            assert_vdbe_matches(&format!("wasm32:{sql}"), out_bytes, exp);
        }
        for (j, &(sql, exp_rc)) in neg_cases.iter().enumerate() {
            let (rc, ref out_bytes) = wasm_results[n_valid + j];
            assert_eq!(rc, exp_rc, "wasm32 negative rc mismatch for `{sql}`");
            assert!(
                out_bytes[..64].iter().all(|&b| b == 0),
                "wasm32 negative `{sql}` must zero header"
            );
        }
        let ov_base = n_valid + neg_cases.len();
        for k in 0..3 {
            let (rc, ref out_bytes) = wasm_results[ov_base + k];
            assert_eq!(rc, -100, "wasm32 bad_len[{k}] expected -100");
            assert!(out_bytes[..64].iter().all(|&b| b == 0));
        }
        eprintln!(
            "WASM32_BUN_PARITY_PASS cases={} wasm_bytes={}",
            wasm_results.len(),
            wasm.wasm_bytes.len()
        );
    } else {
        eprintln!("INFO: bun not found on PATH/BUN_BIN; internal wasm_emit validator passed");
    }
}

/// System V AMD64 ABI trampoline checking all 6 callee-saved GPRs, `%rsp`,
/// pre-poisoning 8192 bytes (`1024` qwords) of stack below `%rsp` with `0xA5A5A5A5DEADBEEF`
/// before calling the compiled `.nssa` function (enforcing Invariant #17 arbitrary `stackMem0`),
/// and verifying that every qword strictly below `-(stack_guard_bytes)` remains untouched!
const TRAMPOLINE_ASM: &str = r#"
.text
.globl call_nssa4_abi_checked
.type call_nssa4_abi_checked, @function
call_nssa4_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)

    /* Poison full 8192 bytes below %rsp with 0xA5A5A5A5DEADBEEF before call. */
    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -8192(%rsp), %r11
    movq $1024, %rbx
.Lnssa_poison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lnssa_poison_fill

    /* Load known sentinels into all 6 callee-saved GPRs. */
    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r11
    movq 0(%r11), %r10
    movq 8(%r11), %rdi
    movq 16(%r11), %rsi
    movq 24(%r11), %rdx
    movq 32(%r11), %rcx
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je 1f
    orq $1, %rcx
1:  movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je 2f
    orq $2, %rcx
2:  movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je 3f
    orq $4, %rcx
3:  movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je 4f
    orq $8, %rcx
4:  movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je 5f
    orq $16, %rcx
5:  movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je 6f
    orq $32, %rcx
6:  cmpq 8(%rsp), %rsp
    je 7f
    orq $64, %rcx
7:
    /* Check untouched poison region below -stack_guard_bytes (args->stack_guard_qwords). */
    movq 0(%rsp), %r10
    movq 40(%r10), %rbx     /* qwords to check starting at -8192(%rsp) */
    movabsq $0xA5A5A5A5DEADBEEF, %rdx
    leaq -8192(%rsp), %r11
    testq %rbx, %rbx
    jz .Lnssa_poison_done
.Lnssa_poison_check:
    cmpq %rdx, (%r11)
    je 8f
    orq $256, %rcx
8:
    addq $8, %r11
    decq %rbx
    jnz .Lnssa_poison_check
.Lnssa_poison_done:

    movq 0(%rsp), %r11
    movq %rcx, 48(%r11)
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_nssa4_abi_checked, .-call_nssa4_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

/// C11 guarded silicon harness executing the compiled `.nssa` x86-64 `sql_parse_to_vdbe` binary
/// on `PROT_NONE`-flanked RX code & `PROT_NONE`-flanked input/output pages with poisoned stacks.
/// Performs ZERO SQL parsing: generates synthetic SQL strings from PRNG parameters and verifies
/// the compiled `.nssa` output matches the known ground-truth parameters + VDBE opcodes.
const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef struct {
    void *fn;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    uint64_t guard_qwords;
    uint64_t clobber;
} NssaCallArgs;

extern int64_t call_nssa4_abi_checked(NssaCallArgs *args);

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t splitmix64(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint64_t fnv1a_lower_c(const char *s) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        uint8_t c = (uint8_t)s[i];
        if (c >= 'A' && c <= 'Z') c = (uint8_t)(c + 32);
        h ^= (uint64_t)c;
        h *= 0x100000001b3ULL;
    }
    return h;
}

static void *load_exec_guarded(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    size_t sz = (size_t)n;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_sz = ((sz + page - 1) / page) * page;
    size_t total_sz = code_sz + 2 * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap exec"); exit(2); }
    uint8_t *code = base + page;
    if (mprotect(code, code_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    if (fread(code, 1, sz, f) != sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(code, code_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    *out_len = sz;
    return code;
}

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

static GuardBuf guard_alloc(size_t min_bytes) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = ((min_bytes + page - 1) / page) * page;
    if (payload_sz < page) payload_sz = page;
    size_t total_sz = payload_sz + 2 * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap guard"); exit(2); }
    uint8_t *payload = base + page;
    if (mprotect(payload, payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    GuardBuf g = { base, payload, total_sz, payload_sz };
    return g;
}

static void guard_free(GuardBuf g) { munmap(g.base, g.total_sz); }
static void guard_set_ro(GuardBuf g) {
    if (mprotect(g.payload, g.payload_sz, PROT_READ) != 0) { perror("mprotect RO"); exit(2); }
}
static void guard_set_rw(GuardBuf g) {
    if (mprotect(g.payload, g.payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
}

static void randomize_case(char *s) {
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if ((s[i] >= 'a' && s[i] <= 'z') || (s[i] >= 'A' && s[i] <= 'Z')) {
            if (splitmix64() & 1ULL) {
                if (s[i] >= 'a' && s[i] <= 'z') s[i] = (char)(s[i] - 32);
                else s[i] = (char)(s[i] + 32);
            }
        }
    }
}

static int64_t rand_sym_i64(void) {
    uint64_t k = splitmix64() % 12ULL;
    if (k == 0) return 0;
    if (k == 1) return 1;
    if (k == 2) return -1;
    if (k == 3) return 9223372036854775807LL;
    if (k == 4) return -9223372036854775807LL;
    if (k == 5) return (int64_t)(splitmix64() & 0x7FFFFFFFFFFFFFFFULL);
    if (k == 6) return -(int64_t)(splitmix64() & 0x7FFFFFFFFFFFFFFFULL);
    return (int64_t)(splitmix64() % 200001ULL) - 100000LL;
}

static const char *WS_VARIANTS[4] = { " ", "  ", "\t", " \n\r\t " };
static const char *TABLES[5] = { "items", "Accounts_01", "metrics", "orders_v2", "ledger_z" };

static int invoke_and_check_abi(
    void *fn,
    GuardBuf g_in,
    GuardBuf g_out,
    const uint8_t *sql,
    size_t sql_copy_len,
    uint64_t passed_len,
    uint64_t guard_qwords,
    int flush_right,
    int64_t *out_rc,
    uint64_t **out_words
) {
    guard_set_rw(g_in);
    uint8_t *in_ptr = flush_right
        ? (g_in.payload + g_in.payload_sz - sql_copy_len)
        : g_in.payload;
    if (sql_copy_len > 0) memcpy(in_ptr, sql, sql_copy_len);
    guard_set_ro(g_in);

    uint8_t *out_ptr = flush_right
        ? (g_out.payload + g_out.payload_sz - 1024)
        : g_out.payload;
    memset(out_ptr, 0xAA, 1024);

    NssaCallArgs args = {
        fn,
        (uint64_t)(uintptr_t)in_ptr,
        (uint64_t)(uintptr_t)out_ptr,
        passed_len,
        0ULL,
        guard_qwords,
        0ULL
    };
    *out_rc = call_nssa4_abi_checked(&args);
    *out_words = (uint64_t *)out_ptr;
    if (args.clobber != 0) {
        fprintf(stderr, "FAIL ABI/stack clobber=0x%" PRIx64 "\n", args.clobber);
        return -1;
    }
    return 0;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "usage: %s <sql_parser_vdbe.bin> <stack_bound_bytes> <valid_cases>\n", argv[0]);
        return 2;
    }
    size_t code_sz = 0;
    void *fn = load_exec_guarded(argv[1], &code_sz);
    uint64_t stack_bound = strtoull(argv[2], NULL, 10);
    size_t valid_cases = (size_t)strtoull(argv[3], NULL, 10);

    /* Guard region below -(stack_bound + 16) down to -8192 (exact peakStackFn check). */
    uint64_t active_bytes = ((stack_bound + 16ULL + 7ULL) & ~7ULL);
    if (active_bytes >= 8192ULL) {
        fprintf(stderr, "stack_bound too large: %" PRIu64 "\n", stack_bound);
        return 2;
    }
    uint64_t guard_qwords = (8192ULL - active_bytes) / 8ULL;

    /* 0. Negative controls on trampoline itself: catch %rbx clobber AND stack-bound violation. */
    {
        size_t page = (size_t)sysconf(_SC_PAGESIZE);
        uint8_t *bad_fn = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (bad_fn == MAP_FAILED) { perror("mmap neg"); return 2; }
        /* `inc %rbx; ret` */
        bad_fn[0] = 0x48; bad_fn[1] = 0xFF; bad_fn[2] = 0xC3; bad_fn[3] = 0xC3;
        if (mprotect(bad_fn, page, PROT_READ | PROT_EXEC) != 0) { perror("mprotect neg"); return 2; }
        NssaCallArgs neg = { bad_fn, 0, 0, 0, 0, guard_qwords, 0 };
        (void)call_nssa4_abi_checked(&neg);
        munmap(bad_fn, page);
        if (neg.clobber != 1ULL) {
            fprintf(stderr, "FAIL neg control rbx: expected 1 got 0x%" PRIx64 "\n", neg.clobber);
            return 9;
        }
    }
    {
        size_t page = (size_t)sysconf(_SC_PAGESIZE);
        uint8_t *bad_stk = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (bad_stk == MAP_FAILED) { perror("mmap neg stk"); return 2; }
        /* `movq $0, -8184(%rsp); ret` (clobbers -8192 relative to caller rsp, bit 8 = 0x100) */
        const uint8_t insns[] = { 0x48, 0xC7, 0x84, 0x24, 0x08, 0xE0, 0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0xC3 };
        memcpy(bad_stk, insns, sizeof(insns));
        if (mprotect(bad_stk, page, PROT_READ | PROT_EXEC) != 0) { perror("mprotect neg stk"); return 2; }
        NssaCallArgs neg = { bad_stk, 0, 0, 0, 0, guard_qwords, 0 };
        (void)call_nssa4_abi_checked(&neg);
        munmap(bad_stk, page);
        if (neg.clobber != 256ULL) {
            fprintf(stderr, "FAIL neg control stack breach: expected 256 got 0x%" PRIx64 "\n", neg.clobber);
            return 9;
        }
    }

    GuardBuf g_in = guard_alloc(4096);
    GuardBuf g_out = guard_alloc(4096);

    uint64_t total_calls = 0;
    const uint64_t MAGIC = 0x564442454E4F424CULL;
    const int64_t I64_MAX_SYM = 9223372036854775807LL;
    const int64_t I64_MIN_SYM = -9223372036854775807LL;

    char sql_buf[4096];

    /* 1. Fuzz >= 5,000 randomized valid SQL statements across all 11 kinds. */
    for (size_t c = 0; c < valid_cases; ++c) {
        uint64_t kind = (c % 11ULL) + 1ULL;
        const char *tbl = TABLES[splitmix64() % 5ULL];
        uint64_t exp_thash = fnv1a_lower_c(tbl);
        const char *ws1 = WS_VARIANTS[splitmix64() & 3ULL];
        const char *ws2 = WS_VARIANTS[splitmix64() & 3ULL];
        const char *semi = (splitmix64() & 1ULL) ? ";" : "";
        int flush_right = (int)(c & 1U);

        uint64_t exp_kind = kind;
        int64_t exp_a0 = 0, exp_a1 = 0, exp_a2 = 0, exp_a3 = -1;
        uint64_t exp_nops = 0;
        uint64_t exp_op[8][4];
        memset(exp_op, 0, sizeof(exp_op));
        exp_op[0][0] = 1; /* VDBE_OP_INIT */

        if (kind == 1) {
            int ifne = (int)(splitmix64() & 1ULL);
            int ncols = (int)(1 + (splitmix64() % 3ULL));
            if (ncols == 1) {
                snprintf(sql_buf, sizeof(sql_buf), "%sCREATE%sTABLE%s%s%s (id INTEGER PRIMARY KEY)%s%s",
                    ws1, ws2, ws1, ifne ? "IF NOT EXISTS " : "", tbl, semi, ws2);
            } else if (ncols == 2) {
                snprintf(sql_buf, sizeof(sql_buf), "%sCREATE%sTABLE%s%s%s (id INTEGER PRIMARY KEY, val INTEGER NOT NULL)%s",
                    ws1, ws2, ws1, ifne ? "IF NOT EXISTS " : "", tbl, semi);
            } else {
                snprintf(sql_buf, sizeof(sql_buf), "CREATE TABLE %s%s (id INT, val INT, tag TEXT)%s",
                    ifne ? "IF NOT EXISTS " : "", tbl, semi);
            }
            exp_a0 = ncols; exp_a1 = 0; exp_a2 = ifne; exp_a3 = -1;
            exp_nops = 3;
            exp_op[1][0] = 2; exp_op[1][1] = exp_thash; exp_op[1][2] = (uint64_t)ncols; exp_op[1][3] = 1;
            exp_op[2][0] = 13;
        } else if (kind == 2) {
            int64_t k0 = rand_sym_i64(), v0 = rand_sym_i64();
            int multi = (int)(splitmix64() % 3ULL);
            int swapped = (int)(splitmix64() & 1ULL);
            if (multi == 0) {
                if (swapped) {
                    snprintf(sql_buf, sizeof(sql_buf), "%sINSERT INTO %s (val, id) VALUES (%" PRId64 ", %" PRId64 ")%s",
                        ws1, tbl, v0, k0, semi);
                } else {
                    snprintf(sql_buf, sizeof(sql_buf), "%sINSERT INTO %s VALUES (%" PRId64 ", %" PRId64 ")%s",
                        ws1, tbl, k0, v0, semi);
                }
                exp_a0 = k0; exp_a1 = v0; exp_a2 = 0; exp_a3 = 1;
                exp_nops = 4;
                exp_op[1][0] = 2; exp_op[1][1] = exp_thash;
                exp_op[2][0] = 4; exp_op[2][1] = (uint64_t)k0; exp_op[2][2] = (uint64_t)v0; exp_op[2][3] = 0;
                exp_op[3][0] = 13;
            } else {
                int64_t k1 = rand_sym_i64(), v1 = rand_sym_i64();
                snprintf(sql_buf, sizeof(sql_buf), "INSERT INTO %s (id, val) VALUES (%" PRId64 ", %" PRId64 "), (%" PRId64 ", %" PRId64 ")%s",
                    tbl, k0, v0, k1, v1, semi);
                exp_a0 = k0; exp_a1 = v0; exp_a2 = 0; exp_a3 = 2;
                exp_nops = 5;
                exp_op[1][0] = 2; exp_op[1][1] = exp_thash;
                exp_op[2][0] = 4; exp_op[2][1] = (uint64_t)k0; exp_op[2][2] = (uint64_t)v0; exp_op[2][3] = 0;
                exp_op[3][0] = 4; exp_op[3][1] = (uint64_t)k1; exp_op[3][2] = (uint64_t)v1; exp_op[3][3] = 1;
                exp_op[4][0] = 13;
            }
        } else if (kind == 3) {
            int64_t k = rand_sym_i64();
            snprintf(sql_buf, sizeof(sql_buf), "%sSELECT%sid, val FROM %s WHERE id = %" PRId64 "%s%s",
                ws1, ws2, tbl, k, semi, ws2);
            exp_a0 = k; exp_a1 = 0; exp_a2 = 1; exp_a3 = -1;
            exp_nops = 4;
            exp_op[1][0] = 2; exp_op[1][1] = exp_thash;
            exp_op[2][0] = 3; exp_op[2][1] = (uint64_t)k;
            exp_op[3][0] = 13;
        } else if (kind == 4) {
            int mask = (int)(1 + (splitmix64() % 15ULL));
            char proj[128] = "";
            int first = 1;
            if (mask & 1) { strcat(proj, first ? "COUNT(*)" : ", COUNT(*)"); first = 0; }
            if (mask & 2) { strcat(proj, first ? "SUM(val)" : ", SUM(val)"); first = 0; }
            if (mask & 4) { strcat(proj, first ? "MIN(val)" : ", MIN(val)"); first = 0; }
            if (mask & 8) { strcat(proj, first ? "MAX(val)" : ", MAX(val)"); first = 0; }
            int mode = (int)(splitmix64() % 3ULL);
            int64_t lo = rand_sym_i64(), hi = rand_sym_i64();
            if (lo > hi) { int64_t t = lo; lo = hi; hi = t; }
            if (mode == 0) {
                snprintf(sql_buf, sizeof(sql_buf), "%sSELECT %s FROM %s WHERE val BETWEEN %" PRId64 " AND %" PRId64 "%s",
                    ws1, proj, tbl, lo, hi, semi);
                exp_a0 = lo; exp_a1 = hi; exp_a2 = mask; exp_a3 = 1;
            } else if (mode == 1) {
                snprintf(sql_buf, sizeof(sql_buf), "SELECT %s FROM %s WHERE val >= %" PRId64 " AND val <= %" PRId64 "%s",
                    proj, tbl, lo, hi, semi);
                exp_a0 = lo; exp_a1 = hi; exp_a2 = mask; exp_a3 = 1;
            } else {
                snprintf(sql_buf, sizeof(sql_buf), "SELECT %s FROM %s%s", proj, tbl, semi);
                exp_a0 = I64_MIN_SYM; exp_a1 = I64_MAX_SYM; exp_a2 = mask; exp_a3 = 0;
            }
            exp_nops = 4;
            exp_op[1][0] = 2; exp_op[1][1] = exp_thash;
            exp_op[2][0] = 7; exp_op[2][1] = (uint64_t)exp_a0; exp_op[2][2] = (uint64_t)exp_a1; exp_op[2][3] = (uint64_t)mask;
            exp_op[3][0] = 13;
        } else if (kind == 5) {
            int has_wh = (int)(splitmix64() & 1ULL);
            int has_ord = (int)(splitmix64() & 1ULL);
            int desc = has_ord ? (int)(splitmix64() & 1ULL) : 0;
            int by_val = has_ord ? (int)(splitmix64() & 1ULL) : 0;
            int has_lim = (int)(splitmix64() & 1ULL);
            int64_t lim = has_lim ? (int64_t)(splitmix64() % 500ULL) : -1;
            int64_t lo = has_wh ? rand_sym_i64() : 0;
            int64_t hi = has_wh ? rand_sym_i64() : 0;
            if (has_wh && lo > hi) { int64_t t = lo; lo = hi; hi = t; }
            char wh[128] = "", ord[64] = "", lims[64] = "";
            if (has_wh) snprintf(wh, sizeof(wh), " WHERE val BETWEEN %" PRId64 " AND %" PRId64, lo, hi);
            if (has_ord) snprintf(ord, sizeof(ord), " ORDER BY %s %s", by_val ? "val" : "id", desc ? "DESC" : "ASC");
            if (has_lim) snprintf(lims, sizeof(lims), " LIMIT %" PRId64, lim);
            snprintf(sql_buf, sizeof(sql_buf), "%sSELECT id, val FROM %s%s%s%s%s", ws1, tbl, wh, ord, lims, semi);
            exp_a0 = lo; exp_a1 = hi;
            exp_a2 = has_wh | (desc << 1) | (has_ord << 2) | (by_val << 3);
            exp_a3 = lim;
            exp_nops = 4;
            exp_op[1][0] = 2; exp_op[1][1] = exp_thash;
            exp_op[2][0] = 8; exp_op[2][1] = (uint64_t)lo; exp_op[2][2] = (uint64_t)hi; exp_op[2][3] = (uint64_t)lim;
            exp_op[3][0] = 13;
        } else if (kind == 6) {
            int64_t k = rand_sym_i64(), v = rand_sym_i64();
            snprintf(sql_buf, sizeof(sql_buf), "%sUPDATE %s SET val = %" PRId64 " WHERE id = %" PRId64 "%s",
                ws1, tbl, v, k, semi);
            exp_a0 = k; exp_a1 = v; exp_a2 = 0; exp_a3 = -1;
            exp_nops = 5;
            exp_op[1][0] = 2; exp_op[1][1] = exp_thash;
            exp_op[2][0] = 3; exp_op[2][1] = (uint64_t)k;
            exp_op[3][0] = 5; exp_op[3][1] = (uint64_t)k; exp_op[3][2] = (uint64_t)v;
            exp_op[4][0] = 13;
        } else if (kind == 7) {
            int64_t k = rand_sym_i64();
            snprintf(sql_buf, sizeof(sql_buf), "%sDELETE FROM %s WHERE id = %" PRId64 "%s", ws1, tbl, k, semi);
            exp_a0 = k; exp_a1 = 0; exp_a2 = 0; exp_a3 = -1;
            exp_nops = 5;
            exp_op[1][0] = 2; exp_op[1][1] = exp_thash;
            exp_op[2][0] = 3; exp_op[2][1] = (uint64_t)k;
            exp_op[3][0] = 6; exp_op[3][1] = (uint64_t)k;
            exp_op[4][0] = 13;
        } else if (kind == 8) {
            int tr = (int)(splitmix64() & 1ULL);
            snprintf(sql_buf, sizeof(sql_buf), "%sBEGIN%s%s%s", ws1, tr ? " TRANSACTION" : "", semi, ws2);
            exp_thash = 0; exp_nops = 3;
            exp_op[1][0] = 9; exp_op[2][0] = 13;
        } else if (kind == 9) {
            int tr = (int)(splitmix64() & 1ULL);
            snprintf(sql_buf, sizeof(sql_buf), "%sCOMMIT%s%s%s", ws1, tr ? " TRANSACTION" : "", semi, ws2);
            exp_thash = 0; exp_nops = 3;
            exp_op[1][0] = 10; exp_op[2][0] = 13;
        } else if (kind == 10) {
            int tr = (int)(splitmix64() & 1ULL);
            snprintf(sql_buf, sizeof(sql_buf), "%sROLLBACK%s%s%s", ws1, tr ? " TRANSACTION" : "", semi, ws2);
            exp_thash = 0; exp_nops = 3;
            exp_op[1][0] = 11; exp_op[2][0] = 13;
        } else {
            snprintf(sql_buf, sizeof(sql_buf), "%sPRAGMA%sintegrity_check%s%s", ws1, ws2, semi, ws2);
            exp_thash = 0; exp_nops = 3;
            exp_op[1][0] = 12; exp_op[2][0] = 13;
        }

        randomize_case(sql_buf);
        size_t slen = strlen(sql_buf);
        int64_t rc = 0;
        uint64_t *w = NULL;
        if (invoke_and_check_abi(fn, g_in, g_out, (const uint8_t *)sql_buf, slen, (uint64_t)slen, guard_qwords, flush_right, &rc, &w) != 0) {
            return 10;
        }
        total_calls++;

        if (rc != 0 || w[0] != MAGIC || w[1] != exp_kind ||
            (int64_t)w[2] != exp_a0 || (int64_t)w[3] != exp_a1 ||
            (int64_t)w[4] != exp_a2 || (int64_t)w[5] != exp_a3 ||
            w[6] != exp_nops || w[7] != exp_thash) {
            fprintf(stderr, "FAIL valid case=%zu sql=`%s` rc=%" PRId64 " magic=0x%" PRIx64 " kind=%" PRIu64 "(exp %" PRIu64 ") a=(%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 ") exp=(%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 ") nops=%" PRIu64 " th=0x%" PRIx64 "(exp 0x%" PRIx64 ")\n",
                c, sql_buf, rc, w[0], w[1], exp_kind,
                (int64_t)w[2], (int64_t)w[3], (int64_t)w[4], (int64_t)w[5],
                exp_a0, exp_a1, exp_a2, exp_a3, w[6], w[7], exp_thash);
            return 11;
        }
        for (uint64_t oi = 0; oi < exp_nops; ++oi) {
            size_t base = 8 + oi * 4;
            if (w[base] != exp_op[oi][0] || w[base+1] != exp_op[oi][1] ||
                w[base+2] != exp_op[oi][2] || w[base+3] != exp_op[oi][3]) {
                fprintf(stderr, "FAIL op mismatch case=%zu op=%" PRIu64 " sql=`%s`\n", c, oi, sql_buf);
                return 12;
            }
        }
    }

    /* 2. Exhaustive fail-closed negative controls (>= 1,000 calls). */
    typedef struct { const char *sql; int64_t exp_rc; } NegCase;
    const NegCase negs[] = {
        { "", -101 },
        { "   \t\r\n  ", -101 },
        { "DROP TABLE items;", -102 },
        { "ATTACH DATABASE foo;", -102 },
        { "ALTER TABLE items;", -102 },
        { "VACUUM;", -102 },
        { "SELECT", -103 },
        { "SELECT id FROM", -103 },
        { "SELECT COUNT(*) FROM items WHERE val BETWEEN 1 AND", -103 },
        { "INSERT INTO items VALUES (1,", -103 },
        { "UPDATE items SET val = 5 WHERE id =", -103 },
        { "DELETE FROM items WHERE", -103 },
        { "CREATE TABLE items ()", -103 },
        { "SELECT id FROM items WHERE id = -", -103 },
        { "SELECT id FROM items WHERE id = 123abc", -103 },
        { "SELECT id FROM items LIMIT -1", -103 },
        { "SELECT val FROM items WHERE id = 9223372036854775808", -104 },
        { "SELECT val FROM items WHERE id = -9223372036854775808", -104 },
        { "INSERT INTO items VALUES (1, 99999999999999999999)", -104 },
        { "SELECT AVG(val) FROM items", -105 },
        { "SELECT id, val FROM items JOIN other", -105 },
        { "SELECT id, val FROM items GROUP BY id", -105 },
        { "SELECT id, val FROM items WHERE val = 'abc'", -105 },
        { "SELECT id, val FROM items WHERE val = 1.25", -105 },
        { "UPDATE items SET val = 9", -105 },
        { "DELETE FROM items", -105 },
        { "PRAGMA journal_mode", -105 },
        { "DELETE FROM items WHERE val = 10", -105 },
        { "DELETE FROM items WHERE foo = 10", -105 },
        { "UPDATE items SET id = 99 WHERE val = 10", -105 },
        { "UPDATE items SET val = 99 WHERE foo = 10", -105 },
        { "SELECT SUM(id) FROM items", -105 },
        { "SELECT MIN(foo) FROM items", -105 },
        { "SELECT COUNT(foo) FROM items", -105 },
        { "SELECT foo FROM items", -105 },
        { "SELECT COUNT(*) FROM items WHERE id BETWEEN 1 AND 10", -105 },
        { "SELECT id, val FROM items WHERE id >= 1 AND id <= 10", -105 },
        { "SELECT id, val FROM items WHERE foo = 5", -105 },
        { "SELECT id, val FROM items WHERE id = 42 ORDER BY id DESC", -105 },
        { "SELECT id, val FROM items ORDER BY foo", -105 },
        { "INSERT INTO items (val, val) VALUES (1, 2)", -105 },
        { "INSERT INTO items (id, id) VALUES (1, 2)", -105 },
        { "INSERT INTO items (foo, bar) VALUES (1, 2)", -105 },
        { "BEGIN; COMMIT;", -109 },
        { "COMMIT trailing", -109 },
        { "SELECT id, val FROM items; EXTRA", -109 },
        { "SELECT id, val FROM items GARBAGE", -109 },
        { "DELETE FROM items WHERE id = 1 bogus", -109 },
        { "UPDATE items SET val = 2 WHERE id = 1 ; ;", -109 },
        { "INSERT INTO items VALUES (1, 2) extra", -109 },
    };
    const size_t n_negs = sizeof(negs) / sizeof(negs[0]);

    for (size_t rep = 0; rep < 30; ++rep) {
        for (size_t i = 0; i < n_negs; ++i) {
            size_t slen = strlen(negs[i].sql);
            int64_t rc = 0;
            uint64_t *w = NULL;
            if (invoke_and_check_abi(fn, g_in, g_out, (const uint8_t *)negs[i].sql, slen, (uint64_t)slen, guard_qwords, (int)((rep + i) & 1U), &rc, &w) != 0) {
                return 20;
            }
            total_calls++;
            if (rc != negs[i].exp_rc) {
                fprintf(stderr, "FAIL neg[%zu] sql=`%s` got=%" PRId64 " exp=%" PRId64 "\n", i, negs[i].sql, rc, negs[i].exp_rc);
                return 21;
            }
            for (int h = 0; h < 8; ++h) {
                if (w[h] != 0ULL) {
                    fprintf(stderr, "FAIL neg[%zu] non-zero header word %d = 0x%" PRIx64 "\n", i, h, w[h]);
                    return 22;
                }
            }
        }
    }

    /* 3. Oversized sql_len > 4096 negative controls (-100) + hostile random bytes (must never crash/clobber). */
    const uint64_t bad_lens[4] = { 4097ULL, 8192ULL, 1000000ULL, UINT64_MAX };
    for (size_t i = 0; i < 4; ++i) {
        int64_t rc = 0;
        uint64_t *w = NULL;
        const uint8_t dummy[6] = "BEGIN";
        if (invoke_and_check_abi(fn, g_in, g_out, dummy, 5, bad_lens[i], guard_qwords, (int)(i & 1U), &rc, &w) != 0) {
            return 30;
        }
        total_calls++;
        if (rc != -100 || w[0] != 0ULL) {
            fprintf(stderr, "FAIL bad_len=%" PRIu64 " rc=%" PRId64 "\n", bad_lens[i], rc);
            return 31;
        }
    }

    for (size_t c = 0; c < 256; ++c) {
        size_t rlen = (c == 0) ? 4096 : (size_t)(1 + (splitmix64() % 256ULL));
        uint8_t rbuf[4096];
        for (size_t j = 0; j < rlen; ++j) {
            rbuf[j] = (c == 0) ? (uint8_t)' ' : (uint8_t)(splitmix64() & 0xFFU);
        }
        int64_t rc = 0;
        uint64_t *w = NULL;
        if (invoke_and_check_abi(fn, g_in, g_out, rbuf, rlen, (uint64_t)rlen, guard_qwords, (int)(c & 1U), &rc, &w) != 0) {
            return 40;
        }
        total_calls++;
        if (c == 0 && rc != -101) {
            fprintf(stderr, "FAIL 4096-space expected -101 got %" PRId64 "\n", rc);
            return 41;
        }
        if (rc < 0 && w[0] != 0ULL) {
            fprintf(stderr, "FAIL random hostile c=%zu non-zero magic on error rc=%" PRId64 "\n", c, rc);
            return 42;
        }
    }

    /* 4. Quick throughput microbenchmark on compiled .nssa SQL parser. */
    typedef int64_t (*parse_fn_t)(const uint8_t *, uint8_t *, int64_t, int64_t);
    parse_fn_t pfn = (parse_fn_t)fn;
    const char *bench_sql = "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -500 AND 500;";
    size_t bench_len = strlen(bench_sql);
    uint8_t bench_out[1024];
    volatile int64_t sink = 0;
    for (int w = 0; w < 256; ++w) sink += pfn((const uint8_t *)bench_sql, bench_out, (int64_t)bench_len, 0);
    const int iters = 200000;
    uint64_t t0 = now_ns();
    for (int it = 0; it < iters; ++it) sink += pfn((const uint8_t *)bench_sql, bench_out, (int64_t)bench_len, 0);
    uint64_t dt = now_ns() - t0;
    double ns_per_query = (double)dt / (double)iters;

    guard_free(g_in);
    guard_free(g_out);

    printf("ZEN5_SQL_PARSER_VDBE_PASS total_calls=%" PRIu64 " mismatches=0 clobbers=0 sigsegv=0 ns_per_query=%.2f code_bytes=%zu sink=%" PRId64 "\n",
        total_calls, ns_per_query, code_sz, sink);
    return 0;
}
"#;

#[test]
fn live_zen5_prot_none_poisoned_stack_sql_parser_vdbe_fuzz_5000_plus() {
    let root = repo_root();
    let src = std::fs::read_to_string(root.join(KERNEL_REL_PATH))
        .expect("read kernels/sqlite/sql_parser_vdbe.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let fast = compile_store_world_ssa_fast(&src, &reg)
        .expect("compile_store_world_ssa_fast(sql_parser_vdbe.nssa)");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble_sql_parser_zen5_fuzz_{}_{}",
        std::process::id(),
        seq
    ));
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");

    let p_bin = tmp_dir.join("sql_parser_vdbe.bin");
    let p_c = tmp_dir.join("harness.c");
    let p_s = tmp_dir.join("trampoline.S");
    let p_exe = tmp_dir.join("harness");

    std::fs::write(&p_bin, &fast.text_bytes).expect("write sql_parser_vdbe.bin");
    std::fs::write(&p_c, HARNESS_C).expect("write harness.c");
    std::fs::write(&p_s, TRAMPOLINE_ASM).expect("write trampoline.S");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&p_c)
        .arg(&p_s)
        .args(["-o"])
        .arg(&p_exe)
        .output()
        .expect("spawn C compiler");
    assert!(
        build.status.success(),
        "C11 harness build failed ({cc}): {}",
        String::from_utf8_lossy(&build.stderr)
    );

    const VALID_FUZZ_CASES: usize = 5_000;
    let run = Command::new(&p_exe)
        .arg(&p_bin)
        .arg(fast.static_stack_bound_bytes.to_string())
        .arg(VALID_FUZZ_CASES.to_string())
        .output()
        .expect("run Zen 5 SQL parser PROT_NONE harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE SQL parser harness failed (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run.status
    );
    assert!(
        stdout.contains("ZEN5_SQL_PARSER_VDBE_PASS")
            && stdout.contains("mismatches=0 clobbers=0 sigsegv=0"),
        "missing pass sentinel in harness stdout:\n{stdout}"
    );
    eprintln!("{stdout}");
}
