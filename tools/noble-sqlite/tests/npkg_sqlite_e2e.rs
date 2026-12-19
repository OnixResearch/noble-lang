#![forbid(unsafe_code)]
//! Comprehensive End-to-End Test Suite for the 100% Pure Noble SSA (`.nssa`) SQLite3 `.npkg`
//! Packager & Dumb VFS Runner (`tools/noble-sqlite/`).
//!
//! ZERO Rust SQL / B-tree / WAL / varint logic: every SQL query, B-tree operation, and WAL
//! operation executes strictly inside verified `.nssa` machine code extracted from the packed
//! fat multi-arch `noble-sqlite.npkg` container, then cross-checked against official `sqlite3`
//! and Bun `WebAssembly.validate` + live `wasm32` execution.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::wasm_emit::{validate_wasm_module_bytes, WasmImportPolicy};
use noble_pack::format::parse_and_verify_npkg_integrity;
use noble_pack::isa::IsaProfile;
use noble_sqlite::{
    build_sqlite_npkg, inspect_npkg_bytes, load_and_verify_npkg_bytes, load_and_verify_npkg_file,
    pack_sqlite_npkg_to_file, wal_path_for, NpkgRunOptions, NpkgSqliteError, NpkgVfsRunner,
    SYM_SQL_BTREE_BSEARCH_X86, SYM_SQL_FILTER_SUM_AVX512, SYM_SQL_PAGER_BTREE_EXEC,
    SYM_SQL_PARSE_TO_VDBE, SYM_SQL_VARINT_BATCH_X86, SYM_SQL_WAL_CHECKSUM_X86,
    SYM_SQL_WAL_ENGINE_EXEC,
};
use noble_sqlite_kernels::{
    SQL_BTREE_BSEARCH_X86_BLAKE3, SQL_BTREE_BSEARCH_X86_LEN, SQL_FILTER_SUM_AVX512_BLAKE3,
    SQL_FILTER_SUM_AVX512_LEN, SQL_VARINT_BATCH_X86_BLAKE3, SQL_VARINT_BATCH_X86_LEN,
    SQL_WAL_CHECKSUM_X86_BLAKE3, SQL_WAL_CHECKSUM_X86_LEN,
};
use noble_verify_core::npkg_core::verify_npkg_structural_bytes;

static TEST_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TestTempDir {
    path: PathBuf,
}

impl TestTempDir {
    fn new(tag: &str) -> Self {
        let seq = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble_sqlite_e2e_{tag}_{pid}_{seq}"));
        fs::create_dir_all(&path).expect("create test tempdir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TestTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn find_sqlite3_bin() -> String {
    if let Ok(val) = std::env::var("NOBLE_SQLITE3_BIN") {
        let trimmed = val.trim();
        if !trimmed.is_empty() && Path::new(trimmed).exists() {
            return trimmed.to_string();
        }
    }
    "sqlite3".to_string()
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

fn run_sqlite3_query(db_path: &Path, sql: &str) -> String {
    let bin = find_sqlite3_bin();
    let out = Command::new(&bin)
        .arg(db_path)
        .arg(sql)
        .output()
        .unwrap_or_else(|e| panic!("failed to invoke `{bin}`: {e}"));
    assert!(
        out.status.success(),
        "sqlite3 failed on `{sql}`:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

#[test]
fn pack_verify_inspect_and_wasm32_bun_validation() {
    let built = build_sqlite_npkg().expect("build fat multi-arch noble-sqlite.npkg");
    let npkg_bytes = &built.npkg_bytes;

    // 1. Verify fail-closed through BOTH `noble_pack` and `noble_verify_core`.
    let parsed =
        parse_and_verify_npkg_integrity(npkg_bytes).expect("noble_pack integrity must pass");
    let structural =
        verify_npkg_structural_bytes(npkg_bytes).expect("noble_verify_core structural must pass");
    assert!(parsed.is_fat_multi_isa());
    assert!(structural.is_fat_multi_isa());
    assert_eq!(parsed.isa_slices().len(), 2);
    assert_eq!(structural.fat_slices().len(), 2);

    // 2. Honest metadata checks: NEVER fabricate admitted=true or independent_kernel_verified=true.
    assert!(!built.manifest.admitted);
    assert!(!built.manifest.independent_kernel_verified);
    assert_eq!(built.manifest.evidence_depth, "CONTAINER_INTEGRITY_ONLY");
    assert_eq!(built.manifest.declared_verification_tier, "AUTHENTICATED_BYTES");

    let inspection = inspect_npkg_bytes(npkg_bytes).expect("inspect npkg bytes");
    assert!(!inspection.admitted);
    assert!(!inspection.authenticated);
    assert!(!inspection.independent_kernel_verified);
    assert_eq!(inspection.elf_kind, "ET_DYN");
    assert_eq!(inspection.fat_slices, vec!["x86_64-avx512vl", "wasm32"]);

    // 3. Verify all 7 x86-64 symbols + 3 wasm32 symbols are present with exact digests.
    let handle = load_and_verify_npkg_bytes(npkg_bytes).expect("load_and_verify_npkg_bytes");
    assert_eq!(handle.x86_symbol_names().len(), 7);
    assert_eq!(handle.parser_x86().name(), SYM_SQL_PARSE_TO_VDBE);
    assert_eq!(handle.pager_x86().name(), SYM_SQL_PAGER_BTREE_EXEC);
    assert_eq!(handle.wal_x86().name(), SYM_SQL_WAL_ENGINE_EXEC);
    assert!(handle.parser_x86().bytes().len() > 1_000);
    assert!(handle.pager_x86().bytes().len() > 1_000);
    assert!(handle.wal_x86().bytes().len() > 1_000);

    let [kf, kb, kv, kw] = handle
        .superopt_leaves()
        .expect("all 4 triple-kernel-proved superopt leaves must be bundled");
    assert_eq!(kf.name(), SYM_SQL_FILTER_SUM_AVX512);
    assert_eq!(kf.bytes().len(), SQL_FILTER_SUM_AVX512_LEN);
    assert_eq!(kf.text_blake3(), SQL_FILTER_SUM_AVX512_BLAKE3);
    assert_eq!(kb.name(), SYM_SQL_BTREE_BSEARCH_X86);
    assert_eq!(kb.bytes().len(), SQL_BTREE_BSEARCH_X86_LEN);
    assert_eq!(kb.text_blake3(), SQL_BTREE_BSEARCH_X86_BLAKE3);
    assert_eq!(kv.name(), SYM_SQL_VARINT_BATCH_X86);
    assert_eq!(kv.bytes().len(), SQL_VARINT_BATCH_X86_LEN);
    assert_eq!(kv.text_blake3(), SQL_VARINT_BATCH_X86_BLAKE3);
    assert_eq!(kw.name(), SYM_SQL_WAL_CHECKSUM_X86);
    assert_eq!(kw.bytes().len(), SQL_WAL_CHECKSUM_X86_LEN);
    assert_eq!(kw.text_blake3(), SQL_WAL_CHECKSUM_X86_BLAKE3);

    // Verify zero unverified executable bytes in the native x86-64 slice.
    let x86_slice = parsed
        .isa_slices()
        .iter()
        .find(|s| s.isa_profile() == IsaProfile::X86_64Avx512Vl)
        .expect("x86_64-avx512vl slice");
    assert_eq!(
        x86_slice.span_coverage().expect("span coverage").unverified_bytes(),
        0
    );

    // 4. Verify the extracted `wasm32` slice is a spec-valid WebAssembly 1.0 module containing
    //    ALL 3 pure `.nssa` engine exports, and validate + execute it live in Bun!
    let wasm_bytes = handle
        .wasm32_module_bytes()
        .expect("fat .npkg must contain wasm32 slice");
    let decoded = validate_wasm_module_bytes(wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("wasm32 slice must pass internal WebAssembly 1.0 validator");
    assert_eq!(decoded.codes.len(), 3);

    if let Some(bun) = find_bun_bin() {
        let tmp = TestTempDir::new("wasm");
        let wasm_path = tmp.path().join("noble_sqlite.wasm");
        fs::write(&wasm_path, wasm_bytes).expect("write wasm");

        let js = r#"
import fs from "node:fs";
const bytes = fs.readFileSync(process.argv[1]);
if (!WebAssembly.validate(bytes)) {
  throw new Error("WebAssembly.validate failed on .npkg wasm32 slice");
}
const { instance } = await WebAssembly.instantiate(bytes, {});
const { memory, sql_parse_to_vdbe, sql_pager_btree_exec, sql_wal_engine_exec } = instance.exports;
if (!memory || !sql_parse_to_vdbe || !sql_pager_btree_exec || !sql_wal_engine_exec) {
  throw new Error("missing expected wasm32 exports");
}
const u8 = new Uint8Array(memory.buffer);
const dv = new DataView(memory.buffer);
const SQL_OFF = 0;
const VDBE_OFF = 4096;
const IO_OFF = 8192;
const DB_OFF = 16384;
const WAL_OFF = 557056;

const sql = new TextEncoder().encode("INSERT INTO items VALUES (42, -999);");
u8.set(sql, SQL_OFF);
const prc = sql_parse_to_vdbe(BigInt(SQL_OFF), BigInt(VDBE_OFF), BigInt(sql.length), 0n);
if (prc !== 0n) throw new Error(`wasm sql_parse_to_vdbe failed: ${prc}`);
if (dv.getBigUint64(VDBE_OFF, true) !== 0x564442454E4F424Cn) throw new Error("bad VDBE magic");
if (dv.getBigUint64(VDBE_OFF + 8, true) !== 2n) throw new Error("expected STMT_INSERT");

if (sql_pager_btree_exec(BigInt(DB_OFF), BigInt(IO_OFF), 1n, 0n) !== 0n) throw new Error("OP_INIT_DB failed");
dv.setBigInt64(IO_OFF + 0, dv.getBigInt64(VDBE_OFF + 16, true), true);
dv.setBigInt64(IO_OFF + 8, dv.getBigInt64(VDBE_OFF + 24, true), true);
if (sql_pager_btree_exec(BigInt(DB_OFF), BigInt(IO_OFF), 2n, 0n) !== 1n) throw new Error("OP_INSERT_ROW failed");
dv.setBigInt64(IO_OFF + 8, 0n, true);
if (sql_pager_btree_exec(BigInt(DB_OFF), BigInt(IO_OFF), 3n, 0n) !== 1n) throw new Error("OP_POINT_LOOKUP failed");
if (dv.getBigInt64(IO_OFF + 8, true) !== -999n) throw new Error("lookup value mismatch");
if (sql_pager_btree_exec(BigInt(DB_OFF), BigInt(IO_OFF), 7n, 0n) !== 0n) throw new Error("OP_VALIDATE_DB failed");

if (sql_wal_engine_exec(BigInt(DB_OFF), BigInt(WAL_OFF), 1n, 1n) !== 0n) throw new Error("WAL_INIT failed");
if (sql_wal_engine_exec(BigInt(DB_OFF), BigInt(WAL_OFF), 2n, 1n) !== 1n) throw new Error("WAL_APPEND p1 failed");
if (sql_wal_engine_exec(BigInt(DB_OFF), BigInt(WAL_OFF), 2n, 2n | (2n << 32n)) !== 2n) throw new Error("WAL_APPEND p2 failed");
if (sql_wal_engine_exec(BigInt(DB_OFF), BigInt(WAL_OFF), 4n, 0n) !== 2n) throw new Error("WAL_VERIFY failed");
console.log("WASM32_NPKG_E2E_OK");
"#;

        let out = Command::new(&bun)
            .arg("-e")
            .arg(js)
            .arg(&wasm_path)
            .output()
            .expect("invoke bun");
        assert!(
            out.status.success(),
            "Bun wasm32 validation failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains("WASM32_NPKG_E2E_OK"));
    }

    println!(
        "NPKG_PACK_OK bytes={} npkg_blake3={} parser={}B pager={}B wal={}B wasm32={}B",
        built.npkg_bytes.len(),
        built.manifest.npkg_blake3,
        handle.parser_x86().bytes().len(),
        handle.pager_x86().bytes().len(),
        handle.wal_x86().bytes().len(),
        wasm_bytes.len(),
    );
}

#[test]
fn full_sql_workflow_from_npkg_and_official_sqlite3_parity() {
    let tmp = TestTempDir::new("workflow");
    let npkg_path = tmp.path().join("noble-sqlite.npkg");
    let db_path = tmp.path().join("items.db");

    // Pack & reload from disk strictly through fail-closed verification.
    let built = pack_sqlite_npkg_to_file(&npkg_path).expect("pack .npkg to disk");
    let handle = load_and_verify_npkg_file(&npkg_path).expect("verify .npkg from disk");
    assert_eq!(handle.npkg_blake3(), built.manifest.npkg_blake3);

    let runner = NpkgVfsRunner::from_verified_npkg(&handle).expect("compile VFS runner");

    // 1. Run full transactional SQL workflow strictly via `.npkg`'s compiled `.nssa` code:
    //    CREATE TABLE, BEGIN, INSERT (positive + negative keys/vals), COMMIT,
    //    BEGIN + INSERT + UPDATE + ROLLBACK, UPDATE, DELETE, SELECT point, SELECT range agg,
    //    and PRAGMA integrity_check.
    let script = "\
        CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER);\n\
        BEGIN;\n\
        INSERT INTO items VALUES (-50, -5000), (1, 100), (2, 250), (3, -75), (10, 1000), (42, 4200);\n\
        INSERT INTO items VALUES (100, 9999), (200, -12345), (300, 555);\n\
        COMMIT;\n\
        BEGIN;\n\
        INSERT INTO items VALUES (9999, 77777);\n\
        UPDATE items SET val = -1 WHERE id = 1;\n\
        ROLLBACK;\n\
        UPDATE items SET val = 333 WHERE id = 2;\n\
        DELETE FROM items WHERE id = 3;\n\
        SELECT val FROM items WHERE id = 2;\n\
        SELECT val FROM items WHERE id = 9999;\n\
        SELECT val FROM items WHERE id = -50;\n\
        SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -6000 AND 5000;\n\
        SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;\n\
        PRAGMA integrity_check;\n\
    ";

    let out = runner
        .run_script(
            &db_path,
            script,
            NpkgRunOptions {
                wal_mode: true,
                fsync: true,
            },
        )
        .expect("execute full SQL workflow via .npkg");

    assert!(out.db_file_bytes >= 8192);
    assert!(out.wal_file_bytes > 32, "expected non-empty SQLite3 WAL file");
    assert!(wal_path_for(&db_path).exists());
    assert!(out.total_nssa_calls >= 20);

    // Check individual statement outputs from `.npkg`.
    assert_eq!(out.statements.len(), 17);
    // Index 11: SELECT val FROM items WHERE id = 2 -> [[333]]
    assert_eq!(out.statements[11].rows, vec![vec![Some(333)]]);
    // Index 12: SELECT val FROM items WHERE id = 9999 -> [] (rolled back!)
    assert!(out.statements[12].rows.is_empty());
    // Index 13: SELECT val FROM items WHERE id = -50 -> [[-5000]]
    assert_eq!(out.statements[13].rows, vec![vec![Some(-5000)]]);
    // Index 14: range agg [-6000..5000]: (-50,-5000), (1,100), (2,333), (10,1000), (42,4200), (300,555)
    //   count=6, sum=1188, min=-5000, max=4200
    assert_eq!(
        out.statements[14].rows,
        vec![vec![Some(6), Some(1188), Some(-5000), Some(4200)]]
    );
    // Index 15: full table agg (8 surviving rows): sum = 1188 + 9999 - 12345 = -1158, min=-12345, max=9999
    assert_eq!(
        out.statements[15].rows,
        vec![vec![Some(8), Some(-1158), Some(-12345), Some(9999)]]
    );
    // Index 16: PRAGMA integrity_check -> ok
    assert_eq!(out.statements[16].integrity_status.as_deref(), Some("ok"));

    // 2. Re-open the persisted `.db` + `-wal` in a SECOND `.npkg` invocation (exercises
    //    `sql_wal_engine_exec(WAL_RECOVER_AND_CHECKPOINT)` on open + persistence).
    let out2 = runner
        .run_script(
            &db_path,
            "INSERT INTO items VALUES (500, 5000); SELECT val FROM items WHERE id = 500; PRAGMA integrity_check;",
            NpkgRunOptions {
                wal_mode: true,
                fsync: true,
            },
        )
        .expect("second invocation on persisted WAL db");
    assert_eq!(out2.statements[1].rows, vec![vec![Some(5000)]]);
    assert_eq!(out2.statements[2].integrity_status.as_deref(), Some("ok"));

    // 3. Cross-check emitted `.db` + `-wal` with OFFICIAL `sqlite3` 3.53.3!
    let integrity = run_sqlite3_query(&db_path, "PRAGMA integrity_check;");
    assert_eq!(
        integrity, "ok",
        "official sqlite3 PRAGMA integrity_check MUST be ok"
    );

    let all_agg = run_sqlite3_query(
        &db_path,
        "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;",
    );
    assert_eq!(all_agg, "9|3842|-12345|9999");

    let range_agg = run_sqlite3_query(
        &db_path,
        "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -6000 AND 5000;",
    );
    assert_eq!(range_agg, "7|6188|-5000|5000");

    let dump_rows = run_sqlite3_query(&db_path, "SELECT id, val FROM items ORDER BY id;");
    assert_eq!(
        dump_rows,
        "-50|-5000\n1|100\n2|333\n10|1000\n42|4200\n100|9999\n200|-12345\n300|555\n500|5000"
    );

    // 4. Negative controls straight from `.nssa` parser & pager (fail-closed):
    //    a) Trailing garbage after valid SQL -> -109 (whole-input exhaustion, Invariant #13)
    let err_trail = runner
        .run_statements(
            &db_path,
            &["SELECT val FROM items WHERE id = 1; DROP TABLE items;"],
            NpkgRunOptions::default(),
        )
        .expect_err("trailing garbage must fail closed with -109");
    assert_eq!(
        err_trail,
        NpkgSqliteError::SqlEngineError {
            nssa_rc: -109,
            message: "sql_parse_to_vdbe rejected SQL".to_string(),
        }
    );

    //    b) Wrong column name -> -105 (strict column validation in sql_parser_vdbe.nssa)
    let err_col = runner
        .run_statements(
            &db_path,
            &["SELECT bogus FROM items WHERE id = 1;"],
            NpkgRunOptions::default(),
        )
        .expect_err("unknown column must fail closed with -105");
    assert!(matches!(
        err_col,
        NpkgSqliteError::SqlEngineError { nssa_rc: -105, .. }
    ));

    //    c) Duplicate primary key -> -2 (rejected inside sql_pager_btree.nssa)
    let err_dup = runner
        .run_statements(
            &db_path,
            &["INSERT INTO items VALUES (1, 999);"],
            NpkgRunOptions::default(),
        )
        .expect_err("duplicate rowid must fail closed with -2");
    assert!(matches!(
        err_dup,
        NpkgSqliteError::SqlEngineError { nssa_rc: -2, .. }
    ));
}

#[test]
fn cli_pack_inspect_and_run_end_to_end() {
    let tmp = TestTempDir::new("cli");
    let npkg_path = tmp.path().join("cli_test.npkg");
    let db_path = tmp.path().join("cli_test.db");
    let bin = env!("CARGO_BIN_EXE_noble-sqlite");

    // 1. `noble-sqlite pack --out <PATH.npkg> --json`
    let pack_out = Command::new(bin)
        .args(["pack", "--out"])
        .arg(&npkg_path)
        .arg("--json")
        .output()
        .expect("run noble-sqlite pack");
    assert!(
        pack_out.status.success(),
        "pack failed: {}",
        String::from_utf8_lossy(&pack_out.stderr)
    );
    let pack_json: serde_json::Value =
        serde_json::from_slice(&pack_out.stdout).expect("valid pack JSON");
    assert_eq!(pack_json["admitted"], serde_json::Value::Bool(false));
    assert_eq!(
        pack_json["independent_kernel_verified"],
        serde_json::Value::Bool(false)
    );

    // 2. `noble-sqlite inspect --npkg <PATH.npkg> --json`
    let insp_out = Command::new(bin)
        .args(["inspect", "--npkg"])
        .arg(&npkg_path)
        .arg("--json")
        .output()
        .expect("run noble-sqlite inspect");
    assert!(
        insp_out.status.success(),
        "inspect failed: {}",
        String::from_utf8_lossy(&insp_out.stderr)
    );
    let insp_json: serde_json::Value =
        serde_json::from_slice(&insp_out.stdout).expect("valid inspect JSON");
    assert_eq!(insp_json["admitted"], serde_json::Value::Bool(false));
    assert_eq!(insp_json["elf_kind"], "ET_DYN");

    // 3. `noble-sqlite run --npkg <PATH.npkg> --db <PATH.db> --exec "<SQL>" --wal --json`
    let run_out = Command::new(bin)
        .args(["run", "--npkg"])
        .arg(&npkg_path)
        .arg("--db")
        .arg(&db_path)
        .args([
            "--exec",
            "CREATE TABLE items(id INTEGER PRIMARY KEY, val INTEGER); BEGIN; INSERT INTO items VALUES (7, 700), (8, 800); COMMIT; SELECT COUNT(*), SUM(val) FROM items; PRAGMA integrity_check;",
            "--wal",
            "--json",
        ])
        .output()
        .expect("run noble-sqlite run");
    assert!(
        run_out.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let run_json: serde_json::Value =
        serde_json::from_slice(&run_out.stdout).expect("valid run JSON");
    assert_eq!(run_json["statements"][4]["rows"][0][0], 2);
    assert_eq!(run_json["statements"][4]["rows"][0][1], 1500);
    assert_eq!(run_json["statements"][5]["integrity_status"], "ok");

    assert_eq!(run_sqlite3_query(&db_path, "PRAGMA integrity_check;"), "ok");
    assert_eq!(
        run_sqlite3_query(&db_path, "SELECT COUNT(*), SUM(val) FROM items;"),
        "2|1500"
    );
}

#[test]
fn fail_closed_one_bit_npkg_tamper_rejected_before_exec() {
    let built = build_sqlite_npkg().expect("build valid .npkg");
    let pkg = &built.npkg_bytes;
    let verified = parse_and_verify_npkg_integrity(pkg).expect("valid npkg");
    let hdr = verified.header();

    let wasm_slice = verified
        .isa_slices()
        .iter()
        .find(|s| s.isa_profile() == IsaProfile::Wasm32)
        .expect("wasm32 slice");
    let wasm_abs_off = usize::try_from(hdr.payload_off + wasm_slice.payload_offset())
        .expect("wasm abs offset");

    let probe_offsets = [
        ("header", 16usize),
        ("symtab", usize::try_from(hdr.symtab_off).expect("symtab")),
        ("metadata", usize::try_from(hdr.metadata_off).expect("metadata")),
        (
            "zero_padding",
            usize::try_from(hdr.metadata_off + hdr.metadata_len).expect("pad"),
        ),
        (
            "x86_64_exec_text",
            usize::try_from(hdr.exec_text_off).expect("exec_text"),
        ),
        (
            "nfat_payload_dir",
            usize::try_from(hdr.payload_off + 16).expect("payload"),
        ),
        ("wasm32_slice_magic", wasm_abs_off),
        ("wasm32_slice_body", wasm_abs_off + 24),
    ];

    let tmp = TestTempDir::new("tamper");
    let bin = env!("CARGO_BIN_EXE_noble-sqlite");

    for (region, off) in probe_offsets {
        let mut tampered = pkg.clone();
        tampered[off] ^= 0x01;

        assert!(
            parse_and_verify_npkg_integrity(&tampered).is_err(),
            "noble_pack MUST reject 1-bit tamper in {region} (off={off})"
        );
        assert!(
            verify_npkg_structural_bytes(&tampered).is_err(),
            "noble_verify_core MUST reject 1-bit tamper in {region} (off={off})"
        );
        let err = load_and_verify_npkg_bytes(&tampered)
            .expect_err("load_and_verify_npkg_bytes MUST reject 1-bit tamper before RX");
        assert_eq!(err.code(), "E_NPKG_SQLITE_VERIFY");

        // Also assert CLI `noble-sqlite run` fails closed before executing anything.
        let bad_npkg = tmp.path().join(format!("tampered_{region}.npkg"));
        let untouched_db = tmp.path().join(format!("untouched_{region}.db"));
        fs::write(&bad_npkg, &tampered).expect("write tampered npkg");
        let cli_res = Command::new(bin)
            .args(["run", "--npkg"])
            .arg(&bad_npkg)
            .arg("--db")
            .arg(&untouched_db)
            .args(["--exec", "PRAGMA integrity_check;"])
            .output()
            .expect("invoke CLI on tampered npkg");
        assert!(
            !cli_res.status.success(),
            "CLI MUST reject tampered .npkg ({region}) before execution"
        );
        assert!(
            !untouched_db.exists(),
            "tampered .npkg ({region}) MUST NOT create or modify DB"
        );
    }
}
