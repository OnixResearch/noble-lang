#![forbid(unsafe_code)]
//! Comprehensive End-to-End Test Suite for Real Proof-Carrying `.npkg` v3, Strict `.unpkg`
//! Separation, Zero-C-VDBE `sql_vdbe_root_exec`, and 4-Layer CA Store Bridge (`tools/noble-sqlite/`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::wasm_emit::{validate_wasm_module_bytes, WasmImportPolicy};
use noble_pack::unpkg::{E_NPKG_PROOF_REQUIRED, E_UNPKG_NOT_NPKG, UNPKG_MAGIC};
use noble_sqlite::{
    build_sqlite_npkg_v3, build_sqlite_npkg_v3_from_repo, build_sqlite_unpkg,
    consumer_expected_sqlite_v3_statements, default_repo_root, export_sqlite_v3_proof_bundle,
    inspect_container_bytes, load_and_verify_npkg_v3_bytes, load_and_verify_npkg_v3_file,
    load_unverified_unpkg_bytes_dev_only, pack_sqlite_npkg_v3_to_file, wal_path_for,
    CaPublishMetadata, CaResolutionOutcome, FourLayerSlotKey, HotSwapCandidateRequest,
    NpkgRunOptions, NpkgSqliteError, NpkgVfsRunner, SqliteCaStore, SqliteLmsSigner,
    COMPOSED_VDBE_ROOT_LEAN_PROOF, E_CA_STORE_SPEC_ID_MISMATCH, E_CA_STORE_STACK_WIDENED,
    E_CA_STORE_TAMPERED_BLOB, NOBLE_CONTENT_STORE_SCHEMA_V1, NSSA_VDBE_ROOT_REL_PATH,
    NSSA_WAL_REL_PATH, SQL_VDBE_ROOT_LINKED_BYTES, SQL_VDBE_ROOT_PEAK_STACK_BYTES,
    SQL_VDBE_ROOT_RAW_BLAKE3, SYM_SQL_BTREE_BSEARCH_X86, SYM_SQL_FILTER_SUM_AVX512,
    SYM_SQL_PAGER_BTREE_EXEC, SYM_SQL_PARSE_TO_VDBE, SYM_SQL_VARINT_BATCH_X86,
    SYM_SQL_VDBE_ROOT_EXEC, SYM_SQL_WAL_CHECKSUM_X86, SYM_SQL_WAL_ENGINE_EXEC,
};
use noble_sqlite_kernels::{
    SQL_BTREE_BSEARCH_X86_BLAKE3, SQL_BTREE_BSEARCH_X86_LEN, SQL_FILTER_SUM_AVX512_BLAKE3,
    SQL_FILTER_SUM_AVX512_LEN, SQL_VARINT_BATCH_X86_BLAKE3, SQL_VARINT_BATCH_X86_LEN,
    SQL_WAL_CHECKSUM_X86_BLAKE3, SQL_WAL_CHECKSUM_X86_LEN,
};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::pqc_lms::LmsSignature;
use noble_verify_core::recipe::alpha_rename_nssa_ident;
use noble_verify_core::OptionBNoStdExprAst;
use noble_witness_check::npkg_v3::NPKG_REPLAYED_STATEMENT_ONLY_STATUS;

static TEST_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TestTempDir {
    path: PathBuf,
}

impl TestTempDir {
    fn new(tag: &str) -> Self {
        let seq = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble_sqlite_v3_e2e_{tag}_{pid}_{seq}"));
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

fn parse_lean_nat_def(src: &str, name: &str) -> u64 {
    let needle = format!("def {name} : Nat :=");
    let line = src
        .lines()
        .find(|l| l.trim_start().starts_with(&needle))
        .unwrap_or_else(|| panic!("missing Lean def `{name}`"));
    let rhs = line
        .split_once(":=")
        .expect("Lean def `:=`")
        .1
        .trim();
    if let Some(hex) = rhs.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).unwrap_or_else(|e| panic!("bad hex `{rhs}` for `{name}`: {e}"))
    } else {
        rhs.parse::<u64>()
            .unwrap_or_else(|e| panic!("bad dec `{rhs}` for `{name}`: {e}"))
    }
}

fn parse_lean_u8_list_def(src: &str, name: &str) -> Vec<u8> {
    let needle = format!("def {name} : List UInt8 :=");
    let start = src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing Lean byte list `{name}`"));
    let after = &src[start + needle.len()..];
    let lb = after.find('[').expect("opening `[`");
    let rb = after[lb + 1..].find(']').expect("closing `]`");
    let inner = &after[lb + 1..lb + 1 + rb];
    inner
        .split(',')
        .map(|tok| tok.trim())
        .filter(|tok| !tok.is_empty())
        .map(|tok| {
            let hex = tok
                .strip_prefix("0x")
                .unwrap_or_else(|| panic!("expected 0x byte literal, got `{tok}`"));
            u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid byte literal `{tok}`: {e}"))
        })
        .collect()
}

fn parse_lean_callee_spec(src: &str, def_name: &str) -> (usize, usize, usize, u64) {
    let needle = format!("def {def_name} : SqlComposedCalleeSpec :=");
    let start = src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing Lean callee spec `{def_name}`"));
    let after = &src[start + needle.len()..];
    let lb = after.find('{').expect("opening `{`");
    let rb = after[lb + 1..].find('}').expect("closing `}`");
    let body = &after[lb + 1..lb + 1 + rb];

    let mut target_offset = None;
    let mut byte_len = None;
    let mut frame_bytes = None;
    let mut raw_blake3_hi64 = None;
    for line in body.lines() {
        let trimmed = line.trim();
        let Some((lhs, rhs)) = trimmed.split_once(":=") else {
            continue;
        };
        let field = lhs.trim();
        let val_str = rhs.trim();
        let val = if let Some(hex) = val_str.strip_prefix("0x") {
            u64::from_str_radix(hex, 16).expect("valid hex")
        } else {
            val_str.parse::<u64>().expect("valid decimal")
        };
        match field {
            "targetOffset" => target_offset = Some(usize::try_from(val).expect("usize")),
            "byteLen" => byte_len = Some(usize::try_from(val).expect("usize")),
            "frameBytes" => frame_bytes = Some(usize::try_from(val).expect("usize")),
            "rawBlake3Hi64" => raw_blake3_hi64 = Some(val),
            _ => {}
        }
    }
    (
        target_offset.expect("targetOffset"),
        byte_len.expect("byteLen"),
        frame_bytes.expect("frameBytes"),
        raw_blake3_hi64.expect("rawBlake3Hi64"),
    )
}

#[test]
fn pack_real_npkg_v3_nostd_cic_replay_and_unpkg_isolation() {
    let repo = default_repo_root().expect("repo root");
    let signer = SqliteLmsSigner::sqlite_release_signer();

    // 1. Packing `.npkg` v3 without real NLD1 proof deltas MUST fail closed with E_NPKG_PROOF_REQUIRED!
    let missing_err = build_sqlite_npkg_v3_from_repo(&repo, None, &signer)
        .err()
        .expect("packing .npkg without NLD1 proofs MUST fail closed");
    assert_eq!(missing_err.code(), E_NPKG_PROOF_REQUIRED);

    // 2. Pack REAL `.npkg` v3 with live Lean 4.35 NLD1 deltas + SP 800-208 LMS signature.
    let built = build_sqlite_npkg_v3().expect("build real proof-carrying noble-sqlite.npkg v3");
    assert_eq!(&built.npkg_bytes[0..8], b"NPKG\x03\x00\x00\x00");
    assert_eq!(built.manifest.status, NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    // Statement-bound replay, honestly not `admitted`/`spec_verified`: the SQLite theorems are
    // not bound to the symbols' bytes (audit C1/C2).
    assert!(!built.manifest.admitted);
    assert!(!built.manifest.spec_verified);
    assert!(built.manifest.statement_bound);
    assert!(built.manifest.statement_bound);
    // Invariant #15 / P0-1: single-kernel in-process NoStdLeanKernel replay NEVER forges
    // `independent_kernel_verified = true` (reserved for offline triple-kernel verification).
    assert!(!built.manifest.independent_kernel_verified);
    assert!(built.witness.live_replayed());
    assert_eq!(built.manifest.replayed_symbol_count, 5);
    assert_eq!(built.manifest.linked_vdbe_root_bytes, SQL_VDBE_ROOT_LINKED_BYTES);
    assert_eq!(built.manifest.linked_vdbe_root_blake3, SQL_VDBE_ROOT_RAW_BLAKE3);
    assert!(built.manifest.total_delta_theorems_checked >= 5);

    // Re-verify from raw bytes via `#![no_std]` NoStdLeanKernel + consumer-owned OptionBNoStdExprAst!
    let handle = load_and_verify_npkg_v3_bytes(
        &built.npkg_bytes,
        &built.lms_pubkey,
        &built.lms_signature,
        &built.proof_bundle.base_checkpoint,
        None,
    )
    .expect("load_and_verify_npkg_v3_bytes must replay the statement-bound proofs");
    assert!(!handle.admitted());
    assert!(!handle.spec_verified());
    assert!(!handle.code_bound());
    assert!(handle.statement_bound());
    assert!(handle.statement_bound());
    assert!(!handle.independent_kernel_verified());
    assert_eq!(handle.x86_symbol_names().len(), 5);
    assert_eq!(handle.vdbe_root_x86().name(), SYM_SQL_VDBE_ROOT_EXEC);
    assert_eq!(handle.vdbe_root_x86().bytes().len(), SQL_VDBE_ROOT_LINKED_BYTES);
    assert_eq!(handle.vdbe_root_x86().text_blake3(), SQL_VDBE_ROOT_RAW_BLAKE3);
    assert_eq!(
        handle.vdbe_root_x86().stack_bound_bytes(),
        SQL_VDBE_ROOT_PEAK_STACK_BYTES
    );

    // Verbatim Rust-to-Lean byte-binding check: prove zero drift between the `.npkg` v3
    // `sql_vdbe_root_exec` binary and `NobleSqliteComposedNpkgV3Proof.lean`!
    let lean_src = fs::read_to_string(
        default_repo_root()
            .expect("repo root")
            .join(COMPOSED_VDBE_ROOT_LEAN_PROOF),
    )
    .expect("read NobleSqliteComposedNpkgV3Proof.lean");
    let lean_linked_len = usize::try_from(parse_lean_nat_def(&lean_src, "SQL_VDBE_ROOT_LINKED_BYTES"))
        .expect("linked len");
    let lean_caller_len = usize::try_from(parse_lean_nat_def(&lean_src, "SQL_VDBE_ROOT_CALLER_BYTES"))
        .expect("caller len");
    let lean_root_frame = usize::try_from(parse_lean_nat_def(&lean_src, "SQL_VDBE_ROOT_FRAME_BYTES"))
        .expect("root frame");
    let lean_root_b3_hi64 = parse_lean_nat_def(&lean_src, "SQL_VDBE_ROOT_RAW_BLAKE3_HI64");
    let lean_epilogue_off =
        usize::try_from(parse_lean_nat_def(&lean_src, "sqlVdbeRootEpilogueOffset"))
            .expect("epilogue off");
    let lean_prologue = parse_lean_u8_list_def(&lean_src, "sqlVdbeRootPrologueBytes");
    let lean_epilogue = parse_lean_u8_list_def(&lean_src, "sqlVdbeRootEpilogueBytes");

    let root_bytes = handle.vdbe_root_x86().bytes();
    assert_eq!(root_bytes.len(), lean_linked_len);
    assert_eq!(built.linked_root.caller_len, lean_caller_len);
    assert_eq!(built.linked_root.frame_bytes, lean_root_frame);
    assert_eq!(lean_prologue.len(), 40);
    assert_eq!(lean_epilogue.len(), 17);
    assert_eq!(lean_epilogue_off + lean_epilogue.len(), lean_caller_len);
    assert_eq!(
        &root_bytes[0..lean_prologue.len()],
        lean_prologue.as_slice(),
        "verbatim 40 B SysV prologue in .npkg v3 sql_vdbe_root_exec MUST match NobleSqliteComposedNpkgV3Proof.lean"
    );
    assert_eq!(
        &root_bytes[lean_epilogue_off..lean_epilogue_off + lean_epilogue.len()],
        lean_epilogue.as_slice(),
        "verbatim 17 B SysV epilogue in .npkg v3 sql_vdbe_root_exec MUST match NobleSqliteComposedNpkgV3Proof.lean"
    );
    let actual_root_hi64 = u64::from_str_radix(&handle.vdbe_root_x86().text_blake3()[0..16], 16)
        .expect("root hi64");
    assert_eq!(actual_root_hi64, lean_root_b3_hi64);

    let expected_callees = [
        (SYM_SQL_PARSE_TO_VDBE, "calleeSqlParseToVdbe"),
        (SYM_SQL_PAGER_BTREE_EXEC, "calleeSqlPagerBtree"),
        (SYM_SQL_WAL_ENGINE_EXEC, "calleeSqlWalEngine"),
    ];
    assert_eq!(built.linked_root.callees.len(), expected_callees.len());
    for (callee_sym, lean_def) in expected_callees {
        let (lean_off, lean_len, lean_frame, lean_b3_hi64) =
            parse_lean_callee_spec(&lean_src, lean_def);
        let actual = built
            .linked_root
            .callees
            .iter()
            .find(|c| c.name == callee_sym)
            .unwrap_or_else(|| panic!("missing linked callee `{callee_sym}`"));
        assert_eq!(actual.target_offset, lean_off);
        assert_eq!(actual.byte_len, lean_len);
        assert_eq!(actual.frame_bytes, lean_frame);
        let actual_hi64 =
            u64::from_str_radix(&actual.raw_text_blake3[0..16], 16).expect("callee hi64");
        assert_eq!(actual_hi64, lean_b3_hi64);
        let slice_b3 = blake3::hash(&root_bytes[lean_off..lean_off + lean_len])
            .to_hex()
            .to_string();
        assert_eq!(
            slice_b3, actual.raw_text_blake3,
            "linked callee `{callee_sym}` bytes in .npkg v3 MUST match pinned raw_text_blake3"
        );
    }

    let [kf, kb, kv, kw] = handle
        .superopt_leaves()
        .expect("all 4 superopt leaves must be present in .npkg v3");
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

    // Inspect structural report honestly distinguishes unreplayed inspect vs live CIC replay.
    let insp = inspect_container_bytes(&built.npkg_bytes).expect("inspect .npkg v3");
    assert_eq!(insp.container_kind, "npkg_v3");
    assert!(insp.proof_present);
    assert!(!insp.admitted);
    assert!(insp.proof_table_blake3.is_some());

    // 3. Explicit `.unpkg` container separation (`UNPK\x01\x00\x00\x00`, admitted=false, proof_present=false).
    let unpkg = build_sqlite_unpkg().expect("build explicit .unpkg");
    assert_eq!(&unpkg.unpkg_bytes[0..8], &UNPKG_MAGIC);
    assert!(!unpkg.manifest.admitted);
    assert!(!unpkg.manifest.proof_present);
    assert!(!unpkg.manifest.independent_kernel_verified);

    // Attempting to load `.unpkg` through `.npkg` v3 verifier MUST fail closed with E_UNPKG_NOT_NPKG!
    let unpkg_err = load_and_verify_npkg_v3_bytes(
        &unpkg.unpkg_bytes,
        &built.lms_pubkey,
        &built.lms_signature,
        &built.proof_bundle.base_checkpoint,
        None,
    )
    .expect_err(".unpkg must be rejected by .npkg v3 verifier");
    assert_eq!(unpkg_err.code(), E_UNPKG_NOT_NPKG);

    // Explicit dev `.unpkg` handle preserves wasm32 slice validation in Bun.
    let unpkg_handle =
        load_unverified_unpkg_bytes_dev_only(&unpkg.unpkg_bytes).expect("dev unpkg load");
    assert!(!unpkg_handle.admitted());
    assert!(!unpkg_handle.proof_present());
    let wasm_bytes = unpkg_handle
        .wasm32_module_bytes()
        .expect("fat .unpkg must include wasm32 slice");
    let decoded = validate_wasm_module_bytes(wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("wasm32 slice must pass WebAssembly 1.0 validator");
    assert_eq!(decoded.codes.len(), 3);

    if let Some(bun) = find_bun_bin() {
        let tmp = TestTempDir::new("wasm");
        let wasm_path = tmp.path().join("noble_sqlite.wasm");
        fs::write(&wasm_path, wasm_bytes).expect("write wasm");
        let js = r#"
import fs from "node:fs";
const bytes = fs.readFileSync(process.argv[1]);
if (!WebAssembly.validate(bytes)) throw new Error("WebAssembly.validate failed");
const { instance } = await WebAssembly.instantiate(bytes, {});
const { memory, sql_parse_to_vdbe, sql_pager_btree_exec, sql_wal_engine_exec } = instance.exports;
if (!memory || !sql_parse_to_vdbe || !sql_pager_btree_exec || !sql_wal_engine_exec) throw new Error("missing exports");
console.log("WASM32_UNPKG_E2E_OK");
"#;
        let out = Command::new(&bun)
            .arg("-e")
            .arg(js)
            .arg(&wasm_path)
            .output()
            .expect("invoke bun");
        assert!(out.status.success(), "bun failed: {}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).contains("WASM32_UNPKG_E2E_OK"));
    }

    println!(
        "NPKG_V3_REAL_PROOF_OK bytes={} symbols={} status={} admitted={} spec_verified={} ind_kernel={} replay_ms={} delta_decls={} delta_thms={} steps={}",
        built.npkg_bytes.len(),
        built.manifest.replayed_symbol_count,
        built.manifest.status,
        built.manifest.admitted,
        built.manifest.spec_verified,
        built.manifest.independent_kernel_verified,
        built.manifest.nostd_cic_replay_ms,
        built.manifest.total_delta_decls_checked,
        built.manifest.total_delta_theorems_checked,
        built.manifest.total_kernel_steps,
    );
}

#[test]
fn zero_c_vdbe_sql_workflow_from_npkg_v3_and_official_sqlite3_parity() {
    let tmp = TestTempDir::new("workflow_v3");
    let npkg_path = tmp.path().join("noble-sqlite.npkg");
    let db_path = tmp.path().join("items.db");

    let bundle = export_sqlite_v3_proof_bundle().expect("export Lean 4.35 NLD1 bundle");
    let signer = SqliteLmsSigner::sqlite_release_signer();
    let built = pack_sqlite_npkg_v3_to_file(&npkg_path, Some(bundle), &signer)
        .expect("pack .npkg v3 to disk");

    // Reload from disk strictly via live NoStdLeanKernel CIC replay + SP 800-208 LMS verify!
    let handle = load_and_verify_npkg_v3_file(&npkg_path).expect("replay .npkg v3 from disk");
    assert_eq!(handle.npkg_blake3(), built.manifest.npkg_blake3);
    assert!(!handle.spec_verified());
    assert!(!handle.admitted());
    assert!(handle.statement_bound());
    assert!(handle.statement_bound());
    assert!(!handle.independent_kernel_verified());

    // Zero-C-VDBE runner mapping ONLY the single linked `sql_vdbe_root_exec` binary!
    let runner = NpkgVfsRunner::from_verified_npkg_v3(&handle).expect("compile VFS root runner");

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
        .expect("execute full SQL workflow via single sql_vdbe_root_exec binary");

    assert!(!out.spec_verified);
    assert!(out.db_file_bytes >= 8192);
    assert!(out.wal_file_bytes > 32, "expected non-empty SQLite3 WAL file");
    assert!(wal_path_for(&db_path).exists());
    // Exactly 1 sql_vdbe_root_exec call per SQL statement (zero C VDBE loop)!
    assert_eq!(out.total_vdbe_root_calls, 17);
    assert_eq!(out.statements.len(), 17);
    assert_eq!(out.statements[11].rows, vec![vec![Some(333)]]);
    assert!(out.statements[12].rows.is_empty());
    assert_eq!(out.statements[13].rows, vec![vec![Some(-5000)]]);
    assert_eq!(
        out.statements[14].rows,
        vec![vec![Some(6), Some(1188), Some(-5000), Some(4200)]]
    );
    assert_eq!(
        out.statements[15].rows,
        vec![vec![Some(8), Some(-1158), Some(-12345), Some(9999)]]
    );
    assert_eq!(out.statements[16].integrity_status.as_deref(), Some("ok"));

    // Second invocation exercises `sql_vdbe_root_exec(ROOT_RECOVER_WAL)` on open + persistence!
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
    assert_eq!(out2.total_vdbe_root_calls, 4); // 1 ROOT_RECOVER_WAL + 3 ROOT_EXEC_SQL
    assert_eq!(out2.statements[1].rows, vec![vec![Some(5000)]]);
    assert_eq!(out2.statements[2].integrity_status.as_deref(), Some("ok"));

    // Official `sqlite3` 3.53.3 interop check!
    assert_eq!(run_sqlite3_query(&db_path, "PRAGMA integrity_check;"), "ok");
    assert_eq!(
        run_sqlite3_query(
            &db_path,
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;"
        ),
        "9|3842|-12345|9999"
    );
    assert_eq!(
        run_sqlite3_query(
            &db_path,
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -6000 AND 5000;"
        ),
        "7|6188|-5000|5000"
    );
    assert_eq!(
        run_sqlite3_query(&db_path, "SELECT id, val FROM items ORDER BY id;"),
        "-50|-5000\n1|100\n2|333\n10|1000\n42|4200\n100|9999\n200|-12345\n300|555\n500|5000"
    );

    // Fail-closed SQL negative controls directly from `sql_vdbe_root_exec`:
    let err_trail = runner
        .run_statements(
            &db_path,
            &["SELECT val FROM items WHERE id = 1; DROP TABLE items;"],
            NpkgRunOptions::default(),
        )
        .expect_err("trailing garbage must fail closed with -109");
    assert!(matches!(
        err_trail,
        NpkgSqliteError::SqlEngineError { nssa_rc: -109, .. }
    ));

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

    let err_rb = runner
        .run_statements(&db_path, &["ROLLBACK"], NpkgRunOptions::default())
        .expect_err("ROLLBACK outside tx must fail closed with -206");
    assert!(matches!(
        err_rb,
        NpkgSqliteError::SqlEngineError { nssa_rc: -206, .. }
    ));
}

#[test]
fn fail_closed_npkg_v3_tamper_wrong_statement_and_renamed_unpkg_rejected_before_rx() {
    let built = build_sqlite_npkg_v3().expect("build valid .npkg v3");
    let pkg = &built.npkg_bytes;
    let structural = verify_npkg_v3_structural_bytes(pkg).expect("valid v3 structure");

    // 1. 1-bit flip in ELF `.text` (`exec_text_off`)
    let exec_off = usize::try_from(structural.exec_text_off()).expect("exec_off");
    let mut tamper_text = pkg.clone();
    tamper_text[exec_off + 12] ^= 0x01;
    assert!(
        load_and_verify_npkg_v3_bytes(
            &tamper_text,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
            None,
        )
        .is_err(),
        "1-bit flip in ELF .text MUST fail closed before RX"
    );

    // 2. 1-bit flip in `NPTB` proof table header/entry
    let pt_off = usize::try_from(structural.proof_table_off()).expect("pt_off");
    let mut tamper_nptb = pkg.clone();
    tamper_nptb[pt_off + 24] ^= 0x01;
    assert!(
        load_and_verify_npkg_v3_bytes(
            &tamper_nptb,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
            None,
        )
        .is_err(),
        "1-bit flip in NPTB table MUST fail closed before RX"
    );

    // 3. 1-bit flip in embedded `NLD1` proof delta payload (past NPTB header + 5*256B entries)
    let nld1_payload_off = pt_off + 32 + 5 * 256 + 100;
    assert!(nld1_payload_off < pkg.len());
    let mut tamper_nld1 = pkg.clone();
    tamper_nld1[nld1_payload_off] ^= 0x01;
    assert!(
        load_and_verify_npkg_v3_bytes(
            &tamper_nld1,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
            None,
        )
        .is_err(),
        "1-bit flip in embedded NLD1 proof MUST fail closed before RX"
    );

    // 4. 1-bit flip in SP 800-208 LMS signature
    let mut bad_sig_bytes = built.lms_signature.to_bytes().to_vec();
    bad_sig_bytes[64] ^= 0x01;
    let bad_sig = LmsSignature::from_bytes(&bad_sig_bytes).expect("parse mutated LMS sig");
    assert!(
        load_and_verify_npkg_v3_bytes(
            pkg,
            &built.lms_pubkey,
            &bad_sig,
            &built.proof_bundle.base_checkpoint,
            None,
        )
        .is_err(),
        "1-bit flip in LMS signature MUST fail closed before RX"
    );

    // 5. Wrong expected consumer-owned `OptionBNoStdExprAst` statement
    let mut wrong_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> =
        consumer_expected_sqlite_v3_statements().expect("expected statements");
    wrong_stmts.insert(
        ("x86_64-avx512vl".to_string(), SYM_SQL_VDBE_ROOT_EXEC.to_string()),
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const(
                "NobleSqliteComposedNpkgV3Proof.ComposedVdbeRootCert".to_string(),
            ),
            vec![
                OptionBNoStdExprAst::NatVal("54516".to_string()), // wrong linked byte length!
                OptionBNoStdExprAst::NatVal("2416".to_string()),
                OptionBNoStdExprAst::NatVal("3808".to_string()),
                OptionBNoStdExprAst::NatVal("256".to_string()),
                OptionBNoStdExprAst::NatVal("6480".to_string()),
                OptionBNoStdExprAst::NatVal("16384".to_string()),
                OptionBNoStdExprAst::NatVal("1048576".to_string()),
                OptionBNoStdExprAst::NatVal("61".to_string()),
                OptionBNoStdExprAst::NatVal("63".to_string()),
                OptionBNoStdExprAst::NatVal("10704073688547594823".to_string()),
            ],
        ),
    );
    assert!(
        load_and_verify_npkg_v3_bytes(
            pkg,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
            Some(&wrong_stmts),
        )
        .is_err(),
        "wrong expected OptionBNoStdExprAst statement MUST fail closed before RX"
    );

    // 6. Renaming `.unpkg` -> `.npkg` on disk MUST fail closed with E_UNPKG_NOT_NPKG!
    let tmp = TestTempDir::new("renamed_unpkg");
    let unpkg = build_sqlite_unpkg().expect("build unpkg");
    let disguised_npkg = tmp.path().join("disguised.npkg");
    let untouched_db = tmp.path().join("untouched.db");
    fs::write(&disguised_npkg, &unpkg.unpkg_bytes).expect("write disguised.npkg");
    let rename_err = load_and_verify_npkg_v3_file(&disguised_npkg)
        .expect_err("renamed .unpkg -> .npkg MUST fail closed");
    assert_eq!(rename_err.code(), E_UNPKG_NOT_NPKG);

    let bin = env!("CARGO_BIN_EXE_noble-sqlite");
    let cli_res = Command::new(bin)
        .args(["run", "--npkg"])
        .arg(&disguised_npkg)
        .arg("--db")
        .arg(&untouched_db)
        .args(["--exec", "PRAGMA integrity_check;"])
        .output()
        .expect("invoke CLI on renamed .unpkg");
    assert!(!cli_res.status.success());
    assert!(String::from_utf8_lossy(&cli_res.stderr).contains(E_UNPKG_NOT_NPKG));
    assert!(!untouched_db.exists());
}

#[test]
fn cli_pack_pack_unpkg_inspect_and_run_end_to_end() {
    let tmp = TestTempDir::new("cli_v3");
    let npkg_no_proof = tmp.path().join("no_proof.npkg");
    let npkg_path = tmp.path().join("cli_test.npkg");
    let unpkg_path = tmp.path().join("cli_test.unpkg");
    let db_path = tmp.path().join("cli_test.db");
    let bin = env!("CARGO_BIN_EXE_noble-sqlite");

    // 1. `noble-sqlite pack --out ...` WITHOUT proof flags MUST fail closed with E_NPKG_PROOF_REQUIRED!
    let no_proof_out = Command::new(bin)
        .args(["pack", "--out"])
        .arg(&npkg_no_proof)
        .output()
        .expect("run pack without proof");
    assert!(!no_proof_out.status.success());
    assert!(String::from_utf8_lossy(&no_proof_out.stderr).contains(E_NPKG_PROOF_REQUIRED));
    assert!(!npkg_no_proof.exists());

    // 2. `noble-sqlite pack --out ... --export-lean --json` emits a REAL statement-replayed
    //    `.npkg` v3 (not `spec_verified`: the theorems are not bound to the bytes).
    let pack_out = Command::new(bin)
        .args(["pack", "--out"])
        .arg(&npkg_path)
        .args(["--export-lean", "--json"])
        .output()
        .expect("run noble-sqlite pack --export-lean");
    assert!(
        pack_out.status.success(),
        "pack failed: {}",
        String::from_utf8_lossy(&pack_out.stderr)
    );
    let pack_json: serde_json::Value =
        serde_json::from_slice(&pack_out.stdout).expect("valid pack JSON");
    assert_eq!(pack_json["admitted"], serde_json::Value::Bool(false));
    assert_eq!(pack_json["spec_verified"], serde_json::Value::Bool(false));
    assert_eq!(pack_json["statement_bound"], serde_json::Value::Bool(true));
    assert_eq!(pack_json["statement_bound"], serde_json::Value::Bool(true));
    assert_eq!(
        pack_json["independent_kernel_verified"],
        serde_json::Value::Bool(false)
    );
    assert_eq!(pack_json["status"], NPKG_REPLAYED_STATEMENT_ONLY_STATUS);

    // 3. `noble-sqlite pack-unpkg --out ... --json` emits explicit unverified `.unpkg`!
    let unpkg_out = Command::new(bin)
        .args(["pack-unpkg", "--out"])
        .arg(&unpkg_path)
        .arg("--json")
        .output()
        .expect("run noble-sqlite pack-unpkg");
    assert!(unpkg_out.status.success());
    let unpkg_json: serde_json::Value =
        serde_json::from_slice(&unpkg_out.stdout).expect("valid pack-unpkg JSON");
    assert_eq!(unpkg_json["admitted"], serde_json::Value::Bool(false));
    assert_eq!(unpkg_json["proof_present"], serde_json::Value::Bool(false));

    // 4. `noble-sqlite inspect --npkg <PATH.npkg> --json`
    let insp_out = Command::new(bin)
        .args(["inspect", "--npkg"])
        .arg(&npkg_path)
        .arg("--json")
        .output()
        .expect("run noble-sqlite inspect");
    assert!(insp_out.status.success());
    let insp_json: serde_json::Value =
        serde_json::from_slice(&insp_out.stdout).expect("valid inspect JSON");
    assert_eq!(insp_json["container_kind"], "npkg_v3");
    assert_eq!(insp_json["proof_present"], serde_json::Value::Bool(true));

    // 5. `noble-sqlite run --npkg <PATH.npkg> --db <PATH.db> --exec "<SQL>" --wal --json`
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
    assert_eq!(run_json["spec_verified"], serde_json::Value::Bool(false));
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
fn ca_store_4layer_pinned_lookup_early_cutoff_hotswap_and_explorer_export() {
    let repo = default_repo_root().expect("repo root");
    let tmp = TestTempDir::new("ca_store");
    let store_dir = tmp.path().join("ca_store_root");
    let mirror_dir = tmp.path().join("explorer_mirror");

    let built = build_sqlite_npkg_v3().expect("build verified .npkg v3");
    let handle = load_and_verify_npkg_v3_bytes(
        &built.npkg_bytes,
        &built.lms_pubkey,
        &built.lms_signature,
        &built.proof_bundle.base_checkpoint,
        None,
    )
    .expect("verify built .npkg v3");

    let mut store = SqliteCaStore::open(&store_dir).expect("open CA store");
    let root_src = fs::read_to_string(repo.join(NSSA_VDBE_ROOT_REL_PATH)).expect("read root nssa");
    let wal_src = fs::read_to_string(repo.join(NSSA_WAL_REL_PATH)).expect("read wal nssa");

    // 1. Publish proved SQLite `.npkg` v3 keyed by 4-layer `(spec_id, contract_id, abi_id, artifact_blake3)`.
    let root_meta = CaPublishMetadata {
        program_id: "sqlite-vdbe-root-v3".to_string(),
        export_name: SYM_SQL_VDBE_ROOT_EXEC.to_string(),
        kernel_file: NSSA_VDBE_ROOT_REL_PATH.to_string(),
        canonical_ssa_blake3: built.linked_root.canonical_ssa_blake3.clone(),
        raw_source_blake3: blake3::hash(root_src.as_bytes()).to_hex().to_string(),
        stack_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
        step_bound: 64_000,
        measured_latency_ns: 1_500,
    };
    let published = store
        .publish_verified_npkg_v3(&built.npkg_bytes, &handle, &root_meta)
        .expect("publish verified .npkg v3 to 4-layer CA store");
    assert_eq!(published.generation, 1);
    assert!(!published.spec_verified);
    assert!(!published.independent_kernel_verified);

    // 2. Pinned `(spec_id, contract_id, abi_id)` lookup + live CIC re-verification admission!
    let pinned_key = FourLayerSlotKey::parse_hex(
        &published.spec_id,
        &published.contract_id,
        &published.abi_id,
    )
    .expect("parse pinned 4-layer key");
    let (resolved_entry, resolved_handle) = store
        .resolve_pinned_and_verify(
            &pinned_key,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
            None,
        )
        .expect("pinned 4-layer lookup + live CIC verification must pass");
    assert_eq!(resolved_entry.artifact_blake3, built.manifest.npkg_blake3);
    assert!(!resolved_handle.spec_verified());
    assert!(!resolved_handle.admitted());
    assert!(resolved_handle.statement_bound());
    assert!(!resolved_handle.independent_kernel_verified());

    // 3. Early-cutoff cache hit: alpha-rename a local variable in `sql_wal_engine.nssa`!
    //    `rawSourceBlake3` changes, `compute_alpha_canonical_ssa_blake3` stays IDENTICAL ->
    //    CA store returns EarlyCutoffCacheHit without recompiling or re-proving!
    let wal_renamed =
        alpha_rename_nssa_ident(&wal_src, "%c0", "%alpha_zero_renamed").expect("alpha rename");
    assert_ne!(
        blake3::hash(wal_src.as_bytes()).as_bytes(),
        blake3::hash(wal_renamed.as_bytes()).as_bytes()
    );

    // First call compiles & publishes under the canonical alpha-ID derived slot.
    let mut build_invocations = 0u32;
    let derive_wal_slot_ids = |alpha_canon: &str| {
        let _ = alpha_canon;
        (
            published.spec_id.clone(),
            published.contract_id.clone(),
            published.abi_id.clone(),
        )
    };
    let mut cutoff_store = SqliteCaStore::open(&tmp.path().join("cutoff_store")).expect("open");
    let first = cutoff_store
        .resolve_or_build_with_early_cutoff(&wal_src, derive_wal_slot_ids, |alpha| {
            build_invocations += 1;
            let meta = CaPublishMetadata {
                program_id: "sqlite-wal-callee-v3".to_string(),
                export_name: "sql_wal_engine_exec".to_string(),
                kernel_file: NSSA_WAL_REL_PATH.to_string(),
                canonical_ssa_blake3: alpha.to_string(),
                raw_source_blake3: blake3::hash(wal_src.as_bytes()).to_hex().to_string(),
                stack_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
                step_bound: 8_192,
                measured_latency_ns: 900,
            };
            Ok((built.npkg_bytes.clone(), handle.clone(), meta))
        })
        .expect("initial compile+admit");
    assert_eq!(build_invocations, 1);
    assert!(matches!(
        first,
        CaResolutionOutcome::CompiledAndAdmitted {
            recompiled: true,
            reproved: true,
            ..
        }
    ));

    let second = cutoff_store
        .resolve_or_build_with_early_cutoff(&wal_renamed, derive_wal_slot_ids, |_alpha| {
            build_invocations += 1;
            panic!("early-cutoff cache hit MUST NOT recompile or re-prove!");
        })
        .expect("early-cutoff cache hit on alpha-renamed callee");
    assert_eq!(build_invocations, 1);
    assert!(matches!(
        second,
        CaResolutionOutcome::EarlyCutoffCacheHit {
            recompiled: false,
            reproved: false,
            ..
        }
    ));

    // 4. Verified hot-swap: upgrade slot to faster verified candidate (`850 ns < 1500 ns`,
    //    same `(spec_id, contract_id, abi_id)`, same/tighter stack bound)!
    let swap_receipt = store
        .hot_swap_verified_candidate(&HotSwapCandidateRequest {
            pinned_spec_id: &published.spec_id,
            pinned_contract_id: &published.contract_id,
            pinned_abi_id: &published.abi_id,
            candidate_npkg_bytes: &built.npkg_bytes,
            lms_pubkey: &built.lms_pubkey,
            lms_signature: &built.lms_signature,
            base_checkpoint: &built.proof_bundle.base_checkpoint,
            expected_statements: None,
            candidate_stack_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
            candidate_latency_ns: 850,
        })
        .expect("verified faster hot-swap must succeed");
    assert_eq!(swap_receipt.generation, 2);
    assert_eq!(swap_receipt.new_latency_ns, 850);
    assert!(!swap_receipt.spec_verified);
    assert!(!swap_receipt.independent_kernel_verified);

    // Fail-closed hot-swap negative controls:
    // a) Spoofed `spec_id` -> E_CA_STORE_SPEC_ID_MISMATCH (or E_CA_STORE_NOT_FOUND on unknown key)
    let spoof_spec_err = store
        .hot_swap_verified_candidate(&HotSwapCandidateRequest {
            pinned_spec_id: &"aa".repeat(32),
            pinned_contract_id: &published.contract_id,
            pinned_abi_id: &published.abi_id,
            candidate_npkg_bytes: &built.npkg_bytes,
            lms_pubkey: &built.lms_pubkey,
            lms_signature: &built.lms_signature,
            base_checkpoint: &built.proof_bundle.base_checkpoint,
            expected_statements: None,
            candidate_stack_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
            candidate_latency_ns: 500,
        })
        .expect_err("spoofed spec_id must fail closed");
    assert!(
        spoof_spec_err.code() == E_CA_STORE_SPEC_ID_MISMATCH
            || spoof_spec_err.code() == "E_CA_STORE_NOT_FOUND"
    );

    // b) Widened stack bound -> E_CA_STORE_STACK_WIDENED
    let wide_stack_err = store
        .hot_swap_verified_candidate(&HotSwapCandidateRequest {
            pinned_spec_id: &published.spec_id,
            pinned_contract_id: &published.contract_id,
            pinned_abi_id: &published.abi_id,
            candidate_npkg_bytes: &built.npkg_bytes,
            lms_pubkey: &built.lms_pubkey,
            lms_signature: &built.lms_signature,
            base_checkpoint: &built.proof_bundle.base_checkpoint,
            expected_statements: None,
            candidate_stack_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES + 16,
            candidate_latency_ns: 500,
        })
        .expect_err("widened stack bound must fail closed");
    assert_eq!(wide_stack_err.code(), E_CA_STORE_STACK_WIDENED);

    // c) 1-bit tampered candidate bytes -> fail closed BEFORE touching store!
    let mut bad_cand = built.npkg_bytes.clone();
    bad_cand[4096] ^= 0x01;
    let tamper_err = store
        .hot_swap_verified_candidate(&HotSwapCandidateRequest {
            pinned_spec_id: &published.spec_id,
            pinned_contract_id: &published.contract_id,
            pinned_abi_id: &published.abi_id,
            candidate_npkg_bytes: &bad_cand,
            lms_pubkey: &built.lms_pubkey,
            lms_signature: &built.lms_signature,
            base_checkpoint: &built.proof_bundle.base_checkpoint,
            expected_statements: None,
            candidate_stack_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
            candidate_latency_ns: 400,
        })
        .expect_err("1-bit tampered hot-swap candidate must fail closed");
    assert_eq!(tamper_err.code(), "E_NPKG_SQLITE_VERIFY");

    // 5. Export `noble-content-store/v1` `store/index.json` compatible with `/explorer/`!
    let exported = store
        .export_noble_content_store_v1(&mirror_dir)
        .expect("export noble-content-store/v1 static mirror");
    assert_eq!(exported.schema, NOBLE_CONTENT_STORE_SCHEMA_V1);
    assert_eq!(exported.item_count, 1);
    let idx_val: serde_json::Value =
        serde_json::from_slice(&fs::read(&exported.index_path).expect("read index.json"))
            .expect("parse store/index.json");
    assert_eq!(idx_val["schema"], NOBLE_CONTENT_STORE_SCHEMA_V1);
    assert_eq!(idx_val["count"], 1);
    assert_eq!(idx_val["items"][0]["spec_id"], published.spec_id);
    assert_eq!(idx_val["items"][0]["contract_id"], published.contract_id);
    assert_eq!(idx_val["items"][0]["abi_id"], published.abi_id);
    assert_eq!(
        idx_val["items"][0]["artifact_blake3"],
        published.artifact_blake3
    );
    assert_eq!(idx_val["items"][0]["spec_verified"], serde_json::Value::Bool(false));
    assert_eq!(
        idx_val["items"][0]["independent_kernel_verified"],
        serde_json::Value::Bool(false)
    );
    assert_eq!(idx_val["items"][0]["generation"], 2);
    assert!(mirror_dir
        .join("store/objects")
        .join(format!("{}.json", published.artifact_blake3))
        .is_file());
    assert!(mirror_dir
        .join("store")
        .join(&published.artifact_blake3)
        .is_file());

    // 6. Corrupting an on-disk CA blob MUST fail closed with E_CA_STORE_TAMPERED_BLOB on export!
    let blob_disk = store_dir
        .join("blobs")
        .join(format!("{}.npkg", published.artifact_blake3));
    let mut disk_bytes = fs::read(&blob_disk).expect("read blob");
    disk_bytes[64] ^= 0x80;
    fs::write(&blob_disk, &disk_bytes).expect("corrupt blob on disk");
    let corrupt_dir = tmp.path().join("corrupt_mirror");
    let corrupt_err = store
        .export_noble_content_store_v1(&corrupt_dir)
        .expect_err("corrupted on-disk CA blob must fail export");
    assert_eq!(corrupt_err.code(), E_CA_STORE_TAMPERED_BLOB);
    assert!(!corrupt_dir.join("store/index.json").exists());

    println!(
        "CA_STORE_4LAYER_OK spec_id={} contract_id={} abi_id={} artifact_blake3={} hot_swap_gen={} index_blake3={}",
        published.spec_id,
        published.contract_id,
        published.abi_id,
        published.artifact_blake3,
        swap_receipt.generation,
        exported.index_blake3,
    );
}
