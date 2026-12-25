#![forbid(unsafe_code)]
//! Comprehensive integration tests and fail-closed negative controls for `noble-tools`.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{json, Value};

use noble_tools::crypto_so::{
    blake3_hex, build_lib_noble_crypto, extract_lean_chunks_from_source, run_verify_and_smoke,
    verify_so_matches_lean_proofs, BuildCryptoOptions,
};
use noble_tools::evidence_transport::{
    assert_authenticated_unreplayed_verdict, assert_option_b_statement_replayed_verdict,
    assert_statement_checked_unadmitted_verdict, assert_transport_only_install_verdict,
    build_boundary_package_envelope_v2, build_spec_pins_manifest,
    compute_symbol_receipt_bundle_digest, compute_v2_receipt_digest, load_transport_evidence,
    validate_symbol_receipt_evidence, ExpectedVerdict, OptionalBoundaryEvidence,
    AUTHENTICATED_UNREPLAYED_STATUS, STATEMENT_CHECKED_UNADMITTED_STATUS,
};
use noble_tools::json_lower::{
    lower_core_to_noble_ssa, run_ci_regression_check as run_json_ci_check,
    CANONICAL_JSON_NCORE_SOURCE,
};
use noble_tools::linkset::{
    authorize_now, check_locked, compute_linkset_blake3, compute_repr_id, domain_hash_json,
    domain_hash_str, solve_linkset,
};
use noble_tools::lms_signer::TestLmsSigner;
use noble_tools::mcp_server::{
    run_mcp_self_test, NobleMcpServer, MAX_MCP_LINE_BYTES,
};
use noble_tools::wasm_uleb_check::{
    build_standalone_wasm_module, decode_wasm_body_bytes, emit_wasm_body_bytes,
    run_ci_regression_check as run_wasm_ci_check, validate_wasm_t2, SsaExpr, WasmFuncSpec,
    WasmImport,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf()
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!("{prefix}-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

// ============================================================================
// 1. wasm-uleb-check tests + negative controls
// ============================================================================

#[test]
fn wasm_uleb_check_rejects_5th_byte_overflow_and_accepts_canonical() {
    let report = run_wasm_ci_check().expect("wasm CI check passes");
    assert_eq!(report["passed"], true);
    assert_eq!(report["overflow_rejected_code"], "E_WASM_BAD_OPCODE");

    // 5th-byte ULEB128 overflow: 20 80 80 80 80 10 0b
    let overflow = [0x20u8, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0b];
    let dec = decode_wasm_body_bytes(&overflow);
    assert!(!dec.ok);
    assert_eq!(
        dec.diagnostic.as_ref().map(|d| d.code.as_str()),
        Some("E_WASM_BAD_OPCODE")
    );

    // Trailing bytes after 0x0b
    let trailing = decode_wasm_body_bytes(&[0x20, 0x00, 0x0b, 0x00]);
    assert!(!trailing.ok);
    assert_eq!(
        trailing.diagnostic.as_ref().map(|d| d.code.as_str()),
        Some("E_WASM_BAD_OPCODE")
    );

    // Missing terminating 0x0b
    let no_end = decode_wasm_body_bytes(&[0x20, 0x00]);
    assert!(!no_end.ok);

    // Unauthorized import rejected fail-closed
    let expr = SsaExpr::Add {
        a: Box::new(SsaExpr::Var { index: 0 }),
        b: Box::new(SsaExpr::Const32 { value: 7 }),
    };
    let body = emit_wasm_body_bytes(&expr);
    let ok_val = validate_wasm_t2(&[], &body, &expr, &[]);
    assert!(ok_val.ok);

    let bad_imp = validate_wasm_t2(
        &[WasmImport {
            r#mod: "env".to_string(),
            field: "evil".to_string(),
            kind: "func".to_string(),
        }],
        &body,
        &expr,
        &[],
    );
    assert!(!bad_imp.ok);
    assert_eq!(
        bad_imp.diagnostic.as_ref().map(|d| d.code.as_str()),
        Some("E_WASM_UNAUTHORIZED_IMPORT")
    );

    // Stack underflow rejected fail-closed
    let underflow = validate_wasm_t2(&[], &[0x6a, 0x0b], &expr, &[]);
    assert!(!underflow.ok);
    assert_eq!(
        underflow.diagnostic.as_ref().map(|d| d.code.as_str()),
        Some("E_WASM_STACK_UNDERFLOW")
    );

    // Standalone WASM module header check
    let wasm = build_standalone_wasm_module(&[WasmFuncSpec {
        name: "add7",
        arity: 1,
        body_bytes: &body,
    }]);
    assert_eq!(&wasm[0..8], b"\x00asm\x01\x00\x00\x00");
}

// ============================================================================
// 2. json-lower tests + strict AST mutation negative controls
// ============================================================================

#[test]
fn json_lower_canonical_alpha_invariance_and_mutation_fail_closed() {
    let report = run_json_ci_check().expect("json CI check passes");
    assert_eq!(report["passed"], true);

    let canon = lower_core_to_noble_ssa(CANONICAL_JSON_NCORE_SOURCE).expect("canonical lowers");
    assert_eq!(canon.ssa_module["schema"], "noble-ssa/v1");

    // Alpha-renaming locals/params must yield identical hashes!
    let renamed = CANONICAL_JSON_NCORE_SOURCE
        .replace("ptr: u32, len: u32", "buf_ptr: u32, buf_len: u32")
        .replace("if len == 0", "if buf_len == 0")
        .replace("if len == 1", "if buf_len == 1")
        .replace("idx < len", "idx < buf_len")
        .replace("idx >= len", "idx >= buf_len")
        .replace("load_u8(ptr,", "load_u8(buf_ptr,");
    let renamed_res = lower_core_to_noble_ssa(&renamed).expect("alpha-renamed lowers");
    assert_eq!(canon.core_blake3, renamed_res.core_blake3);
    assert_eq!(canon.ssa_blake3, renamed_res.ssa_blake3);

    // Mutation `if len == 0` -> `if len == 1` MUST fail closed
    let mutated = CANONICAL_JSON_NCORE_SOURCE.replacen("if len == 0 {", "if len == 1 {", 1);
    let err = lower_core_to_noble_ssa(&mutated).expect_err("mutation must fail closed");
    assert!(
        err.contains("E_JSON_UNSUPPORTED_SOURCE_MUTATION"),
        "unexpected error: {err}"
    );

    // Malformed syntax fails closed
    assert!(lower_core_to_noble_ssa("fn broken( {").is_err());
}

// ============================================================================
// 3. linkset solver + check_locked + authorize_now + negative controls
// ============================================================================

#[test]
fn linkset_solver_and_fail_closed_controls() {
    let make_spec = |n: &str| domain_hash_json("noble-spec/v1", &json!({ "name": n })).expect("h");
    let make_abi = |n: &str| domain_hash_json("noble-abi/v1", &json!({ "name": n })).expect("h");
    let make_impl = |n: &str| domain_hash_str("noble-impl-cert/v1", n).expect("h");

    let root_spec = make_spec("root_s");
    let leaf_spec = make_spec("leaf_s");
    let root_abi = make_abi("root_a");
    let leaf_abi = make_abi("leaf_a");
    let (repr_a, spec_a) = compute_repr_id(&json!({
        "layout": { "kind": "dense", "stride": 8 },
        "abstraction_relation": "dense_v1",
        "dict_op_spec_ids": { "hash": make_spec("fnv1a") },
    }))
    .expect("repr_a");
    let (repr_b, spec_b) = compute_repr_id(&json!({
        "layout": { "kind": "dense", "stride": 8 },
        "abstraction_relation": "dense_v1",
        "dict_op_spec_ids": { "hash": make_spec("siphash") },
    }))
    .expect("repr_b");
    assert_ne!(repr_a, repr_b);

    let registry = json!({
        "abis": [
            {
                "abi_id": root_abi,
                "contract_id": root_abi,
                "spec_id": root_spec,
                "target_fabric": "x86_64",
                "max_stack_bytes": 256,
                "clobbers": ["rax"],
                "caps": ["io"]
            },
            {
                "abi_id": leaf_abi,
                "contract_id": leaf_abi,
                "spec_id": leaf_spec,
                "target_fabric": "x86_64",
                "max_stack_bytes": 64,
                "clobbers": ["rax"],
                "step_grade": 50,
                "caps": ["io"],
                "oom_success_region": 8
            }
        ],
        "impls": [
            {
                "impl_id": make_impl("root_ok"),
                "abi_id": root_abi,
                "contract_id": root_abi,
                "spec_id": root_spec,
                "target_fabric": "x86_64",
                "tier": "T1_NATIVE_BYTES",
                "isa_required": ["avx2"],
                "checker_id": "lean4.35+nanoda",
                "max_stack_bytes": 256,
                "frame_live_bytes": 32,
                "clobbers": ["rax"],
                "caps": ["io"],
                "rx_bytes": 200,
                "rx_page_ids": ["p0"],
                "arena_bytes": 64,
                "callee_assumptions": [{
                    "site_id": "0",
                    "assumed_abi_id": leaf_abi,
                    "state_token": "tok0",
                    "call_overhead_bytes": 8
                }]
            },
            {
                "impl_id": make_impl("leaf_ok"),
                "abi_id": leaf_abi,
                "contract_id": leaf_abi,
                "spec_id": leaf_spec,
                "target_fabric": "x86_64",
                "tier": "T1_NATIVE_BYTES",
                "isa_required": ["avx2"],
                "checker_id": "lean4.35+nanoda",
                "max_stack_bytes": 48,
                "frame_live_bytes": 48,
                "clobbers": ["rax"],
                "step_grade": 30,
                "caps": ["io"],
                "oom_success_region": 16,
                "repr_id": repr_a,
                "repr_spec": spec_a,
                "rx_bytes": 120,
                "rx_page_ids": ["p0"],
                "arena_bytes": 32,
                "callee_assumptions": []
            }
        ]
    });

    let profile = json!({ "fabric": "x86_64", "isa_features": ["avx2"] });
    let policy = json!({ "allowed_tiers": ["T1_NATIVE_BYTES"], "rx_page_budget": 4, "heap_budget": 1024, "max_instances": 8 });

    let solved = solve_linkset(&root_abi, &registry, &profile, &policy);
    assert_eq!(solved["ok"], true, "solve failed: {solved}");
    assert_eq!(solved["authorize_now"]["structural_policy_ok"], true);
    assert_eq!(solved["authorize_now"]["admitted"], false);

    // Negative control: cross-fabric mismatch
    let mut bad_fab = solved["manifest"].clone();
    bad_fab["nodes"][0]["target_fabric"] = json!("wasm32");
    let (h, _) = compute_linkset_blake3(&bad_fab).expect("hash");
    bad_fab["linkset_blake3"] = json!(h);
    let chk = check_locked(&bad_fab);
    assert_eq!(chk["ok"], false);
    assert_eq!(chk["code"], "E_LINKSET_CROSS_FABRIC_CALL");

    // Negative control: linkset_blake3 tamper
    let mut bad_hash = solved["manifest"].clone();
    bad_hash["linkset_blake3"] = json!("0".repeat(64));
    let chk_h = check_locked(&bad_hash);
    assert_eq!(chk_h["ok"], false);
    assert_eq!(chk_h["code"], "E_LINKSET_HASH_MISMATCH");

    // Negative control: repr_id mismatch against repr_descriptor
    let mut bad_repr = solved["manifest"].clone();
    for n in bad_repr["nodes"].as_array_mut().expect("nodes") {
        if n.get("repr_descriptor").is_some() {
            n["repr_descriptor"] = spec_b.clone();
        }
    }
    let (h_r, _) = compute_linkset_blake3(&bad_repr).expect("hash");
    bad_repr["linkset_blake3"] = json!(h_r);
    let chk_r = check_locked(&bad_repr);
    assert_eq!(chk_r["ok"], false);
    assert_eq!(chk_r["code"], "E_LINKSET_REPR_HASH_MISMATCH");

    // Negative control: revoked cert in authorize_now
    let rev_auth = authorize_now(
        &solved["manifest"],
        &json!({
            "allowed_tiers": ["T1_NATIVE_BYTES"],
            "revoked_impls": [make_impl("leaf_ok")],
        }),
        Some(&profile),
    );
    assert_eq!(rev_auth["ok"], false);
    assert_eq!(rev_auth["code"], "E_LINKSET_REVOKED_CERT");
}

// ============================================================================
// 4. mcp-server tests (stdio + confinement + symlink + oversized line)
// ============================================================================

#[test]
fn mcp_server_self_test_and_stdio_confinement() {
    let root = repo_root();
    let report = run_mcp_self_test(&root).expect("mcp self-test passes");
    assert_eq!(report["schema"], "noble-mcp-test-report/v1");
    assert_eq!(report["passed"], true);
    assert!(
        report["assertions_passed"].as_u64().unwrap_or(0) >= 101,
        "expected >= 101 assertions, got {report}"
    );
    assert_eq!(report["skills_verified"], 4);

    // Symlinked skills/ root dir rejected fail-closed
    let tmp = TempDirGuard::new("noble-mcp-symskills");
    std::os::unix::fs::symlink(root.join("skills"), tmp.path().join("skills")).expect("symlink");
    let sym_server = NobleMcpServer::new(tmp.path()).expect("sym server");
    let sym_resp = sym_server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 28,
            "method": "tools/call",
            "params": { "name": "noble_skill_get", "arguments": { "name": "noble-boundary-audit" } }
        }))
        .expect("resp");
    assert_eq!(sym_resp["error"]["code"], -32602);
    assert_eq!(sym_resp["error"]["data"]["error_code"], "E_MCP_SYMLINK_ESCAPE");

    // Live stdio subprocess test (initialize, oversized line rejection + recovery ping)
    let bin = env!("CARGO_BIN_EXE_noble-tools");
    let mut child = Command::new(bin)
        .arg("mcp-server")
        .current_dir(&root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn noble-tools mcp-server");

    {
        let mut stdin = child.stdin.take().expect("stdin");
        let stdout = child.stdout.take().expect("stdout");
        let mut reader = BufReader::new(stdout);

        writeln!(
            stdin,
            "{}",
            json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} })
        )
        .expect("write init");
        stdin.flush().expect("flush");
        let mut line = String::new();
        reader.read_line(&mut line).expect("read init");
        let init_val: Value = serde_json::from_str(&line).expect("parse init");
        assert_eq!(init_val["result"]["serverInfo"]["name"], "noble-mcp");

        // Oversized line (> 1 MiB) rejected with E_MCP_LINE_TOO_LARGE, followed by clean recovery!
        let oversized = format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"ping\",\"params\":{{\"pad\":\"{}\"}}}}",
            "A".repeat(MAX_MCP_LINE_BYTES + 256)
        );
        writeln!(stdin, "{oversized}").expect("write oversized");
        writeln!(
            stdin,
            "{}",
            json!({ "jsonrpc": "2.0", "id": 3, "method": "ping" })
        )
        .expect("write recovery ping");
        stdin.flush().expect("flush");

        line.clear();
        reader.read_line(&mut line).expect("read oversized err");
        let err_val: Value = serde_json::from_str(&line).expect("parse err");
        assert_eq!(err_val["error"]["code"], -32600);
        assert_eq!(err_val["error"]["data"]["error_code"], "E_MCP_LINE_TOO_LARGE");

        line.clear();
        reader.read_line(&mut line).expect("read recovery");
        let rec_val: Value = serde_json::from_str(&line).expect("parse rec");
        assert_eq!(rec_val["id"], 3);
        assert!(rec_val.get("error").is_none());
    }
    let status = child.wait().expect("wait");
    assert!(status.success());
}

// ============================================================================
// 5. crypto-so + evidence-transport + release-bundle tests (ported from prepare-bundle-artifacts.test.mjs)
// ============================================================================

#[test]
fn crypto_so_build_coverage_and_parser_negative_controls() {
    let root = repo_root();
    let tmp = TempDirGuard::new("noble-coverage");

    let built = build_lib_noble_crypto(
        &root,
        tmp.path(),
        &BuildCryptoOptions {
            emit_npkg: false,
            ..BuildCryptoOptions::default()
        },
    )
    .expect("build libnoble_crypto.so");
    let spans = verify_so_matches_lean_proofs(&root, &built.elf, &built.manifest)
        .expect("verify matches lean");
    assert_eq!(spans["matched_symbols"], 14);
    assert_eq!(spans["matched_rx_bytes"], built.text_bytes.len() as u64);
    assert_eq!(built.manifest["uncovered_rx_bytes"], 0);
    assert_eq!(built.manifest["semantic_admission"], false);
    assert_eq!(built.manifest["verification_tier"], "AUTHENTICATED_BYTES");
    assert!(built.manifest.get("unverified_rx_bytes").is_none());
    assert!(spans.get("verified_symbols").is_none());

    // Parser negative controls
    assert!(extract_lean_chunks_from_source(
        "def bad : List (List UInt8) := [[0x100]]",
        "bad",
        "test"
    )
    .is_err());
    assert!(extract_lean_chunks_from_source(
        "def bad2 : List (List UInt8) := [[0x53, foo]]",
        "bad2",
        "test"
    )
    .is_err());

    // --blake3-file CLI parity & missing-file failure
    let bin = env!("CARGO_BIN_EXE_noble-tools");
    let out = Command::new(bin)
        .args(["release-bundle", "--blake3-file"])
        .arg(&built.so_path)
        .output()
        .expect("blake3-file");
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        built.manifest["so_blake3"].as_str().expect("so_blake3")
    );

    let miss = Command::new(bin)
        .args(["release-bundle", "--blake3-file"])
        .arg(tmp.path().join("does-not-exist.bin"))
        .output()
        .expect("missing file");
    assert!(!miss.status.success());
}

fn make_evidence_fixture(two_symbols: bool) -> (TempDirGuard, PathBuf, Value, Value) {
    let hex_a = "a".repeat(64);
    let hex_b = "b".repeat(64);
    let hex_c = "c".repeat(64);

    let tmp = TempDirGuard::new("noble-evidence-test");
    let exports_dir = tmp.path().join("exports");
    fs::create_dir_all(&exports_dir).expect("mkdir exports");

    let mut symbols = vec![json!({
        "name": "noble_alpha",
        "vaddr": 0x1000,
        "size_bytes": 4,
        "artifact_blake3": hex_a,
        "nssa_blake3": blake3_hex(b"@pre true\n"),
        "stack_bound_bytes": 8,
    })];
    if two_symbols {
        symbols.push(json!({
            "name": "noble_beta",
            "vaddr": 0x1004,
            "size_bytes": 3,
            "artifact_blake3": hex_b,
            "nssa_blake3": hex_c,
            "stack_bound_bytes": 8,
        }));
    }
    let manifest = json!({
        "spec_id": "7".repeat(64),
        "abi_id": hex_a,
        "contract_id": hex_b,
        "so_blake3": hex_c,
        "text_vaddr": 0x1000,
        "text_blake3": hex_b,
        "max_stack_bound_bytes": 8,
        "symbols": symbols,
    });

    let ndjson = format!(
        "{}\n{}\n{}\n{}\n",
        json!({ "in": 1, "str": { "pre": 0, "str": "Demo" } }),
        json!({ "in": 2, "str": { "pre": 1, "str": "Thm" } }),
        json!({ "ie": 1, "const": { "name": 2, "us": [] } }),
        json!({ "thm": { "name": 2, "type": 1 } }),
    );
    fs::write(exports_dir.join("noble_alpha.ndjson"), ndjson.as_bytes()).expect("write ndjson");
    let export_b3 = blake3_hex(ndjson.as_bytes());
    let claim_id = "d".repeat(64);
    let mut receipt = json!({
        "schema": "noble-pcc-release-receipt/v2",
        "subject_kind": "store_world",
        "trust_model": "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid",
        "verification_depth": "compilation_verified",
        "statement_authority": "consumer_generated",
        "artifact_blake3": hex_a,
        "claim_id": claim_id,
        "source_closure_blake3": "e".repeat(64),
        "base_closure_blake3": "f".repeat(64),
        "export_blake3": export_b3,
        "lean_binary_sha256": "1".repeat(64),
        "libleanshared_sha256": "2".repeat(64),
        "leanexport_sha256": "3".repeat(64),
        "nanoda_sha256": "4".repeat(64),
        "nanoda_stack_size_bytes": 8388608,
        "con_ron_sha256": "5".repeat(64),
        "con_ron_declarations_checked": 1,
        "leanchecker_paranoid_sha256": "6".repeat(64),
        "axioms": ["propext", "Quot.sound"],
    });
    let r_hash = compute_v2_receipt_digest(&receipt).expect("receipt digest");
    receipt["receipt_blake3"] = json!(r_hash);

    let mut bundle = json!({
        "schema": "noble-symbol-receipt-bundle/v1",
        "spec_id": "7".repeat(64),
        "contract_id": manifest["contract_id"],
        "abi_id": manifest["abi_id"],
        "so_blake3": manifest["so_blake3"],
        "bundle_blake3": "",
        "signature_kind": "lms_shake_m32_h5_cnsa2",
        "lms_signature_hex": "00".repeat(64),
        "symbols": [{
            "symbol_name": "noble_alpha",
            "spec_id": "7".repeat(64),
            "abi_id": manifest["abi_id"],
            "artifact_blake3": hex_a,
            "stmt_blake3": hex_c,
            "claim_id": claim_id,
            "independent_kernel_verified": true,
            "release_receipt_blake3": r_hash,
            "release_receipt": receipt,
            "lms_receipt_signature_hex": null,
            "option_b_export": {
                "ndjson_path": "noble_alpha.ndjson",
                "target_theorem": "Demo.Thm",
                "artifact_def": "noble_alpha_chunks",
                "artifact_chunked": false,
                "candidate_ssa_blake3": hex_b,
            },
        }],
    });
    let b_hash = compute_symbol_receipt_bundle_digest(&bundle).expect("bundle digest");
    bundle["bundle_blake3"] = json!(b_hash);

    (tmp, exports_dir, manifest, bundle)
}

#[test]
fn evidence_transport_positive_and_all_fail_closed_controls() {
    let hex_a = "a".repeat(64);
    let hex_b = "b".repeat(64);
    let hex_c = "c".repeat(64);

    // 1. Byte pins with witness=none carry no spec assertion
    let (_t1, _e1, manifest1, _b1) = make_evidence_fixture(false);
    let pins = build_spec_pins_manifest(&manifest1, None, "none").expect("pins");
    assert_eq!(pins["witness"], "none");
    assert!(pins["symbol_receipts_blake3"].is_null());
    assert!(pins["symbols"]["noble_alpha"]["spec_id"].is_null());
    assert!(build_spec_pins_manifest(&manifest1, None, "symbol_receipts").is_err());

    // 2. v2 envelope signs measured facts and explicit null optional evidence
    let signer = TestLmsSigner::dev_ci_default();
    let env = build_boundary_package_envelope_v2(
        &signer,
        0,
        &manifest1,
        &OptionalBoundaryEvidence::default(),
    )
    .expect("envelope");
    assert_eq!(env["schema"], "noble-lms-boundary-package-envelope/v2");
    for field in [
        "dossier_blake3",
        "impl_cert_blake3",
        "merkle_v2_blake3",
        "receipt_blake3",
        "claim_id",
    ] {
        assert!(env[field].is_null(), "{field} must be explicit null");
    }
    assert!(build_boundary_package_envelope_v2(
        &signer,
        0,
        &manifest1,
        &OptionalBoundaryEvidence {
            impl_cert_blake3: Some("xyz".to_string()),
            ..OptionalBoundaryEvidence::default()
        }
    )
    .is_err());

    // 3. Valid pair accepted; partial bundle, missing export, tampered export, diagnostics-only receipt refused
    let (_t2, e2, m2, b2) = make_evidence_fixture(false);
    let ok = validate_symbol_receipt_evidence(&b2, &m2, &e2).expect("valid pair");
    assert_eq!(ok.symbols.len(), 1);

    let (_t3, e3, m3, b3) = make_evidence_fixture(true);
    assert!(validate_symbol_receipt_evidence(&b3, &m3, &e3).is_err());

    let (_t4, e4, m4, b4) = make_evidence_fixture(false);
    fs::remove_file(e4.join("noble_alpha.ndjson")).expect("rm");
    assert!(validate_symbol_receipt_evidence(&b4, &m4, &e4).is_err());

    let (_t5, e5, m5, b5) = make_evidence_fixture(false);
    let p5 = e5.join("noble_alpha.ndjson");
    fs::write(&p5, format!("{}\n", fs::read_to_string(&p5).expect("r"))).expect("w");
    assert!(validate_symbol_receipt_evidence(&b5, &m5, &e5).is_err());

    let (_t6, e6, m6, mut b6) = make_evidence_fixture(false);
    b6["symbols"][0]["release_receipt"]["verification_depth"] = json!("statement_checked");
    let d6 = compute_v2_receipt_digest(&b6["symbols"][0]["release_receipt"]).expect("d6");
    b6["symbols"][0]["release_receipt"]["receipt_blake3"] = json!(d6);
    b6["symbols"][0]["release_receipt_blake3"] = json!(d6);
    b6["bundle_blake3"] = json!(compute_symbol_receipt_bundle_digest(&b6).expect("b6"));
    let diag_err = validate_symbol_receipt_evidence(&b6, &m6, &e6).expect_err("diag only");
    assert!(diag_err.contains("diagnostics only"));

    // 4. Honest verdict assertions
    let base_verdict = json!({
        "schema": "noble-witness-check-npkg/v1",
        "status": AUTHENTICATED_UNREPLAYED_STATUS,
        "authenticated": true,
        "admitted": false,
        "verified": false,
        "live_replayed": false,
        "independent_kernel_verified": false,
        "exported_symbol_count": 2,
        "authenticated_symbol_count": 2,
        "replayed_symbol_count": 0,
        "verified_symbol_count": 0,
        "unverified_text_bytes": 0,
        "abi_id": hex_a,
        "npkg_blake3": hex_b,
        "pinned_spec_ids": null,
        "symbol_receipts": null,
    });
    assert_authenticated_unreplayed_verdict(&base_verdict, &ExpectedVerdict::default())
        .expect("base ok");
    let mut bad_admitted = base_verdict.clone();
    bad_admitted["admitted"] = json!(true);
    assert!(assert_authenticated_unreplayed_verdict(&bad_admitted, &ExpectedVerdict::default()).is_err());

    // `.npkg` verdicts carry span coverage as `uncovered_text_bytes`; with `verified: false`
    // every exec_text byte must be reported unverified (audit F7).
    let mut npkg_verdict = base_verdict.clone();
    npkg_verdict["exec_text_len"] = json!(4096);
    npkg_verdict["uncovered_text_bytes"] = json!(0);
    npkg_verdict["unverified_text_bytes"] = json!(4096);
    assert_authenticated_unreplayed_verdict(&npkg_verdict, &ExpectedVerdict::default())
        .expect("npkg verdict ok");
    let mut zero_unverified = npkg_verdict.clone();
    zero_unverified["unverified_text_bytes"] = json!(0);
    assert!(assert_authenticated_unreplayed_verdict(&zero_unverified, &ExpectedVerdict::default()).is_err());
    // Bytes outside every symbol are checked padding: reported, not required to be 0.
    let mut padded = npkg_verdict.clone();
    padded["uncovered_text_bytes"] = json!(16);
    assert_authenticated_unreplayed_verdict(&padded, &ExpectedVerdict::default())
        .expect("padded npkg verdict ok");
    let mut impossible = npkg_verdict.clone();
    impossible["uncovered_text_bytes"] = json!(4097);
    assert!(assert_authenticated_unreplayed_verdict(&impossible, &ExpectedVerdict::default()).is_err());
    let mut no_len = npkg_verdict.clone();
    no_len.as_object_mut().expect("object").remove("exec_text_len");
    assert!(assert_authenticated_unreplayed_verdict(&no_len, &ExpectedVerdict::default()).is_err());

    let stmt_verdict = json!({
        "status": STATEMENT_CHECKED_UNADMITTED_STATUS,
        "authenticated": true,
        "admitted": false,
        "verified": false,
        "live_replayed": true,
        "independent_kernel_verified": true,
        "exported_symbol_count": 1,
        "verified_symbol_count": 0,
        "unverified_text_bytes": 0,
        "symbol_receipts": {
            "live_replayed": true,
            "replay_is_diagnostic_only": true,
            "exported_symbol_count": 1,
            "replayed_symbol_count": 1,
            "receipt_bound_symbol_count": 1,
            "symbols": [{ "symbol_name": "noble_alpha", "live_replayed": true, "per_symbol_lms_authenticated": true }],
        },
    });
    let policy = assert_transport_only_install_verdict(
        &stmt_verdict,
        &ExpectedVerdict {
            abi_id: None,
            npkg_blake3: None,
            exported_symbol_count: Some(1),
        },
    )
    .expect("transport install policy");
    assert_eq!(policy["semantic_admission"], false);
    assert_statement_checked_unadmitted_verdict(&stmt_verdict, &ExpectedVerdict::default())
        .expect("stmt ok");

    let standalone = json!({
        "status": "statement_replayed",
        "admitted": false,
        "verified": false,
        "live_replayed": true,
        "independent_kernel_verified": true,
        "verification_depth": "statement_checked",
    });
    assert_option_b_statement_replayed_verdict(&standalone).expect("standalone ok");

    // 5. Full load_transport_evidence rederivation + key-inside-evidence-dir refusal
    let (tmp_ev, exp_src, m_ev, b_ev) = make_evidence_fixture(false);
    let ev_dir = tmp_ev.path().join("evidence");
    fs::create_dir_all(ev_dir.join("storeworld")).expect("sw");
    fs::create_dir_all(ev_dir.join("exports")).expect("exp");
    fs::create_dir_all(ev_dir.join("profiles")).expect("prof");
    let approval = build_boundary_package_envelope_v2(
        &signer,
        0,
        &m_ev,
        &OptionalBoundaryEvidence::default(),
    )
    .expect("app");
    fs::write(ev_dir.join("approval.json"), serde_json::to_string(&approval).unwrap()).expect("w");
    fs::write(ev_dir.join("symbol-receipts.json"), serde_json::to_string(&b_ev).unwrap()).expect("w");
    fs::write(
        ev_dir.join("profiles/noble_alpha.json"),
        serde_json::to_string(&json!({
            "spec_id": m_ev["spec_id"],
            "contract_id": m_ev["contract_id"],
            "abi_id": m_ev["abi_id"],
            "target_theorem_ast_blake3": hex_c,
            "max_stack_bytes": 8,
        }))
        .unwrap(),
    )
    .expect("w");
    fs::write(ev_dir.join("proof.nssa"), "@pre true\n").expect("w");
    fs::write(
        ev_dir.join("storeworld/noble_alpha.json"),
        serde_json::to_string(&json!({
            "ssa_path": "proof.nssa",
            "prog_def": "Demo.prog",
            "entry_pre_def": "Demo.entryPre",
            "nonvacuous_theorem": "Demo.nonvacuous",
        }))
        .unwrap(),
    )
    .expect("w");
    fs::copy(
        exp_src.join("noble_alpha.ndjson"),
        ev_dir.join("exports/noble_alpha.ndjson"),
    )
    .expect("copy");

    let rcpt_path = tmp_ev.path().join("rederived.json");
    fs::write(
        &rcpt_path,
        serde_json::to_string(&b_ev["symbols"][0]["release_receipt"]).unwrap(),
    )
    .expect("w");
    let fake_witness = tmp_ev.path().join("fake-witness");
    fs::write(
        &fake_witness,
        format!("#!/bin/sh\nexec cat \"{}\"\n", rcpt_path.display()),
    )
    .expect("w");
    fs::set_permissions(&fake_witness, fs::Permissions::from_mode(0o755)).expect("chmod");
    let pubkey_path = tmp_ev.path().join("independent-pubkey.json");
    fs::write(
        &pubkey_path,
        serde_json::to_string(&json!({ "lms_pubkey_hex": "ab".repeat(56) })).unwrap(),
    )
    .expect("w");

    let loaded = load_transport_evidence(&ev_dir, &m_ev, &fake_witness, &pubkey_path)
        .expect("rederived ok");
    assert_eq!(loaded.rederived.len(), 1);

    // Key pin inside evidence dir must fail closed
    let inside_pk = ev_dir.join("inside-pubkey.json");
    fs::copy(&pubkey_path, &inside_pk).expect("copy pk");
    let inside_err = load_transport_evidence(&ev_dir, &m_ev, &fake_witness, &inside_pk)
        .expect_err("inside key must fail");
    assert!(inside_err.contains("outside the evidence directory"));

    // Altered rederived receipt must fail closed
    let mut altered = b_ev["symbols"][0]["release_receipt"].clone();
    altered["claim_id"] = json!("9".repeat(64));
    fs::write(&rcpt_path, serde_json::to_string(&altered).unwrap()).expect("w");
    let drift_err = load_transport_evidence(&ev_dir, &m_ev, &fake_witness, &pubkey_path)
        .expect_err("rederived drift must fail");
    assert!(drift_err.contains("differs from the rederived trusted-CLI receipt"));
}

#[test]
fn crypto_so_npkg_only_verify_and_inspect_chunks_and_noble_cli_routing() {
    let root = repo_root();
    let tmp = TempDirGuard::new("noble-npkg-only-routing");
    let removed_subcmd = ["verify", "package", "so"].join("-");

    // 1. Standalone .so stage is rejected by run_verify_and_smoke and CLI --so-dir is removed
    let stage_err = run_verify_and_smoke(&root, &removed_subcmd, None, None, None)
        .expect_err("removed standalone .so stage must fail closed");
    assert!(
        stage_err.contains("verify-npkg"),
        "expected verify-npkg guidance, got: {stage_err}"
    );

    let tools_bin = env!("CARGO_BIN_EXE_noble-tools");
    let so_dir_out = Command::new(tools_bin)
        .args([
            "crypto-so",
            "verify-and-smoke",
            "--so-dir",
            &tmp.path().to_string_lossy(),
        ])
        .output()
        .expect("run crypto-so verify-and-smoke --so-dir");
    assert!(
        !so_dir_out.status.success(),
        "--so-dir must be rejected after standalone .so removal"
    );

    // 2. `crypto-so inspect-chunks` remains intact (used by xtask/src/bench_misc.rs)
    let inspect_out = Command::new(tools_bin)
        .args(["crypto-so", "inspect-chunks"])
        .current_dir(&root)
        .output()
        .expect("run crypto-so inspect-chunks");
    assert!(
        inspect_out.status.success(),
        "inspect-chunks failed: {}",
        String::from_utf8_lossy(&inspect_out.stderr)
    );
    let inspect_json: Value =
        serde_json::from_slice(&inspect_out.stdout).expect("parse inspect-chunks JSON");
    assert_eq!(inspect_json["kernel_count"], 14);
    assert_eq!(
        inspect_json["kernels"].as_array().map(Vec::len),
        Some(14)
    );

    // 3. `noble verify` / `noble prove` forward `verify-npkg` to `noble-witness-check`
    //    but NEVER forward the removed standalone `.so` subcommand.
    let fake_bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&fake_bin_dir).expect("mkdir fake bin");
    let fake_witness = fake_bin_dir.join("noble-witness-check");
    fs::write(&fake_witness, "#!/bin/sh\necho \"WITNESS:$*\"\n").expect("write fake witness");
    fs::set_permissions(&fake_witness, fs::Permissions::from_mode(0o755)).expect("chmod witness");
    let fake_pcc = fake_bin_dir.join("noble-pcc");
    fs::write(&fake_pcc, "#!/bin/sh\necho \"PCC:$*\"\n").expect("write fake pcc");
    fs::set_permissions(&fake_pcc, fs::Permissions::from_mode(0o755)).expect("chmod pcc");

    let noble_bin = env!("CARGO_BIN_EXE_noble");
    let ok_npkg = Command::new(noble_bin)
        .args([
            "--bin-dir",
            &fake_bin_dir.to_string_lossy(),
            "verify",
            "verify-npkg",
            "--help",
        ])
        .output()
        .expect("run noble verify verify-npkg");
    assert!(ok_npkg.status.success());
    assert!(
        String::from_utf8_lossy(&ok_npkg.stdout).contains("WITNESS:verify-npkg --help"),
        "verify-npkg must forward to noble-witness-check"
    );

    let bad_verify = Command::new(noble_bin)
        .args([
            "--bin-dir",
            &fake_bin_dir.to_string_lossy(),
            "verify",
            &removed_subcmd,
        ])
        .output()
        .expect("run noble verify removed subcmd");
    assert!(
        !bad_verify.status.success(),
        "removed standalone .so verify subcmd must not succeed"
    );
    assert!(
        !String::from_utf8_lossy(&bad_verify.stdout).contains("WITNESS:"),
        "removed standalone .so verify subcmd must NOT forward to noble-witness-check"
    );

    let prove_out = Command::new(noble_bin)
        .args([
            "--bin-dir",
            &fake_bin_dir.to_string_lossy(),
            "prove",
            &removed_subcmd,
        ])
        .output()
        .expect("run noble prove removed subcmd");
    assert!(
        !String::from_utf8_lossy(&prove_out.stdout).contains("WITNESS:"),
        "removed standalone .so prove subcmd must NOT forward to noble-witness-check"
    );
}
