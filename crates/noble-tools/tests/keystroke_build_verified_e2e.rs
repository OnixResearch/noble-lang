#![forbid(unsafe_code)]
//! Track C E2E tests:
//! 1. Keystroke-time `<50 ms` `noble guard-nssa [--fastvc] [--cache <FILE>]` + batch mode
//! 2. MCP `noble_guard_nssa` with `fastvc` & repo-confined `cache_path`
//! 3. Unified `noble build-verified <file.nssa> [--cache <FILE>] [--out-dir <DIR>] [--json]`
//! 4. `crypto_so` / `release-bundle` `--nld1-dir` fix & `E_NPKG_PROOF_REQUIRED` fail-closed regression.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_tools::crypto_so::{
    build_lib_noble_crypto, pack_lib_noble_crypto_npkg_with_nld1, resolve_nld1_proof_dir,
    BuildCryptoOptions, KERNEL_SPECS,
};
use noble_tools::mcp_server::NobleMcpServer;
use noble_tools::release_bundle::{prepare_bundle_artifacts, ReleaseBundleArgs};
use noble_tools::valence_bridge::{
    build_valence_cache_entry, build_valence_cache_store, guard_nssa_source,
    guard_nssa_with_fastvc_and_cache, ValenceVerdict, GUARD_NSSA_BATCH_SCHEMA_V1,
    GUARD_NSSA_SCHEMA_V1, NPKG_MAGIC_V3,
};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::validate_blake3_hex64;
use serde_json::{json, Value};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn noble_tools_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble-tools"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-keystroke-e2e-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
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

fn hex_fill(ch: char) -> String {
    ch.to_string().repeat(64)
}

const MINIMAL_BASE_NDJSON: &str = concat!(
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    "{\"il\":1,\"succ\":0}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleSpecTag\"}}\n",
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"NobleSpecVerified\"}}\n",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"NobleSpecProof\"}}\n",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"s\"}}\n",
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"e\"}}\n",
    "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
    "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
    "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"NobleSpecId\"}}\n",
    "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"NobleExecText\"}}\n",
    "{\"ie\":0,\"sort\":0}\n",
    "{\"ie\":1,\"sort\":1}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":1,\"value\":0}}\n",
    "{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n",
    "{\"ie\":3,\"bvar\":0}\n",
    "{\"ie\":4,\"bvar\":1}\n",
    "{\"ie\":5,\"forallE\":{\"binderInfo\":\"default\",\"body\":4,\"name\":7,\"type\":3}}\n",
    "{\"ie\":6,\"forallE\":{\"binderInfo\":\"default\",\"body\":5,\"name\":6,\"type\":0}}\n",
    "{\"ie\":7,\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":5,\"type\":2}}\n",
    "{\"ie\":8,\"forallE\":{\"binderInfo\":\"default\",\"body\":7,\"name\":4,\"type\":2}}\n",
    "{\"ie\":9,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":5,\"type\":2}}\n",
    "{\"ie\":10,\"lam\":{\"binderInfo\":\"default\",\"body\":9,\"name\":4,\"type\":2}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":8,\"value\":10}}\n",
    "{\"ie\":11,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":7,\"type\":3}}\n",
    "{\"ie\":12,\"lam\":{\"binderInfo\":\"default\",\"body\":11,\"name\":6,\"type\":0}}\n",
    "{\"ie\":13,\"const\":{\"name\":2,\"us\":[]}}\n",
    "{\"ie\":14,\"app\":{\"arg\":4,\"fn\":13}}\n",
    "{\"ie\":15,\"app\":{\"arg\":3,\"fn\":14}}\n",
    "{\"ie\":16,\"forallE\":{\"binderInfo\":\"default\",\"body\":15,\"name\":5,\"type\":2}}\n",
    "{\"ie\":17,\"forallE\":{\"binderInfo\":\"default\",\"body\":16,\"name\":4,\"type\":2}}\n",
    "{\"ie\":18,\"lam\":{\"binderInfo\":\"default\",\"body\":12,\"name\":5,\"type\":2}}\n",
    "{\"ie\":19,\"lam\":{\"binderInfo\":\"default\",\"body\":18,\"name\":4,\"type\":2}}\n",
    "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":17,\"value\":19}}\n"
);

fn real_nld1_delta_for_symbol(tmp_dir: &Path, spec_id_hex: &str, exec_hash_hex: &str) -> Vec<u8> {
    let full = format!(
        "{MINIMAL_BASE_NDJSON}\
{{\"in\":10,\"str\":{{\"pre\":8,\"str\":\"{spec_id_hex}\"}}}}\n\
{{\"in\":11,\"str\":{{\"pre\":9,\"str\":\"{exec_hash_hex}\"}}}}\n\
{{\"in\":12,\"str\":{{\"pre\":0,\"str\":\"DeltaBoundSpecThm\"}}}}\n\
{{\"def\":{{\"hints\":\"opaque\",\"levelParams\":[],\"name\":10,\"safety\":\"safe\",\"type\":2,\"value\":6}}}}\n\
{{\"def\":{{\"hints\":\"opaque\",\"levelParams\":[],\"name\":11,\"safety\":\"safe\",\"type\":2,\"value\":6}}}}\n\
{{\"ie\":20,\"const\":{{\"name\":10,\"us\":[]}}}}\n\
{{\"ie\":21,\"const\":{{\"name\":11,\"us\":[]}}}}\n\
{{\"ie\":22,\"app\":{{\"arg\":20,\"fn\":13}}}}\n\
{{\"ie\":23,\"app\":{{\"arg\":21,\"fn\":22}}}}\n\
{{\"ie\":24,\"const\":{{\"name\":3,\"us\":[]}}}}\n\
{{\"ie\":25,\"app\":{{\"arg\":20,\"fn\":24}}}}\n\
{{\"ie\":26,\"app\":{{\"arg\":21,\"fn\":25}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":12,\"type\":23,\"value\":26}}}}\n"
    );
    let base_p = tmp_dir.join("base.ndjson");
    let full_p = tmp_dir.join("full.ndjson");
    let out_p = tmp_dir.join("delta.nld1");
    fs::write(&base_p, MINIMAL_BASE_NDJSON).expect("write base");
    fs::write(&full_p, &full).expect("write full");
    let enc = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&base_p)
        .args(["--full"])
        .arg(&full_p)
        .args(["--out"])
        .arg(&out_p)
        .output()
        .expect("noble delta encode");
    assert!(
        enc.status.success(),
        "noble delta encode failed: {}",
        String::from_utf8_lossy(&enc.stderr)
    );
    fs::read(&out_p).expect("read delta.nld1")
}

#[test]
fn cli_guard_nssa_fastvc_and_valence_cache_early_cutoff_under_50ms() {
    let root = repo_root();
    let tmp = TempDirGuard::create("guard-fastvc-cache");
    let rfc_path = root.join("kernels/crypto/rfc8439_ct_verify.nssa");
    let rfc_src = fs::read_to_string(&rfc_path).expect("read rfc8439_ct_verify.nssa");

    // In-process latency check (< 50 ms, typically < 2 ms)
    let t0 = Instant::now();
    let inproc = guard_nssa_with_fastvc_and_cache(
        "kernels/crypto/rfc8439_ct_verify.nssa",
        &rfc_src,
        true,
        None,
    )
    .expect("inproc fastvc");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert!(inproc.ok, "rfc8439_ct_verify must pass FastVC: {inproc:?}");
    assert!(
        elapsed_ms < 50.0,
        "guard_nssa_with_fastvc_and_cache took {elapsed_ms:.2} ms (limit < 50 ms)"
    );
    let fvc = inproc.fastvc.as_ref().expect("fastvc report");
    assert!(fvc.ok);
    assert!(fvc.verus_checked_certs >= 6);
    assert_eq!(fvc.solver_status, "certified_local_verus");

    // Build a valid Valence verification cache containing a verified receipt for rfc8439_ct_verify.
    let fn_hash = inproc.functions[0].canonical_fn_blake3.clone();
    let proof_hash = hex_fill('9');
    let receipt = build_valence_cache_entry(
        &fn_hash,
        &hex_fill('a'),
        &hex_fill('b'),
        ValenceVerdict::Verified,
        Some(proof_hash.clone()),
        BTreeSet::from(["OnixResearch/noble-lang".to_string()]),
    )
    .expect("verified receipt");
    let cache = build_valence_cache_store(vec![receipt.clone()]).expect("cache store");
    let cache_path = tmp.path().join("valence-cache.json");
    fs::write(
        &cache_path,
        serde_json::to_string_pretty(&cache).expect("serialize cache"),
    )
    .expect("write cache");

    // CLI hit check with --fastvc --cache
    let hit_out = Command::new(noble_bin())
        .args(["guard-nssa"])
        .arg(&rfc_path)
        .args(["--fastvc", "--cache"])
        .arg(&cache_path)
        .arg("--json")
        .output()
        .expect("run noble guard-nssa --fastvc --cache");
    assert!(
        hit_out.status.success(),
        "guard-nssa hit failed: {}",
        String::from_utf8_lossy(&hit_out.stderr)
    );
    let hit_doc: Value = serde_json::from_slice(&hit_out.stdout).expect("parse hit json");
    assert_eq!(hit_doc["schema"], GUARD_NSSA_SCHEMA_V1);
    assert_eq!(hit_doc["ok"], true);
    assert_eq!(hit_doc["fastvc"]["ok"], true);
    assert_eq!(hit_doc["fastvc"]["execution_admitted"], false);
    assert_eq!(hit_doc["fastvc"]["spec_verified"], false);
    assert_eq!(hit_doc["cache"]["hit_count"], 1);
    assert_eq!(hit_doc["cache"]["miss_count"], 0);
    assert_eq!(hit_doc["cache"]["early_cutoff_eligible"], true);
    assert_eq!(hit_doc["cache"]["lookups"][0]["cache_hit"], true);
    assert_eq!(hit_doc["cache"]["lookups"][0]["verdict"], "verified");
    assert_eq!(hit_doc["cache"]["lookups"][0]["proof_artifact_hash"], proof_hash);
    assert_eq!(hit_doc["cache"]["lookups"][0]["key_hash"], receipt.key_hash);

    // CLI miss check on a different kernel (mem_fill.nssa) NEVER fabricates verified!
    let mem_path = root.join("fixtures/pilot/mem_fill.nssa");
    let miss_out = Command::new(noble_bin())
        .args(["guard-nssa"])
        .arg(&mem_path)
        .args(["--fastvc", "--cache"])
        .arg(&cache_path)
        .arg("--json")
        .output()
        .expect("run guard-nssa miss");
    assert!(miss_out.status.success());
    let miss_doc: Value = serde_json::from_slice(&miss_out.stdout).expect("parse miss json");
    assert_eq!(miss_doc["cache"]["hit_count"], 0);
    assert_eq!(miss_doc["cache"]["miss_count"], 1);
    assert_eq!(miss_doc["cache"]["early_cutoff_eligible"], false);
    assert_eq!(miss_doc["cache"]["lookups"][0]["cache_hit"], false);
    assert_eq!(miss_doc["cache"]["lookups"][0]["verdict"], "unknown");
    assert!(miss_doc["cache"]["lookups"][0]["proof_artifact_hash"].is_null());

    // CLI FastVC refutation on real OOB negative control (`unsafe_oob_caller.nssa`)
    let oob_path = root.join("kernels/nssa1/unsafe_oob_caller.nssa");
    let oob_out = Command::new(noble_bin())
        .args(["guard-nssa"])
        .arg(&oob_path)
        .args(["--fastvc", "--json"])
        .output()
        .expect("run guard-nssa on OOB");
    assert_eq!(oob_out.status.code(), Some(1));
    let oob_doc: Value = serde_json::from_slice(&oob_out.stdout).expect("parse oob json");
    assert_eq!(oob_doc["ok"], false);
    assert_eq!(oob_doc["fastvc"]["ok"], false);
    assert_eq!(oob_doc["fastvc"]["solver_status"], "refuted");
    assert!(oob_doc["fastvc"]["diagnostics"]
        .as_array()
        .expect("diags")
        .iter()
        .any(|d| d["code"] == "E_FASTVC_OOB_ACCESS" && d["line"] == 8));

    // Tampered cache (key_hash mismatch) fails closed!
    let mut bad_cache_val: Value = serde_json::to_value(&cache).expect("to_value");
    let entry_key = receipt.key_hash.clone();
    bad_cache_val["entries"][&entry_key]["canonical_fn_blake3"] = json!(hex_fill('0'));
    let bad_cache_path = tmp.path().join("bad-cache.json");
    fs::write(
        &bad_cache_path,
        serde_json::to_string_pretty(&bad_cache_val).expect("bad cache"),
    )
    .expect("write bad cache");
    let bad_cache_out = Command::new(noble_bin())
        .args(["guard-nssa"])
        .arg(&rfc_path)
        .args(["--cache"])
        .arg(&bad_cache_path)
        .arg("--json")
        .output()
        .expect("run guard-nssa bad cache");
    assert!(!bad_cache_out.status.success());
    assert!(
        String::from_utf8_lossy(&bad_cache_out.stderr).contains("E_VALENCE_KEY_HASH_MISMATCH")
    );

    // Multi-file batch mode
    let batch_out = Command::new(noble_bin())
        .args(["guard-nssa"])
        .arg(&rfc_path)
        .arg(&mem_path)
        .args(["--fastvc", "--json"])
        .output()
        .expect("run guard-nssa batch");
    assert!(batch_out.status.success());
    let batch_doc: Value = serde_json::from_slice(&batch_out.stdout).expect("batch json");
    assert_eq!(batch_doc["schema"], GUARD_NSSA_BATCH_SCHEMA_V1);
    assert_eq!(batch_doc["ok"], true);
    assert_eq!(batch_doc["total"], 2);
    assert_eq!(batch_doc["passed"], 2);
    assert_eq!(batch_doc["failed"], 0);
}

#[test]
fn cli_build_verified_chains_fastvc_cache_cutoff_and_lowering_honestly() {
    let root = repo_root();
    let tmp = TempDirGuard::create("build-verified");
    let mem_path = root.join("fixtures/pilot/mem_fill.nssa");
    let mem_src = fs::read_to_string(&mem_path).expect("read mem_fill.nssa");
    let expected_fn_b3 = guard_nssa_source("fixtures/pilot/mem_fill.nssa", &mem_src).functions[0]
        .canonical_fn_blake3
        .clone();
    assert!(validate_blake3_hex64(&expected_fn_b3, "expected_fn_b3").is_ok());

    // 1. Cold build (no cache) -> runs FastVC + lowers + writes .bin & .so, never claims verified!
    let out_dir = tmp.path().join("out_cold");
    let cold_out = Command::new(noble_bin())
        .args(["build-verified"])
        .arg(&mem_path)
        .args(["--out-dir"])
        .arg(&out_dir)
        .arg("--json")
        .output()
        .expect("run build-verified cold");
    assert!(
        cold_out.status.success(),
        "build-verified cold failed: stdout={} stderr={}",
        String::from_utf8_lossy(&cold_out.stdout),
        String::from_utf8_lossy(&cold_out.stderr)
    );
    let cold_doc: Value = serde_json::from_slice(&cold_out.stdout).expect("cold json");
    assert_eq!(cold_doc["schema"], "noble.build-verified.v1");
    assert_eq!(cold_doc["ok"], true);
    assert_eq!(cold_doc["independent_kernel_verified"], false);
    assert_eq!(cold_doc["spec_verified"], false);
    assert_eq!(cold_doc["execution_admitted"], false);
    assert_eq!(cold_doc["canonical_fn_blake3"], expected_fn_b3);
    assert_eq!(cold_doc["cache_status"], "no_cache");
    assert_eq!(cold_doc["codegen_skipped"], false);
    assert!(cold_doc["lowering_size_bytes"].as_u64().unwrap_or(0) > 0);
    assert!(out_dir.join("noble_mem_fill.bin").is_file());
    assert!(out_dir.join("noble_mem_fill.so").is_file());
    assert!(validate_blake3_hex64(
        cold_doc["next_verification_binding"]["binding_digest_blake3"]
            .as_str()
            .unwrap_or(""),
        "binding_digest_blake3"
    )
    .is_ok());

    // 2. Warm early-cutoff build with verified Valence cache -> skips redundant codegen!
    let proof_hash = hex_fill('7');
    let receipt = build_valence_cache_entry(
        &expected_fn_b3,
        &hex_fill('c'),
        &hex_fill('d'),
        ValenceVerdict::Verified,
        Some(proof_hash.clone()),
        BTreeSet::from(["OnixResearch/noble-lang".to_string()]),
    )
    .expect("receipt");
    let cache = build_valence_cache_store(vec![receipt.clone()]).expect("cache");
    let cache_path = tmp.path().join("warm-cache.json");
    fs::write(
        &cache_path,
        serde_json::to_string_pretty(&cache).expect("cache json"),
    )
    .expect("write cache");

    let warm_dir = tmp.path().join("out_warm");
    let warm_out = Command::new(noble_bin())
        .args(["build-verified"])
        .arg(&mem_path)
        .args(["--cache"])
        .arg(&cache_path)
        .args(["--out-dir"])
        .arg(&warm_dir)
        .arg("--json")
        .output()
        .expect("run build-verified warm");
    assert!(warm_out.status.success());
    let warm_doc: Value = serde_json::from_slice(&warm_out.stdout).expect("warm json");
    assert_eq!(warm_doc["schema"], "noble.build-verified.v1");
    assert_eq!(warm_doc["ok"], true);
    assert_eq!(warm_doc["cache_status"], "early_cutoff_hit");
    assert_eq!(warm_doc["codegen_skipped"], true);
    assert!(warm_doc["lowering"].is_null());
    assert_eq!(warm_doc["independent_kernel_verified"], false);
    assert_eq!(warm_doc["execution_admitted"], false);
    assert_eq!(
        warm_doc["next_verification_binding"]["cached_proof_artifact_hash"],
        proof_hash
    );
    assert_eq!(
        warm_doc["next_verification_binding"]["cached_receipt_key_hash"],
        receipt.key_hash
    );
    assert!(!warm_dir.join("noble_mem_fill.bin").exists());

    // 3. Fail-closed BEFORE codegen on FastVC OOB error (`unsafe_oob_caller.nssa`)
    let oob_dir = tmp.path().join("out_oob");
    let oob_out = Command::new(noble_bin())
        .args(["build-verified"])
        .arg(root.join("kernels/nssa1/unsafe_oob_caller.nssa"))
        .args(["--out-dir"])
        .arg(&oob_dir)
        .arg("--json")
        .output()
        .expect("run build-verified oob");
    assert_eq!(oob_out.status.code(), Some(1));
    let oob_doc: Value = serde_json::from_slice(&oob_out.stdout).expect("oob json");
    assert_eq!(oob_doc["schema"], "noble.build-verified.v1");
    assert_eq!(oob_doc["ok"], false);
    assert_eq!(oob_doc["stage_failed"], "guard_fastvc");
    assert_eq!(oob_doc["codegen_skipped"], true);
    assert!(oob_doc["lowering"].is_null());
    assert_eq!(oob_doc["independent_kernel_verified"], false);
    assert!(!oob_dir.exists(), "out-dir must not be written when FastVC fails closed");
}

#[test]
fn mcp_guard_nssa_supports_fastvc_and_confined_cache_path() {
    let tmp = TempDirGuard::create("mcp-guard-cache");
    let fake_repo = tmp.path().join("repo");
    fs::create_dir_all(fake_repo.join("kernels")).expect("mkdir kernels");
    let kernel_src = include_str!("../../../fixtures/pilot/mem_fill.nssa");
    fs::write(fake_repo.join("kernels/mem_fill.nssa"), kernel_src).expect("write kernel");

    let base_rep = guard_nssa_source("kernels/mem_fill.nssa", kernel_src);
    let fn_hash = base_rep.functions[0].canonical_fn_blake3.clone();
    let proof_hash = hex_fill('f');
    let receipt = build_valence_cache_entry(
        &fn_hash,
        &hex_fill('1'),
        &hex_fill('2'),
        ValenceVerdict::Verified,
        Some(proof_hash.clone()),
        BTreeSet::from(["OnixResearch/noble-lang".to_string()]),
    )
    .expect("receipt");
    let cache = build_valence_cache_store(vec![receipt]).expect("cache");
    fs::write(
        fake_repo.join("valence-cache.json"),
        serde_json::to_string_pretty(&cache).expect("cache json"),
    )
    .expect("write cache");

    let server = NobleMcpServer::new(&fake_repo).expect("mcp server");
    let resp = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 42,
            "method": "tools/call",
            "params": {
                "name": "noble_guard_nssa",
                "arguments": {
                    "ssa": "kernels/mem_fill.nssa",
                    "fastvc": true,
                    "cache_path": "valence-cache.json"
                }
            }
        }))
        .expect("rpc response");
    assert!(resp.get("error").is_none(), "unexpected error: {resp}");
    let payload = &resp["result"]["structuredContent"];
    assert_eq!(payload["ok"], true);
    assert_eq!(payload["execution_admitted"], false);
    assert_eq!(payload["fastvc_enabled"], true);
    assert_eq!(payload["cache_path"], "valence-cache.json");
    assert_eq!(payload["report"]["cache"]["hit_count"], 1);
    assert_eq!(payload["report"]["cache"]["early_cutoff_eligible"], true);
    assert_eq!(
        payload["report"]["cache"]["lookups"][0]["proof_artifact_hash"],
        proof_hash
    );

    // Reject outside-repo cache_path
    let escape = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 43,
            "method": "tools/call",
            "params": {
                "name": "noble_guard_nssa",
                "arguments": {
                    "ssa": "kernels/mem_fill.nssa",
                    "cache_path": "/etc/passwd"
                }
            }
        }))
        .expect("escape response");
    assert_eq!(escape["error"]["code"], -32602);
    assert_eq!(
        escape["error"]["data"]["error_code"],
        "E_MCP_PATH_OUTSIDE_REPO"
    );
}

#[test]
fn release_bundle_and_crypto_so_nld1_dir_regression_and_fail_closed_gate() {
    let root = repo_root();
    let tmp = TempDirGuard::create("release-bundle-nld1");

    // 1. Missing --nld1-dir in resolve_nld1_proof_dir returns Err when path doesn't exist.
    let missing_dir = tmp.path().join("does-not-exist");
    let err_missing = resolve_nld1_proof_dir(Some(&missing_dir), None)
        .expect_err("nonexistent --nld1-dir must fail closed");
    assert!(err_missing.contains("E_NPKG_PROOF_REQUIRED"));

    // 2. prepare_bundle_artifacts WITHOUT nld1_dir fails closed with E_NPKG_PROOF_REQUIRED
    //    (never fabricates proofs or bypasses noble-pack).
    let stage_dir = tmp.path().join("stage_no_proof");
    let err_bundle = prepare_bundle_artifacts(
        &root,
        &ReleaseBundleArgs {
            stage_dir: stage_dir.clone(),
            witness_bin: tmp.path().join("fake-witness"),
            pack_bin: tmp.path().join("fake-pack"),
            lower_bin: None,
            evidence_dir: None,
            independent_pubkey_json: None,
            nld1_dir: None,
            base_ndjson: None,
        },
    )
    .expect_err("release-bundle without nld1_dir must fail closed");
    assert!(
        err_bundle.contains("E_NPKG_PROOF_REQUIRED"),
        "expected E_NPKG_PROOF_REQUIRED, got: {err_bundle}"
    );

    // 3. CLI `--nld1-dir` flag is accepted and fails closed on missing directory.
    let cli_err = Command::new(noble_tools_bin())
        .args([
            "release-bundle",
            "--stage-dir",
            &stage_dir.to_string_lossy(),
            "--witness-bin",
            &tmp.path().join("fake-witness").to_string_lossy(),
            "--pack-bin",
            &tmp.path().join("fake-pack").to_string_lossy(),
            "--nld1-dir",
            &missing_dir.to_string_lossy(),
        ])
        .output()
        .expect("run release-bundle cli");
    assert!(!cli_err.status.success());
    assert!(
        String::from_utf8_lossy(&cli_err.stderr).contains("E_NPKG_PROOF_REQUIRED"),
        "expected E_NPKG_PROOF_REQUIRED in stderr, got: {}",
        String::from_utf8_lossy(&cli_err.stderr)
    );

    // 4. End-to-end `pack_lib_noble_crypto_npkg_with_nld1` against real `noble-pack` binary:
    //    First verify WITHOUT --nld1-dir fails closed with E_NPKG_PROOF_REQUIRED,
    //    then WITH a real NLD1 proof directory produces a valid `.npkg` v3 (`NPKG\x03`).
    let built = build_lib_noble_crypto(
        &root,
        tmp.path(),
        &BuildCryptoOptions {
            emit_npkg: false,
            ..BuildCryptoOptions::default()
        },
    )
    .expect("build libnoble_crypto.so");

    let pack_bin_target = std::env::var("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| root.join("target"))
        .join("noble-pack-test");
    let build_pack = Command::new("cargo")
        .args([
            "build",
            "--offline",
            "--manifest-path",
            "tools/noble-pack/Cargo.toml",
        ])
        .env("CARGO_TARGET_DIR", &pack_bin_target)
        .current_dir(&root)
        .status()
        .expect("build noble-pack");
    assert!(build_pack.success(), "offline build of noble-pack failed");
    let pack_exe = pack_bin_target.join("debug/noble-pack");
    assert!(pack_exe.is_file(), "noble-pack binary missing");

    // 4a. Without nld1_dir -> MUST fail closed with E_NPKG_PROOF_REQUIRED
    let unproved_err = match pack_lib_noble_crypto_npkg_with_nld1(
        &root,
        &built.so_path,
        &built.manifest_path,
        &tmp.path().join("denied.npkg"),
        None,
        None,
        Some(&pack_exe),
        None,
    ) {
        Ok(_) => panic!("pack without nld1_dir must fail closed"),
        Err(e) => e,
    };
    assert!(
        unproved_err.contains("E_NPKG_PROOF_REQUIRED"),
        "expected E_NPKG_PROOF_REQUIRED, got: {unproved_err}"
    );

    // 4b. With real per-symbol NLD1 deltas -> succeeds and emits valid `.npkg` v3!
    let nld1_dir = tmp.path().join("nld1_proofs");
    fs::create_dir_all(&nld1_dir).expect("mkdir nld1_proofs");
    let spec_id_hex = built.manifest["spec_id"].as_str().expect("spec_id");
    let exec_hex = encode_hex(blake3::hash(&built.text_bytes).as_bytes());
    let sample_delta = real_nld1_delta_for_symbol(tmp.path(), spec_id_hex, &exec_hex);
    for spec in KERNEL_SPECS {
        fs::write(nld1_dir.join(format!("{}.nld1", spec.symbol)), &sample_delta)
            .expect("write symbol nld1");
    }

    let packed_v3 = pack_lib_noble_crypto_npkg_with_nld1(
        &root,
        &built.so_path,
        &built.manifest_path,
        &tmp.path().join("libnoble_crypto_v3.npkg"),
        None,
        None,
        Some(&pack_exe),
        Some(&nld1_dir),
    )
    .expect("pack with --nld1-dir must emit .npkg v3");
    assert!(
        packed_v3.npkg_bytes.len() >= NPKG_MAGIC_V3.len()
            && packed_v3.npkg_bytes[..NPKG_MAGIC_V3.len()] == NPKG_MAGIC_V3
    );
    assert_eq!(packed_v3.pack_info["format"], "npkg/v3");
    assert_eq!(packed_v3.pack_info["version"], 3);
    assert_eq!(packed_v3.pack_info["proof_present"], true);
    let v3_view =
        verify_npkg_v3_structural_bytes(&packed_v3.npkg_bytes).expect("v3 structural verify");
    assert_eq!(v3_view.symbols().len(), 14);
    assert_eq!(v3_view.proof_entries().len(), 14);
}
