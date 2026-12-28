#![forbid(unsafe_code)]
//! End-to-end tests for Noble's Merkle-HAMT World Store CLI subcommands:
//! - `noble store index-nfd1 --nssa <FILE> [--nssa <FILE>...] --store-dir <DIR> [--proof-blake3 <64-HEX>] [--json]`
//! - `noble store world-status --store-dir <DIR> [--json]`
//! - `noble store reflect --kernels-dir <DIR> --store-dir <DIR> --commit-world-root [--json]`

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::reflective_ablation::{
    compute_reflection_report_blake3, ReflectiveDiscoveryReport, STORE_REFLECTION_REPORT_SCHEMA_V1,
};
use serde_json::Value;

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

fn unique_test_dir(tag: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!(
        "noble-store-merkle-world-cli-e2e-{tag}-{}-{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

const KERNEL_SHARED_ALPHA: &str = r#"// Kernel 1 with canonical mix loop
fn world_mix_alpha(%a: i64, %b: i64) -> i64 {
  %seed = const 0x9E3779B97F4A7C15
  %k3 = const 3
  %rounds = const 8
  let mut %acc = 0
  %init = i64.xor %a, %seed
  %acc = copy %init
  for %i in 0..%rounds {
    %t1 = i64.add %acc, %b
    %t2 = i64.add %t1, %i
    %mul = i64.mul %t2, %k3
    %bi = i64.add %b, %i
    %next = i64.xor %mul, %bi
    %acc = copy %next
  }
  ret %acc
}
"#;

const KERNEL_SHARED_BETA: &str = r#"// Kernel 2 reusing the exact mix loop subgraphs plus a distinct tail op
fn world_mix_beta(%a: i64, %b: i64) -> i64 {
  %seed = const 0x9E3779B97F4A7C15
  %k3 = const 3
  %rounds = const 8
  let mut %acc = 0
  %init = i64.xor %a, %seed
  %acc = copy %init
  for %i in 0..%rounds {
    %t1 = i64.add %acc, %b
    %t2 = i64.add %t1, %i
    %mul = i64.mul %t2, %k3
    %bi = i64.add %b, %i
    %next = i64.xor %mul, %bi
    %acc = copy %next
  }
  %extra = i64.add %acc, %b
  ret %extra
}
"#;

const KERNEL_REFLECT_GAMMA: &str = r#"// Kernel 3 sharing the same mix loop block for vein reflection
fn world_mix_gamma(%x: i64, %y: i64) -> i64 {
  %mask = const 0xFF00FF00FF00FF00
  %k3 = const 3
  %rounds = const 8
  let mut %acc = 0
  %init = i64.xor %x, %mask
  %acc = copy %init
  for %k in 0..%rounds {
    %t1 = i64.add %acc, %y
    %t2 = i64.add %t1, %k
    %mul = i64.mul %t2, %k3
    %yk = i64.add %y, %k
    %next = i64.xor %mul, %yk
    %acc = copy %next
  }
  %final_val = i64.xor %acc, %y
  ret %final_val
}
"#;

#[test]
fn noble_store_index_nfd1_memoizes_shared_subgraphs_and_updates_world_status() {
    let root_tmp = unique_test_dir("index-nfd1");
    let store_dir = root_tmp.join("store");
    let k1 = root_tmp.join("alpha.nssa");
    let k2 = root_tmp.join("beta.nssa");
    fs::write(&k1, KERNEL_SHARED_ALPHA).expect("write alpha.nssa");
    fs::write(&k2, KERNEL_SHARED_BETA).expect("write beta.nssa");

    // 1. Index first kernel -> generation 1, newly_indexed_subgraphs > 0, reused_subgraphs == 0.
    let idx1_out = Command::new(noble_bin())
        .arg("store")
        .arg("index-nfd1")
        .arg("--nssa")
        .arg(&k1)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store index-nfd1 (1)");
    assert!(
        idx1_out.status.success(),
        "`noble store index-nfd1` (1) failed ({}):\nstdout:\n{}\nstderr:\n{}",
        idx1_out.status,
        String::from_utf8_lossy(&idx1_out.stdout),
        String::from_utf8_lossy(&idx1_out.stderr)
    );
    let idx1: Value = serde_json::from_slice(&idx1_out.stdout).expect("parse index-nfd1 (1) JSON");
    assert_eq!(idx1["schema"].as_str(), Some("noble-store-index-nfd1/v1"));
    assert_eq!(idx1["generation"].as_u64(), Some(1));
    assert_eq!(idx1["files_indexed"].as_u64(), Some(1));
    assert_eq!(
        idx1["proof_status"].as_str(),
        Some("unverified_placeholder")
    );
    assert_eq!(idx1["execution_admitted"].as_bool(), Some(false));
    let total1 = idx1["total_nodes"].as_u64().expect("total_nodes u64");
    let new1 = idx1["newly_indexed_subgraphs"]
        .as_u64()
        .expect("newly_indexed_subgraphs u64");
    let reused1 = idx1["reused_subgraphs"]
        .as_u64()
        .expect("reused_subgraphs u64");
    assert!(total1 > 0, "total_nodes must be > 0");
    assert!(new1 > 0, "newly_indexed_subgraphs must be > 0");
    assert_eq!(reused1, 0, "fresh store must have reused_subgraphs == 0");
    assert_eq!(new1 + reused1, total1);
    let world_root_1 = idx1["world_root"]
        .as_str()
        .expect("world_root string")
        .to_string();
    let _ = Blake3Hex32::parse_hex(&world_root_1).expect("valid 64-hex world_root_1");
    let spec_root_1 = idx1["spec_subgraph_root"]
        .as_str()
        .expect("spec_subgraph_root string")
        .to_string();
    let _ = Blake3Hex32::parse_hex(&spec_root_1).expect("valid 64-hex spec_subgraph_root_1");

    // 2. Index second kernel sharing common subgraphs -> generation 2, reused_subgraphs > 0!
    let idx2_out = Command::new(noble_bin())
        .arg("store")
        .arg("index-nfd1")
        .arg("--nssa")
        .arg(&k2)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store index-nfd1 (2)");
    assert!(
        idx2_out.status.success(),
        "`noble store index-nfd1` (2) failed ({}):\nstdout:\n{}\nstderr:\n{}",
        idx2_out.status,
        String::from_utf8_lossy(&idx2_out.stdout),
        String::from_utf8_lossy(&idx2_out.stderr)
    );
    let idx2: Value = serde_json::from_slice(&idx2_out.stdout).expect("parse index-nfd1 (2) JSON");
    assert_eq!(idx2["schema"].as_str(), Some("noble-store-index-nfd1/v1"));
    assert_eq!(idx2["generation"].as_u64(), Some(2));
    assert_eq!(idx2["files_indexed"].as_u64(), Some(1));
    let total2 = idx2["total_nodes"].as_u64().expect("total_nodes (2) u64");
    let new2 = idx2["newly_indexed_subgraphs"]
        .as_u64()
        .expect("newly_indexed_subgraphs (2) u64");
    let reused2 = idx2["reused_subgraphs"]
        .as_u64()
        .expect("reused_subgraphs (2) u64");
    assert!(
        reused2 > 0,
        "cross-module shared subgraphs MUST be memoized (reused_subgraphs > 0), got 0"
    );
    assert!(new2 > 0, "distinct tail expression must add new subgraphs");
    assert_eq!(new2 + reused2, total2);
    let world_root_2 = idx2["world_root"]
        .as_str()
        .expect("world_root_2 string")
        .to_string();
    let _ = Blake3Hex32::parse_hex(&world_root_2).expect("valid 64-hex world_root_2");
    assert_ne!(
        world_root_1, world_root_2,
        "MVCC world_root must advance monotonically"
    );
    let spec_root_2 = idx2["spec_subgraph_root"]
        .as_str()
        .expect("spec_subgraph_root_2 string")
        .to_string();

    // 3. Verify `noble store world-status` matches exact root, generation 2, and reachable blobs.
    let status_out = Command::new(noble_bin())
        .arg("store")
        .arg("world-status")
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store world-status");
    assert!(
        status_out.status.success(),
        "`noble store world-status` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        status_out.status,
        String::from_utf8_lossy(&status_out.stdout),
        String::from_utf8_lossy(&status_out.stderr)
    );
    let status: Value =
        serde_json::from_slice(&status_out.stdout).expect("parse world-status JSON");
    assert_eq!(
        status["schema"].as_str(),
        Some("noble-store-world-status/v1")
    );
    assert_eq!(status["world_root"].as_str(), Some(world_root_2.as_str()));
    assert_eq!(status["generation"].as_u64(), Some(2));
    assert_eq!(
        status["parent_world_root"].as_str(),
        Some(world_root_1.as_str())
    );
    assert_eq!(
        status["spec_subgraph_root"].as_str(),
        Some(spec_root_2.as_str())
    );
    assert!(status["pareto_egraph_root"].is_null());
    assert!(status["equiv_edges_root"].is_null());
    assert!(status["vein_promotions_blob"].is_null());
    let reachable = status["reachable_blobs"]
        .as_u64()
        .expect("reachable_blobs u64");
    assert!(reachable > 0, "reachable_blobs must be > 0");

    // Verify 2-level sharded CAS blob layout on disk.
    let sharded_world_blob = store_dir
        .join("blobs")
        .join(&world_root_2[0..2])
        .join(&world_root_2[2..4])
        .join(format!("{world_root_2}.blob"));
    assert!(
        sharded_world_blob.is_file(),
        "expected sharded world root blob `{}` on disk",
        sharded_world_blob.display()
    );

    let _ = fs::remove_dir_all(&root_tmp);
}

#[test]
fn noble_store_world_status_fails_closed_on_tampered_sharded_blob() {
    let root_tmp = unique_test_dir("tamper-sharded");
    let store_dir = root_tmp.join("store");
    let k1 = root_tmp.join("alpha.nssa");
    fs::write(&k1, KERNEL_SHARED_ALPHA).expect("write alpha.nssa");

    let idx_out = Command::new(noble_bin())
        .arg("store")
        .arg("index-nfd1")
        .arg("--nssa")
        .arg(&k1)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store index-nfd1");
    assert!(
        idx_out.status.success(),
        "`noble store index-nfd1` failed: {}",
        String::from_utf8_lossy(&idx_out.stderr)
    );
    let idx: Value = serde_json::from_slice(&idx_out.stdout).expect("parse index-nfd1 JSON");
    let world_root = idx["world_root"]
        .as_str()
        .expect("world_root string")
        .to_string();
    let _ = Blake3Hex32::parse_hex(&world_root).expect("valid 64-hex world_root");

    // Corrupt 1 byte of `<store>/blobs/<ab>/<cd>/<world_root>.blob`.
    let blob_path = store_dir
        .join("blobs")
        .join(&world_root[0..2])
        .join(&world_root[2..4])
        .join(format!("{world_root}.blob"));
    let mut blob_bytes = fs::read(&blob_path).expect("read sharded world_root blob");
    assert!(!blob_bytes.is_empty(), "world_root blob must be non-empty");
    blob_bytes[0] ^= 0x01;
    fs::write(&blob_path, &blob_bytes).expect("write 1-byte tampered sharded world_root blob");

    let status_out = Command::new(noble_bin())
        .arg("store")
        .arg("world-status")
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn tampered noble store world-status");
    assert!(
        !status_out.status.success(),
        "tampered sharded world_root blob MUST fail closed, stdout:\n{}",
        String::from_utf8_lossy(&status_out.stdout)
    );
    let stderr = String::from_utf8_lossy(&status_out.stderr);
    assert!(
        stderr.contains("E_STORE_WORLD_BLOB_TAMPERED"),
        "expected E_STORE_WORLD_BLOB_TAMPERED on tampered sharded blob, got stderr:\n{stderr}"
    );

    let _ = fs::remove_dir_all(&root_tmp);
}

#[test]
fn noble_store_reflect_commit_world_root_pins_vein_ca_blob() {
    // Locate installed `vein` binary via PATH or `$HOME/.local/bin`.
    let mut path_entries: Vec<PathBuf> = std::env::var_os("PATH")
        .map(|p| std::env::split_paths(&p).collect())
        .unwrap_or_default();
    if let Some(home) = std::env::var_os("HOME") {
        let local_bin = PathBuf::from(home).join(".local").join("bin");
        if !path_entries.iter().any(|p| p == &local_bin) {
            path_entries.push(local_bin);
        }
    }
    let vein_dir = path_entries
        .iter()
        .find(|dir| dir.join("vein").is_file())
        .cloned()
        .expect("installed `vein` binary must be present on PATH or $HOME/.local/bin");
    assert!(vein_dir.join("vein").is_file());
    let joined_path = std::env::join_paths(&path_entries).expect("join PATH with vein dir");

    let root_tmp = unique_test_dir("reflect-world-root");
    let kernels_dir = root_tmp.join("kernels");
    let store_dir = root_tmp.join("store");
    fs::create_dir_all(&kernels_dir).expect("create kernels dir");
    fs::write(kernels_dir.join("alpha.nssa"), KERNEL_SHARED_ALPHA).expect("write alpha.nssa");
    fs::write(kernels_dir.join("beta.nssa"), KERNEL_SHARED_BETA).expect("write beta.nssa");
    fs::write(kernels_dir.join("gamma.nssa"), KERNEL_REFLECT_GAMMA).expect("write gamma.nssa");

    // 1. Run `noble store reflect --commit-world-root --json` -> links verified vein CA blob.
    let reflect_out = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--commit-world-root")
        .arg("--json")
        .env("PATH", &joined_path)
        .output()
        .expect("spawn noble store reflect --commit-world-root");
    assert!(
        reflect_out.status.success(),
        "`noble store reflect --commit-world-root` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        reflect_out.status,
        String::from_utf8_lossy(&reflect_out.stdout),
        String::from_utf8_lossy(&reflect_out.stderr)
    );
    let report: ReflectiveDiscoveryReport =
        serde_json::from_slice(&reflect_out.stdout).expect("parse ReflectiveDiscoveryReport JSON");
    assert_eq!(report.schema, STORE_REFLECTION_REPORT_SCHEMA_V1);
    assert!(
        report.vein_used,
        "installed vein must set vein_used=true via --ca-store"
    );
    assert_eq!(
        report.report_blake3,
        compute_reflection_report_blake3(&report)
    );

    // 2. Read expected `blob_blake3` from `<store>/vein/refs/store-promotions.json`.
    let ref_path = store_dir
        .join("vein")
        .join("refs")
        .join("store-promotions.json");
    let ref_json: Value =
        serde_json::from_slice(&fs::read(&ref_path).expect("read store-promotions.json"))
            .expect("parse store-promotions.json");
    let expected_blob_hex = ref_json["blob_blake3"]
        .as_str()
        .expect("store-promotions.json must contain blob_blake3")
        .to_string();
    let _ = Blake3Hex32::parse_hex(&expected_blob_hex).expect("valid 64-hex vein blob");

    // 3. Verify `noble store world-status` reports exact `vein_promotions_blob`.
    let status_out = Command::new(noble_bin())
        .arg("store")
        .arg("world-status")
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store world-status after reflect");
    assert!(
        status_out.status.success(),
        "`noble store world-status` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        status_out.status,
        String::from_utf8_lossy(&status_out.stdout),
        String::from_utf8_lossy(&status_out.stderr)
    );
    let status: Value =
        serde_json::from_slice(&status_out.stdout).expect("parse world-status JSON");
    assert_eq!(
        status["schema"].as_str(),
        Some("noble-store-world-status/v1")
    );
    assert_eq!(status["generation"].as_u64(), Some(1));
    assert_eq!(
        status["vein_promotions_blob"].as_str(),
        Some(expected_blob_hex.as_str())
    );
    let reachable = status["reachable_blobs"]
        .as_u64()
        .expect("reachable_blobs u64");
    assert!(
        reachable >= 2,
        "reachable_blobs must cover WorldRoot + vein_promotions_blob, got {reachable}"
    );

    // 4. Subsequent `index-nfd1` advances to generation 2 while preserving `vein_promotions_blob`.
    let idx_out = Command::new(noble_bin())
        .arg("store")
        .arg("index-nfd1")
        .arg("--nssa")
        .arg(kernels_dir.join("alpha.nssa"))
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store index-nfd1 after reflect");
    assert!(
        idx_out.status.success(),
        "`noble store index-nfd1` after reflect failed: {}",
        String::from_utf8_lossy(&idx_out.stderr)
    );
    let status2_out = Command::new(noble_bin())
        .arg("store")
        .arg("world-status")
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store world-status (gen 2)");
    assert!(
        status2_out.status.success(),
        "`noble store world-status` (gen 2) failed: {}",
        String::from_utf8_lossy(&status2_out.stderr)
    );
    let status2: Value =
        serde_json::from_slice(&status2_out.stdout).expect("parse world-status (gen 2) JSON");
    assert_eq!(status2["generation"].as_u64(), Some(2));
    assert_eq!(
        status2["vein_promotions_blob"].as_str(),
        Some(expected_blob_hex.as_str()),
        "index-nfd1 MUST preserve vein_promotions_blob across MVCC generations"
    );
    assert!(
        status2["spec_subgraph_root"].is_string(),
        "spec_subgraph_root must be populated after index-nfd1"
    );

    let _ = fs::remove_dir_all(&root_tmp);
}

#[test]
fn noble_store_index_nfd1_missing_proof_blob_and_reflect_commit_fail_closed() {
    let root_tmp = unique_test_dir("index-nfd1-p2-7-p1-9");
    let kernels_dir = root_tmp.join("kernels");
    fs::create_dir_all(&kernels_dir).expect("create kernels dir");
    let k1 = kernels_dir.join("alpha.nssa");
    let k2 = kernels_dir.join("beta.nssa");
    fs::write(&k1, KERNEL_SHARED_ALPHA).expect("write alpha.nssa");
    fs::write(&k2, KERNEL_SHARED_BETA).expect("write beta.nssa");

    // 1. P2-7: `noble store index-nfd1 --proof-blob <missing_64_hex>` MUST fail closed!
    let store_missing_proof = root_tmp.join("store-missing-proof");
    let missing_proof_hex = "d".repeat(64);
    let missing_out = Command::new(noble_bin())
        .arg("store")
        .arg("index-nfd1")
        .arg("--nssa")
        .arg(&k1)
        .arg("--store-dir")
        .arg(&store_missing_proof)
        .arg("--proof-blob")
        .arg(&missing_proof_hex)
        .arg("--json")
        .output()
        .expect("spawn noble store index-nfd1 with missing --proof-blob");
    assert!(
        !missing_out.status.success(),
        "`noble store index-nfd1 --proof-blob <missing>` MUST fail closed, stdout:\n{}",
        String::from_utf8_lossy(&missing_out.stdout)
    );
    let missing_stderr = String::from_utf8_lossy(&missing_out.stderr);
    assert!(
        missing_stderr.contains("E_STORE_INDEX_NFD1_PROOF_MISSING"),
        "expected E_STORE_INDEX_NFD1_PROOF_MISSING, got stderr:\n{missing_stderr}"
    );

    // 2. P1-9: `noble store reflect --commit-world-root` when `vein` is absent MUST fail closed!
    let store_offline_commit = root_tmp.join("store-offline-commit");
    let offline_commit = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&store_offline_commit)
        .arg("--commit-world-root")
        .arg("--json")
        .env("PATH", "/nonexistent-no-vein")
        .output()
        .expect("spawn offline noble store reflect --commit-world-root");
    assert!(
        !offline_commit.status.success(),
        "`noble store reflect --commit-world-root` without vein CA blob MUST fail closed, stdout:\n{}",
        String::from_utf8_lossy(&offline_commit.stdout)
    );
    let offline_stderr = String::from_utf8_lossy(&offline_commit.stderr);
    assert!(
        offline_stderr.contains("E_STORE_REFLECT_WORLD_COMMIT_FAILED"),
        "expected E_STORE_REFLECT_WORLD_COMMIT_FAILED, got stderr:\n{offline_stderr}"
    );

    // 3. P1-9: `noble store reflect --commit-world-root` against a tampered committed world store
    // MUST fail closed!
    let mut path_entries: Vec<PathBuf> = std::env::var_os("PATH")
        .map(|p| std::env::split_paths(&p).collect())
        .unwrap_or_default();
    if let Some(home) = std::env::var_os("HOME") {
        let local_bin = PathBuf::from(home).join(".local").join("bin");
        if !path_entries.iter().any(|p| p == &local_bin) {
            path_entries.push(local_bin);
        }
    }
    let joined_path = std::env::join_paths(&path_entries).expect("join PATH");
    let store_tampered = root_tmp.join("store-tampered-world");
    let ok_commit = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&store_tampered)
        .arg("--commit-world-root")
        .arg("--json")
        .env("PATH", &joined_path)
        .output()
        .expect("spawn initial noble store reflect --commit-world-root");
    assert!(
        ok_commit.status.success(),
        "initial reflect --commit-world-root failed: {}",
        String::from_utf8_lossy(&ok_commit.stderr)
    );
    let world_hex = fs::read_to_string(store_tampered.join("world_root.hex"))
        .expect("read world_root.hex")
        .trim()
        .to_string();
    let world_blob = store_tampered
        .join("blobs")
        .join(&world_hex[0..2])
        .join(&world_hex[2..4])
        .join(format!("{world_hex}.blob"));
    let mut bytes = fs::read(&world_blob).expect("read world root blob");
    bytes[0] ^= 0x01;
    fs::write(&world_blob, &bytes).expect("tamper world root blob");

    let tampered_commit = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&store_tampered)
        .arg("--commit-world-root")
        .arg("--json")
        .env("PATH", &joined_path)
        .output()
        .expect("spawn tampered noble store reflect --commit-world-root");
    assert!(
        !tampered_commit.status.success(),
        "tampered world root store MUST fail closed on reflect --commit-world-root, stdout:\n{}",
        String::from_utf8_lossy(&tampered_commit.stdout)
    );
    let tampered_stderr = String::from_utf8_lossy(&tampered_commit.stderr);
    assert!(
        tampered_stderr.contains("E_STORE_REFLECT_WORLD_COMMIT_FAILED"),
        "expected E_STORE_REFLECT_WORLD_COMMIT_FAILED on tampered store, got stderr:\n{tampered_stderr}"
    );

    let _ = fs::remove_dir_all(&root_tmp);
}
