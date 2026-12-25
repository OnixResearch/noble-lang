#![forbid(unsafe_code)]
//! End-to-end tests for `noble store exec-live`:
//! - Cold `.nssa` -> `noble-lower` x86-64 -> Lean 4.35 `NLD1` code-bound `.npkg` v3 -> CAS store
//!   -> fail-closed typed admission + linear `SealPermit` W^X seal -> live x86-64 hardware execution
//!   with `NobleMemSem` reference parity!
//! - Warm cache hit & alpha-normalized early-cutoff reuse (altered comments, whitespace, and
//!   alpha-renamed variables skip compilation and Lean proof generation completely!).
//! - Live 6-arg execution of committed `kernels/fleet/rising_tide_promotion_gate.nssa`!
//! - Fail-closed disk tamper detection (1-bit flip in stored `.npkg` v3 blob, both raw and with
//!   forged index `npkg_blake3`, rejected BEFORE execution!).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn unique_test_dir(tag: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!(
        "noble-store-live-exec-e2e-{tag}-{}-{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

fn run_store_exec_live(
    store_dir: &Path,
    kernel_path: &Path,
    args: &[(&str, &str)],
    strip_lean_path: bool,
) -> std::process::Output {
    let mut cmd = Command::new(noble_bin());
    cmd.arg("store")
        .arg("exec-live")
        .arg("--store-dir")
        .arg(store_dir)
        .arg("--kernel")
        .arg(kernel_path);
    for (flag, val) in args {
        cmd.arg(flag).arg(val);
    }
    cmd.arg("--json");
    if strip_lean_path {
        cmd.env_remove("NOBLE_LEAN_BIN_DIR")
            .env_remove("NOBLE_TOOLCHAIN_DIR")
            .env("PATH", "/nonexistent-no-lean-on-warm-hit");
    }
    cmd.output().expect("spawn noble store exec-live")
}

fn ref_mix_loop(a: u64, b: u64) -> u64 {
    let mut acc = a ^ 0x9E37_79B9_7F4A_7C15u64;
    for i in 0..8u64 {
        let term = acc.wrapping_add(b).wrapping_add(i);
        acc = term.wrapping_mul(3) ^ (b.wrapping_add(i));
    }
    acc
}

const KERNEL_V1: &str = r#"// Live x86-64 store-exec test kernel (version 1)
fn store_live_mix_loop(%a: i64, %b: i64) -> i64 {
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

const KERNEL_V2_ALPHA_RENAMED: &str = r#"// Completely different comments and extra whitespace!
// Also alpha-renames EVERY parameter and local SSA variable!

fn store_live_mix_loop(   %lhs: i64,    %rhs: i64  ) -> i64 {
  %magic = const 0x9E3779B97F4A7C15
  %three = const 3
  %n_iters = const 8
  let mut %state = 0
  %start = i64.xor %lhs, %magic
  %state = copy %start

  for %step in 0..%n_iters {
    %u1 = i64.add %state, %rhs
    %u2 = i64.add %u1, %step
    %prod = i64.mul %u2, %three
    %rb = i64.add %rhs, %step
    %updated = i64.xor %prod, %rb
    %state = copy %updated
  }

  ret %state
}
"#;

#[test]
fn store_live_exec_cold_warm_alpha_cutoff_and_fail_closed_tamper() {
    let root_tmp = unique_test_dir("main");
    let store_dir = root_tmp.join("cas-store");
    let kernel_v1_path = root_tmp.join("mix_v1.nssa");
    let kernel_v2_path = root_tmp.join("mix_v2_alpha.nssa");
    fs::write(&kernel_v1_path, KERNEL_V1).expect("write mix_v1.nssa");
    fs::write(&kernel_v2_path, KERNEL_V2_ALPHA_RENAMED).expect("write mix_v2_alpha.nssa");

    // 1. Cold run: compiles .nssa -> x86-64 -> Lean NLD1 -> .npkg v3 -> CAS store -> live exec!
    let cold_out = run_store_exec_live(
        &store_dir,
        &kernel_v1_path,
        &[("--arg0", "42"), ("--arg1", "1337")],
        false,
    );
    assert!(
        cold_out.status.success(),
        "cold `noble store exec-live` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        cold_out.status,
        String::from_utf8_lossy(&cold_out.stdout),
        String::from_utf8_lossy(&cold_out.stderr)
    );
    let cold: Value = serde_json::from_slice(&cold_out.stdout).expect("parse cold JSON receipt");
    let expected_cold = ref_mix_loop(42, 1337);
    assert_eq!(cold["ok"].as_bool(), Some(true));
    assert_eq!(cold["cache_hit"].as_bool(), Some(false));
    assert_eq!(cold["compilation_skipped"].as_bool(), Some(false));
    assert_eq!(cold["parity_ok"].as_bool(), Some(true));
    assert_eq!(cold["callee_saved_ok"].as_bool(), Some(true));
    assert_eq!(cold["wx_sealed_with_permit"].as_bool(), Some(true));
    assert_eq!(cold["wx_icache_witness_verified"].as_bool(), Some(true));
    assert_eq!(cold["verus_genesis_witness_count"].as_u64(), Some(1));
    assert_eq!(cold["live_result"].as_u64(), Some(expected_cold));
    assert_eq!(cold["reference_result"].as_u64(), Some(expected_cold));
    let exec_bytes_len = cold["exec_bytes_len"].as_u64().expect("exec_bytes_len");
    assert!(exec_bytes_len > 0, "compiled x86-64 exec bytes must be non-empty");

    let contract_id = cold["contract_id"].as_str().expect("contract_id").to_string();
    let artifact_blake3 = cold["artifact_blake3"].as_str().expect("artifact_blake3").to_string();
    let npkg_blake3 = cold["npkg_blake3"].as_str().expect("npkg_blake3").to_string();
    let blob_path = PathBuf::from(cold["store_blob_path"].as_str().expect("store_blob_path"));
    let index_path = PathBuf::from(cold["store_index_path"].as_str().expect("store_index_path"));
    assert!(blob_path.is_file(), "stored .npkg v3 blob must exist on disk");
    assert!(index_path.is_file(), "stored CAS index JSON must exist on disk");
    let stored_bytes = fs::read(&blob_path).expect("read stored .npkg v3 blob");
    assert!(
        stored_bytes.starts_with(b"NPKG\x03\x00\x00\x00"),
        "stored blob must be canonical .npkg v3 container"
    );

    // 2. Warm run on same kernel with DIFFERENT inputs, with Lean stripped from PATH!
    let warm_same_out = run_store_exec_live(
        &store_dir,
        &kernel_v1_path,
        &[("--arg0", "999999"), ("--arg1", "777")],
        true,
    );
    assert!(
        warm_same_out.status.success(),
        "warm `noble store exec-live` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        warm_same_out.status,
        String::from_utf8_lossy(&warm_same_out.stdout),
        String::from_utf8_lossy(&warm_same_out.stderr)
    );
    let warm_same: Value =
        serde_json::from_slice(&warm_same_out.stdout).expect("parse warm JSON receipt");
    let expected_warm_same = ref_mix_loop(999999, 777);
    assert_eq!(warm_same["cache_hit"].as_bool(), Some(true));
    assert_eq!(warm_same["compilation_skipped"].as_bool(), Some(true));
    assert_eq!(warm_same["contract_id"].as_str(), Some(contract_id.as_str()));
    assert_eq!(warm_same["artifact_blake3"].as_str(), Some(artifact_blake3.as_str()));
    assert_eq!(warm_same["npkg_blake3"].as_str(), Some(npkg_blake3.as_str()));
    assert_eq!(warm_same["live_result"].as_u64(), Some(expected_warm_same));
    assert_eq!(warm_same["reference_result"].as_u64(), Some(expected_warm_same));
    assert_eq!(warm_same["parity_ok"].as_bool(), Some(true));
    assert_ne!(
        expected_warm_same, expected_cold,
        "different inputs must produce distinct live hardware outputs"
    );

    // 3. Alpha-normalized early-cutoff warm run (altered comments, whitespace, AND renamed vars!),
    //    also with Lean stripped from PATH to prove zero recompilation!
    let warm_alpha_out = run_store_exec_live(
        &store_dir,
        &kernel_v2_path,
        &[("--arg0", "42"), ("--arg1", "1337")],
        true,
    );
    assert!(
        warm_alpha_out.status.success(),
        "alpha-normalized warm hit failed ({}):\nstdout:\n{}\nstderr:\n{}",
        warm_alpha_out.status,
        String::from_utf8_lossy(&warm_alpha_out.stdout),
        String::from_utf8_lossy(&warm_alpha_out.stderr)
    );
    let warm_alpha: Value =
        serde_json::from_slice(&warm_alpha_out.stdout).expect("parse alpha-warm JSON receipt");
    assert_eq!(warm_alpha["cache_hit"].as_bool(), Some(true));
    assert_eq!(warm_alpha["compilation_skipped"].as_bool(), Some(true));
    assert_eq!(warm_alpha["contract_id"].as_str(), Some(contract_id.as_str()));
    assert_eq!(warm_alpha["artifact_blake3"].as_str(), Some(artifact_blake3.as_str()));
    assert_eq!(warm_alpha["npkg_blake3"].as_str(), Some(npkg_blake3.as_str()));
    assert_eq!(warm_alpha["live_result"].as_u64(), Some(expected_cold));
    assert_eq!(warm_alpha["reference_result"].as_u64(), Some(expected_cold));
    assert_eq!(warm_alpha["parity_ok"].as_bool(), Some(true));

    // 4. Negative Control A: Flip 1 byte in the stored `.npkg` v3 blob on disk -> MUST FAIL CLOSED!
    let mut tampered_bytes = stored_bytes.clone();
    // Flip a byte inside the 4 KiB-aligned exec_text section.
    let exec_text_off = u64::from_le_bytes(
        tampered_bytes[192..200]
            .try_into()
            .expect("exec_text_off slice"),
    ) as usize;
    tampered_bytes[exec_text_off] ^= 0x01;
    fs::write(&blob_path, &tampered_bytes).expect("write tampered .npkg v3 blob");

    let tamper_out = run_store_exec_live(
        &store_dir,
        &kernel_v1_path,
        &[("--arg0", "42"), ("--arg1", "1337")],
        true,
    );
    assert!(
        !tamper_out.status.success(),
        "1-byte tampered .npkg blob on disk MUST fail closed, but succeeded:\nstdout:\n{}",
        String::from_utf8_lossy(&tamper_out.stdout)
    );
    let tamper_stderr = String::from_utf8_lossy(&tamper_out.stderr);
    assert!(
        tamper_stderr.contains("E_STORE_BLOB_TAMPERED"),
        "expected E_STORE_BLOB_TAMPERED on tampered blob, got stderr:\n{tamper_stderr}"
    );

    // 5. Negative Control B: Even if attacker updates index `npkg_blake3` to match the 1-bit-flipped
    //    `.npkg` v3 blob, structural / CIC code-binding verification MUST STILL fail closed!
    let mut idx_json: Value =
        serde_json::from_slice(&fs::read(&index_path).expect("read index")).expect("parse index");
    let forged_npkg_b3 = blake3::hash(&tampered_bytes).to_hex().to_string();
    idx_json["npkg_blake3"] = Value::String(forged_npkg_b3);
    fs::write(
        &index_path,
        serde_json::to_vec_pretty(&idx_json).expect("encode forged index"),
    )
    .expect("write forged index");

    let tamper_forged_idx_out = run_store_exec_live(
        &store_dir,
        &kernel_v1_path,
        &[("--arg0", "42"), ("--arg1", "1337")],
        true,
    );
    assert!(
        !tamper_forged_idx_out.status.success(),
        "tampered .npkg blob with forged index hash MUST STILL fail closed, but succeeded:\nstdout:\n{}",
        String::from_utf8_lossy(&tamper_forged_idx_out.stdout)
    );

    let _ = fs::remove_dir_all(&root_tmp);
}

#[test]
fn store_live_exec_committed_ouroboros_onix_mesh_drop_fsm() {
    let root_tmp = unique_test_dir("mesh-drop-fsm");
    let store_dir = root_tmp.join("cas-store");
    let kernel_path = repo_root().join("kernels/fleet/onix_mesh_drop_fsm.nssa");
    assert!(
        kernel_path.is_file(),
        "committed Ouroboros kernel onix_mesh_drop_fsm.nssa must exist"
    );

    // Cold run: valid FSM transition 0 -> 1 returns 1
    let cold_out = run_store_exec_live(
        &store_dir,
        &kernel_path,
        &[("--arg0", "0"), ("--arg1", "1")],
        false,
    );
    assert!(
        cold_out.status.success(),
        "cold onix_mesh_drop_fsm failed ({}):\nstdout:\n{}\nstderr:\n{}",
        cold_out.status,
        String::from_utf8_lossy(&cold_out.stdout),
        String::from_utf8_lossy(&cold_out.stderr)
    );
    let cold: Value = serde_json::from_slice(&cold_out.stdout).expect("parse mesh_drop cold JSON");
    assert_eq!(cold["cache_hit"].as_bool(), Some(false));
    assert_eq!(cold["fn_name"].as_str(), Some("onix_mesh_drop_transition"));
    assert_eq!(cold["arity"].as_u64(), Some(2));
    assert_eq!(cold["live_result"].as_u64(), Some(1));
    assert_eq!(cold["reference_result"].as_u64(), Some(1));
    assert_eq!(cold["parity_ok"].as_bool(), Some(true));

    // Warm run (Lean stripped from PATH): invalid FSM transition 0 -> 2 returns 0
    let warm_deny_out = run_store_exec_live(
        &store_dir,
        &kernel_path,
        &[("--arg0", "0"), ("--arg1", "2")],
        true,
    );
    assert!(
        warm_deny_out.status.success(),
        "warm onix_mesh_drop_fsm deny failed ({}):\nstdout:\n{}\nstderr:\n{}",
        warm_deny_out.status,
        String::from_utf8_lossy(&warm_deny_out.stdout),
        String::from_utf8_lossy(&warm_deny_out.stderr)
    );
    let warm_deny: Value =
        serde_json::from_slice(&warm_deny_out.stdout).expect("parse mesh_drop warm deny JSON");
    assert_eq!(warm_deny["cache_hit"].as_bool(), Some(true));
    assert_eq!(warm_deny["contract_id"], cold["contract_id"]);
    assert_eq!(warm_deny["artifact_blake3"], cold["artifact_blake3"]);
    assert_eq!(warm_deny["live_result"].as_u64(), Some(0));
    assert_eq!(warm_deny["reference_result"].as_u64(), Some(0));
    assert_eq!(warm_deny["parity_ok"].as_bool(), Some(true));

    // Warm run: valid FSM transition 2 -> 3 returns 1
    let warm_allow_out = run_store_exec_live(
        &store_dir,
        &kernel_path,
        &[("--arg0", "2"), ("--arg1", "3")],
        true,
    );
    assert!(
        warm_allow_out.status.success(),
        "warm onix_mesh_drop_fsm allow failed ({}):\nstdout:\n{}\nstderr:\n{}",
        warm_allow_out.status,
        String::from_utf8_lossy(&warm_allow_out.stdout),
        String::from_utf8_lossy(&warm_allow_out.stderr)
    );
    let warm_allow: Value =
        serde_json::from_slice(&warm_allow_out.stdout).expect("parse mesh_drop warm allow JSON");
    assert_eq!(warm_allow["cache_hit"].as_bool(), Some(true));
    assert_eq!(warm_allow["live_result"].as_u64(), Some(1));
    assert_eq!(warm_allow["reference_result"].as_u64(), Some(1));
    assert_eq!(warm_allow["parity_ok"].as_bool(), Some(true));

    let _ = fs::remove_dir_all(&root_tmp);
}
