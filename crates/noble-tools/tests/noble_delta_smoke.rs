#![forbid(unsafe_code)]
//! Smoke and adversarial negative-control tests for native `noble delta <encode|verify>`
//! (`NLD1` / `noble-lean-delta/v1` binary Merkle-delta CLI).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_verify_core::binary_delta_export::{
    E_DELTA_FORBIDDEN_AXIOM, E_DELTA_PAYLOAD_HASH_MISMATCH, NLD1_SCHEMA_ID,
};
use noble_verify_core::lean_kernel_nostd::E_KERNEL_UNKNOWN_CONST;
use noble_verify_core::ports::NOSTD_LEAN_KERNEL_ID;
use serde_json::Value;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("noble-delta-smoke-{label}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self(dir)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Minimal well-typed Lean 4.35 export:
/// `BaseTrue : Prop := ∀ (p : Prop), p -> p`
/// `BaseId : BaseTrue := fun (p : Prop) (h : p) => h`
const SYNTHETIC_BASE_NDJSON: &str = concat!(
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseTrue\"}}\n",
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"BaseId\"}}\n",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
    "{\"ie\":0,\"sort\":0}\n",
    "{\"ie\":1,\"bvar\":0}\n",
    "{\"ie\":2,\"bvar\":1}\n",
    "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":4,\"type\":1}}\n",
    "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":3,\"type\":0}}\n",
    "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}\n",
    "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":3,\"type\":0}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n",
    "{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n",
    "{\"thm\":{\"levelParams\":[],\"name\":2,\"type\":7,\"value\":6}}\n"
);

fn synthetic_full_valid_ndjson() -> String {
    format!(
        "{SYNTHETIC_BASE_NDJSON}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"DeltaThm\"}}}}\n\
{{\"ie\":8,\"const\":{{\"name\":2,\"us\":[]}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":5,\"type\":7,\"value\":8}}}}\n"
    )
}

fn synthetic_full_sorry_axiom_ndjson() -> String {
    format!(
        "{SYNTHETIC_BASE_NDJSON}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"sorryAx\"}}}}\n\
{{\"in\":6,\"str\":{{\"pre\":0,\"str\":\"DeltaForged\"}}}}\n\
{{\"axiom\":{{\"levelParams\":[],\"name\":5,\"type\":7}}}}\n\
{{\"ie\":8,\"const\":{{\"name\":5,\"us\":[]}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":6,\"type\":7,\"value\":8}}}}\n"
    )
}

#[test]
fn noble_delta_roundtrip_encode_and_sub_5ms_verify() {
    let dir = TempDirGuard::create("roundtrip");
    let base_path = dir.0.join("base.ndjson");
    let full_path = dir.0.join("full.ndjson");
    let delta_path = dir.0.join("proof.nld1");

    fs::write(&base_path, SYNTHETIC_BASE_NDJSON).expect("write base.ndjson");
    fs::write(&full_path, synthetic_full_valid_ndjson()).expect("write full.ndjson");

    let enc_out = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&base_path)
        .arg("--full")
        .arg(&full_path)
        .arg("--out")
        .arg(&delta_path)
        .arg("--json")
        .output()
        .expect("run noble delta encode");
    assert!(
        enc_out.status.success(),
        "noble delta encode failed: stderr={}",
        String::from_utf8_lossy(&enc_out.stderr)
    );
    let enc_doc: Value =
        serde_json::from_slice(&enc_out.stdout).expect("encode --json valid JSON");
    assert_eq!(enc_doc["ok"], Value::Bool(true));
    assert_eq!(enc_doc["schema"], Value::String(NLD1_SCHEMA_ID.to_string()));
    assert_eq!(enc_doc["execution_admitted"], Value::Bool(false));
    assert_eq!(enc_doc["base_decl_count"], Value::from(2u64));
    assert_eq!(enc_doc["delta_decl_count"], Value::from(1u64));

    let wire_len = fs::metadata(&delta_path)
        .expect("stat delta.nld1")
        .len();
    assert_eq!(enc_doc["delta_wire_bytes"], Value::from(wire_len));
    assert!(wire_len >= 96, "NLD1 wire must include 96-byte header");

    // Verify in JSON mode with --target-decl
    let ver_out = Command::new(noble_bin())
        .args(["delta", "verify", "--base"])
        .arg(&base_path)
        .arg("--delta")
        .arg(&delta_path)
        .args(["--target-decl", "DeltaThm", "--json"])
        .output()
        .expect("run noble delta verify");
    assert!(
        ver_out.status.success(),
        "noble delta verify failed: stderr={}",
        String::from_utf8_lossy(&ver_out.stderr)
    );
    let ver_doc: Value =
        serde_json::from_slice(&ver_out.stdout).expect("verify --json valid JSON");
    assert_eq!(ver_doc["ok"], Value::Bool(true));
    assert_eq!(ver_doc["schema"], Value::String(NLD1_SCHEMA_ID.to_string()));
    assert_eq!(
        ver_doc["trust_role"],
        Value::String("nostd_lean_kernel_delta_replay".to_string())
    );
    assert_eq!(
        ver_doc["kernel_id"],
        Value::String(NOSTD_LEAN_KERNEL_ID.to_string())
    );
    assert_eq!(ver_doc["execution_admitted"], Value::Bool(false));
    assert_eq!(
        ver_doc["target_decl"],
        Value::String("DeltaThm".to_string())
    );
    assert_eq!(ver_doc["base_closure_blake3"], enc_doc["base_closure_blake3"]);
    assert_eq!(
        ver_doc["delta_payload_blake3"],
        enc_doc["delta_payload_blake3"]
    );
    assert_eq!(ver_doc["base_decl_count"], Value::from(2u64));
    assert_eq!(ver_doc["delta_checked_decls"], Value::from(1u64));
    assert_eq!(ver_doc["delta_checked_theorems"], Value::from(1u64));
    assert_eq!(ver_doc["delta_wire_bytes"], Value::from(wire_len));

    let elapsed_ms = ver_doc["elapsed_ms"]
        .as_f64()
        .expect("elapsed_ms numeric field");
    assert!(
        elapsed_ms < 5.0,
        "NLD1 delta replay elapsed_ms must be < 5.0 ms (observed {elapsed_ms:.3} ms)"
    );

    // Verify human-readable text output mode also succeeds with honest label
    let text_out = Command::new(noble_bin())
        .args(["delta", "verify", "--base"])
        .arg(&base_path)
        .arg("--delta")
        .arg(&delta_path)
        .output()
        .expect("run noble delta verify text mode");
    assert!(text_out.status.success());
    let stdout = String::from_utf8_lossy(&text_out.stdout);
    assert!(stdout.contains("nostd_lean_kernel_delta_replay"));
    assert!(stdout.contains("execution_admitted=false"));

    // Missing --target-decl MUST fail closed with E_KERNEL_UNKNOWN_CONST
    let missing_out = Command::new(noble_bin())
        .args(["delta", "verify", "--base"])
        .arg(&base_path)
        .arg("--delta")
        .arg(&delta_path)
        .args(["--target-decl", "NonExistentTheorem", "--json"])
        .output()
        .expect("run noble delta verify with missing target decl");
    assert!(
        !missing_out.status.success(),
        "missing --target-decl MUST fail closed"
    );
    let missing_err = String::from_utf8_lossy(&missing_out.stderr);
    assert!(
        missing_err.contains(E_KERNEL_UNKNOWN_CONST),
        "expected {E_KERNEL_UNKNOWN_CONST}, got: {missing_err}"
    );
}

#[test]
fn noble_delta_rejects_1bit_tamper_and_forged_axiom_fail_closed() {
    let dir = TempDirGuard::create("tamper");
    let base_path = dir.0.join("base.ndjson");
    let full_path = dir.0.join("full.ndjson");
    let delta_path = dir.0.join("valid.nld1");
    let tampered_path = dir.0.join("tampered.nld1");

    fs::write(&base_path, SYNTHETIC_BASE_NDJSON).expect("write base.ndjson");
    fs::write(&full_path, synthetic_full_valid_ndjson()).expect("write full.ndjson");

    let enc = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&base_path)
        .arg("--full")
        .arg(&full_path)
        .arg("--out")
        .arg(&delta_path)
        .output()
        .expect("encode valid delta");
    assert!(enc.status.success());

    // Negative Control 1: 1-bit payload tamper MUST fail closed
    let mut tampered = fs::read(&delta_path).expect("read valid.nld1");
    let last_idx = tampered.len() - 1;
    tampered[last_idx] ^= 0x01;
    fs::write(&tampered_path, &tampered).expect("write tampered.nld1");

    let tamper_out = Command::new(noble_bin())
        .args(["delta", "verify", "--base"])
        .arg(&base_path)
        .arg("--delta")
        .arg(&tampered_path)
        .arg("--json")
        .output()
        .expect("verify tampered.nld1");
    assert!(
        !tamper_out.status.success(),
        "1-bit tampered NLD1 MUST fail closed"
    );
    let tamper_err = String::from_utf8_lossy(&tamper_out.stderr);
    assert!(
        tamper_err.contains(E_DELTA_PAYLOAD_HASH_MISMATCH),
        "expected {E_DELTA_PAYLOAD_HASH_MISMATCH}, got: {tamper_err}"
    );

    // Negative Control 2: Forged axiom (`sorryAx`) in delta MUST fail closed
    let forged_full_path = dir.0.join("forged_full.ndjson");
    let forged_delta_path = dir.0.join("forged.nld1");
    fs::write(&forged_full_path, synthetic_full_sorry_axiom_ndjson())
        .expect("write forged_full.ndjson");

    let enc_forged = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&base_path)
        .arg("--full")
        .arg(&forged_full_path)
        .arg("--out")
        .arg(&forged_delta_path)
        .output()
        .expect("encode forged delta");
    assert!(
        enc_forged.status.success(),
        "encoding untrusted forged delta fixture failed: {}",
        String::from_utf8_lossy(&enc_forged.stderr)
    );

    let forged_out = Command::new(noble_bin())
        .args(["delta", "verify", "--base"])
        .arg(&base_path)
        .arg("--delta")
        .arg(&forged_delta_path)
        .args(["--target-decl", "DeltaForged", "--json"])
        .output()
        .expect("verify forged.nld1");
    assert!(
        !forged_out.status.success(),
        "forged axiom delta MUST fail closed"
    );
    let forged_err = String::from_utf8_lossy(&forged_out.stderr);
    assert!(
        forged_err.contains(E_DELTA_FORBIDDEN_AXIOM),
        "expected {E_DELTA_FORBIDDEN_AXIOM}, got: {forged_err}"
    );
}

#[test]
fn noble_delta_rejects_symlinks_via_o_nofollow() {
    let dir = TempDirGuard::create("symlink");
    let base_real = dir.0.join("base.ndjson");
    let full_real = dir.0.join("full.ndjson");
    let delta_real = dir.0.join("proof.nld1");

    fs::write(&base_real, SYNTHETIC_BASE_NDJSON).expect("write base.ndjson");
    fs::write(&full_real, synthetic_full_valid_ndjson()).expect("write full.ndjson");

    let enc = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&base_real)
        .arg("--full")
        .arg(&full_real)
        .arg("--out")
        .arg(&delta_real)
        .output()
        .expect("encode baseline delta");
    assert!(enc.status.success());

    #[cfg(unix)]
    {
        let base_link = dir.0.join("base.link");
        let delta_link = dir.0.join("proof.link");
        let out_link = dir.0.join("out.link");
        std::os::unix::fs::symlink(&base_real, &base_link).expect("symlink base");
        std::os::unix::fs::symlink(&delta_real, &delta_link).expect("symlink delta");
        std::os::unix::fs::symlink(&delta_real, &out_link).expect("symlink out");

        // Symlink as --base on verify
        let out1 = Command::new(noble_bin())
            .args(["delta", "verify", "--base"])
            .arg(&base_link)
            .arg("--delta")
            .arg(&delta_real)
            .output()
            .expect("verify with symlinked --base");
        assert!(!out1.status.success());
        assert!(
            String::from_utf8_lossy(&out1.stderr).contains("E_NOBLE_SYMLINK_REJECTED"),
            "stderr={}",
            String::from_utf8_lossy(&out1.stderr)
        );

        // Symlink as --delta on verify
        let out2 = Command::new(noble_bin())
            .args(["delta", "verify", "--base"])
            .arg(&base_real)
            .arg("--delta")
            .arg(&delta_link)
            .output()
            .expect("verify with symlinked --delta");
        assert!(!out2.status.success());
        assert!(
            String::from_utf8_lossy(&out2.stderr).contains("E_NOBLE_SYMLINK_REJECTED"),
            "stderr={}",
            String::from_utf8_lossy(&out2.stderr)
        );

        // Symlink as --out on encode
        let out3 = Command::new(noble_bin())
            .args(["delta", "encode", "--base"])
            .arg(&base_real)
            .arg("--full")
            .arg(&full_real)
            .arg("--out")
            .arg(&out_link)
            .output()
            .expect("encode with symlinked --out");
        assert!(!out3.status.success());
        assert!(
            String::from_utf8_lossy(&out3.stderr).contains("E_NOBLE_SYMLINK_REJECTED"),
            "stderr={}",
            String::from_utf8_lossy(&out3.stderr)
        );
    }
}
