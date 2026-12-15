#![forbid(unsafe_code)]
//! Smoke and negative-control tests for interactive sub-50ms `noble check <file.nssa> [--json]`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_verify_core::recipe::compute_alpha_canonical_ssa_blake3;
use serde_json::Value;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("noble-check-smoke-{label}-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn noble_check_real_chacha20_and_levenshtein_kernels_under_50ms() {
    let root = repo_root();
    let chacha = root.join("kernels/crypto/chacha20_block.nssa");
    let levenshtein = root.join("kernels/search/levenshtein.nssa");

    for (path, expected_fn) in [
        (&chacha, "rfc8439_chacha20_exec"),
        (&levenshtein, "noble_levenshtein"),
    ] {
        let src = fs::read_to_string(path).expect("read kernel .nssa");
        let expected_ssa_b3 = compute_alpha_canonical_ssa_blake3(&src);

        // Warmup once so page cache / binary loader noise is minimal, then measure interactive latency
        let _ = Command::new(noble_bin())
            .arg("check")
            .arg(path)
            .arg("--json")
            .output()
            .expect("warmup noble check");

        let t0 = Instant::now();
        let out = Command::new(noble_bin())
            .arg("check")
            .arg(path)
            .arg("--json")
            .output()
            .expect("run noble check");
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

        assert!(
            out.status.success(),
            "noble check failed on {}: stderr={}",
            path.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            wall_ms < 50.0,
            "noble check on {} took {wall_ms:.2} ms (limit < 50 ms)",
            path.display()
        );

        let doc: Value =
            serde_json::from_slice(&out.stdout).expect("noble check --json valid JSON");
        assert_eq!(doc["ok"], Value::Bool(true));
        assert_eq!(
            doc["trust_role"],
            Value::String("static_preflight_only".to_string())
        );
        assert_eq!(doc["execution_admitted"], Value::Bool(false));
        assert_eq!(doc["proof_replayed"], Value::Bool(false));
        assert_eq!(doc["fn_name"], Value::String(expected_fn.to_string()));
        assert_eq!(doc["whole_input_exhausted"], Value::Bool(true));
        assert_eq!(doc["definite_assignment_ok"], Value::Bool(true));
        assert_eq!(doc["linearity_ok"], Value::Bool(true));
        assert_eq!(doc["ssa_blake3"], Value::String(expected_ssa_b3));
        assert_eq!(doc["ct_hazard_count"], Value::from(0u64));
        assert!(
            doc["elapsed_ms"].as_f64().unwrap_or(999.0) < 50.0,
            "internal elapsed_ms exceeded 50ms"
        );
    }

    // Verify human-readable text mode also succeeds and prints honest label
    let text_out = Command::new(noble_bin())
        .arg("check")
        .arg(&chacha)
        .output()
        .expect("run noble check text mode");
    assert!(text_out.status.success());
    let stdout = String::from_utf8_lossy(&text_out.stdout);
    assert!(stdout.contains("static_preflight_only"));
    assert!(stdout.contains("execution_admitted=false"));
    assert!(stdout.contains("rfc8439_chacha20_exec"));
}

#[test]
fn noble_check_rejects_malformed_nssa_fail_closed_with_line_column() {
    let dir = fresh_temp_dir("malformed");

    let cases: [(&str, &str, &str); 4] = [
        (
            "trailing.nssa",
            "fn ok(%a: i64) -> i64 {\n  ret %a\n}\nfn smuggled(%b: i64) -> i64 {\n  ret %b\n}\n",
            "E_SW_TRAILING_SOURCE",
        ),
        (
            "uninit.nssa",
            "fn bad_uninit(%a: i64) -> i64 {\n  %x = i64.add %a, %ghost\n  ret %x\n}\n",
            "E_SW_UNINIT_VAR",
        ),
        (
            "missing_ret.nssa",
            "fn no_ret(%a: i64) -> i64 {\n  %c1 = const 1\n  %x = i64.add %a, %c1\n}\n",
            "E_SW_PARSE",
        ),
        (
            "break_outside.nssa",
            "fn bad_break(%a: i64) -> i64 {\n  break_if %a\n  ret %a\n}\n",
            "E_SW_BREAK_OUTSIDE_LOOP",
        ),
    ];

    for (name, src, expected_code) in cases {
        let p = dir.join(name);
        fs::write(&p, src).expect("write malformed fixture");
        let out = Command::new(noble_bin())
            .arg("check")
            .arg(&p)
            .arg("--json")
            .output()
            .expect("run noble check on malformed fixture");
        assert!(
            !out.status.success(),
            "malformed fixture {name} MUST fail closed"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(expected_code),
            "expected error code {expected_code} for {name}, got: {stderr}"
        );
        assert!(
            stderr.contains("line "),
            "expected line/column diagnostic for {name}, got: {stderr}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn noble_check_rejects_symlink_via_o_nofollow() {
    let dir = fresh_temp_dir("symlink");
    let real_file = dir.join("real.nssa");
    let link_file = dir.join("link.nssa");
    fs::write(&real_file, "fn id(%x: i64) -> i64 {\n  ret %x\n}\n").expect("write real.nssa");

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&real_file, &link_file).expect("create symlink");
        let out = Command::new(noble_bin())
            .arg("check")
            .arg(&link_file)
            .arg("--json")
            .output()
            .expect("run noble check on symlink");
        assert!(!out.status.success(), "symlink MUST be rejected fail-closed");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("E_NOBLE_SYMLINK_REJECTED"),
            "expected E_NOBLE_SYMLINK_REJECTED, got: {stderr}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn noble_check_detects_ct_and_unbounded_loop_hazards_with_hints() {
    let dir = fresh_temp_dir("hazards");
    let p = dir.join("leaky.nssa");
    let src = "\
// @contract.ct public(buf, n) secret(key)
@pre readable_const 0 256
fn leaky(buf.u8 %buf, %key: i64, %n: i64) -> i64 {
  %m255 = const 255
  %idx = i64.and %key, %m255
  %tbl = buf.load.u8 %buf, %idx
  let mut %acc = copy %tbl
  if %key {
    %acc = i64.add %acc, %tbl
  }
  for %i in 0..%n {
    %acc = i64.add %acc, %i
  }
  ret %acc
}
";
    fs::write(&p, src).expect("write leaky.nssa");
    let out = Command::new(noble_bin())
        .arg("check")
        .arg(&p)
        .arg("--json")
        .output()
        .expect("run noble check on leaky.nssa");
    assert!(
        out.status.success(),
        "syntactically valid .nssa with CT/loop hazards should return structured JSON audit: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(doc["trust_role"], Value::String("static_preflight_only".to_string()));
    assert_eq!(doc["execution_admitted"], Value::Bool(false));
    assert_eq!(doc["ct_policy_declared"], Value::Bool(true));
    assert!(doc["ct_hazard_count"].as_u64().unwrap_or(0) >= 2);
    assert!(doc["loop_hazard_count"].as_u64().unwrap_or(0) >= 1);

    let hazards = doc["hazards"].as_array().expect("hazards array");
    let codes: Vec<&str> = hazards
        .iter()
        .filter_map(|h| h["code"].as_str())
        .collect();
    assert!(codes.contains(&"H_CT_SECRET_TABLE_LOOKUP"), "codes={codes:?}");
    assert!(codes.contains(&"H_CT_SECRET_BRANCH"), "codes={codes:?}");
    assert!(codes.contains(&"H_LOOP_UNBOUNDED_PARAM"), "codes={codes:?}");
    for h in hazards {
        assert!(!h["hint"].as_str().unwrap_or("").is_empty(), "every hazard must include an actionable hint");
        assert!(h["line"].as_u64().unwrap_or(0) > 0);
    }

    let _ = fs::remove_dir_all(&dir);
}
