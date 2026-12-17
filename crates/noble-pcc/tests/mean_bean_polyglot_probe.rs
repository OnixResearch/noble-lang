#![forbid(unsafe_code)]
//! Polyglot 4th-Kernel (`paul-snively/mean-bean`) Wrapper & Hygiene Integration Tests.
//!
//! Validates fail-closed behavior of `cargo xtask verify-mean-bean-4th-kernel`
//! (`xtask/src/lean_checks.rs`) and enforces zero host-local paths across both
//! `xtask/src/lean_checks.rs` and `docs/mean-bean-polyglot-4th-kernel.md`.

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

const EXPECTED_SCHEMA: &str = "noble-mean-bean-4th-kernel/v1";
const MINIMAL_VALID_NDJSON: &str = concat!(
    "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},",
    "\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.35.0\"}}}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n"
);

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempProbeDir {
    path: PathBuf,
}

impl TempProbeDir {
    fn create(label: &str) -> Self {
        let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("noble-mean-bean-probe-{label}-{pid}-{seq}"));
        if dir.exists() {
            let _ = fs::remove_dir_all(&dir);
        }
        fs::create_dir_all(&dir).expect("create ephemeral probe test dir");
        Self { path: dir }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempProbeDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn lean_checks_source_path() -> PathBuf {
    repo_root().join("xtask/src/lean_checks.rs")
}

fn report_doc_path() -> PathBuf {
    repo_root().join("docs/mean-bean-polyglot-4th-kernel.md")
}

fn xtask_binary_path() -> &'static Path {
    static XTASK_BIN: OnceLock<PathBuf> = OnceLock::new();
    XTASK_BIN
        .get_or_init(|| {
            let current = std::env::current_exe().expect("locate current test executable");
            let profile_dir = current
                .parent()
                .and_then(Path::parent)
                .expect("target/<profile> directory");
            let is_release = profile_dir
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n == "release");

            let mut build = Command::new(env!("CARGO"));
            build
                .current_dir(repo_root())
                .args(["build", "--offline", "--package", "xtask", "--bin", "xtask"]);
            if is_release {
                build.arg("--release");
            }
            let out = build.output().expect("build xtask binary for probe tests");
            assert!(
                out.status.success(),
                "cargo build --offline -p xtask failed:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            let bin = profile_dir.join(format!("xtask{}", std::env::consts::EXE_SUFFIX));
            assert!(
                bin.is_file(),
                "compiled xtask binary not found at {}",
                bin.display()
            );
            bin
        })
        .as_path()
}

fn write_executable_script(path: &Path, body: &str) {
    fs::write(path, body).expect("write mock executable script");
    #[cfg(unix)]
    {
        fs::set_permissions(path, fs::Permissions::from_mode(0o755))
            .expect("chmod +x mock executable script");
    }
}

fn compute_sha256_hex(path: &Path) -> String {
    let out = Command::new("sha256sum")
        .arg(path)
        .output()
        .expect("run sha256sum on mock binary");
    assert!(out.status.success(), "sha256sum must succeed");
    let stdout = String::from_utf8(out.stdout).expect("utf-8 sha256sum output");
    stdout
        .split_whitespace()
        .next()
        .expect("sha256 digest field")
        .to_ascii_lowercase()
}

fn run_wrapper(args: &[&str], extra_env: &[(&str, &str)]) -> (Option<i32>, serde_json::Value) {
    let mut cmd = Command::new(xtask_binary_path());
    cmd.arg("verify-mean-bean-4th-kernel")
        .args(args)
        .env_remove("NOBLE_BEAN_BIN")
        .env_remove("NOBLE_MEAN_BIN");
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd
        .output()
        .expect("execute xtask verify-mean-bean-4th-kernel");
    let stdout = String::from_utf8(out.stdout).expect("wrapper stdout must be UTF-8");
    let stderr = String::from_utf8(out.stderr).expect("wrapper stderr must be UTF-8");
    let parsed: serde_json::Value = serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
        panic!("wrapper must emit valid JSON on stdout (parse err={e}); stdout=`{stdout}` stderr=`{stderr}`")
    });
    assert_eq!(
        parsed.get("schema").and_then(serde_json::Value::as_str),
        Some(EXPECTED_SCHEMA),
        "unexpected JSON schema in wrapper output: {parsed}"
    );
    (out.status.code(), parsed)
}

#[test]
fn wrapper_rejects_missing_binary_fail_closed() {
    let tmp = TempProbeDir::create("missing-bin");
    let ndjson = tmp.path().join("valid.ndjson");
    fs::write(&ndjson, MINIMAL_VALID_NDJSON).expect("write valid ndjson");
    let expected_b3 = blake3::hash(MINIMAL_VALID_NDJSON.as_bytes())
        .to_hex()
        .to_string();
    let missing_bin = tmp.path().join("does-not-exist-bean");

    let ndjson_str = ndjson.to_str().expect("utf-8 ndjson path");
    let missing_str = missing_bin.to_str().expect("utf-8 missing bin path");

    // Explicit --bean-bin pointing to a nonexistent path fails closed.
    let (code, json) = run_wrapper(&["--ndjson", ndjson_str, "--bean-bin", missing_str], &[]);
    assert_ne!(code, Some(0), "missing binary must exit non-zero");
    assert_eq!(json["passed"], serde_json::json!(false));
    assert_eq!(json["verdict"], serde_json::json!("missing_binary"));
    assert_eq!(json["kernel"], serde_json::json!("ocaml-bean"));
    assert_eq!(json["ndjson_blake3"], serde_json::json!(expected_b3));

    // Omitting --bean-bin with empty env vars also fails closed.
    let (code_env, json_env) = run_wrapper(&["--ndjson", ndjson_str], &[]);
    assert_ne!(code_env, Some(0), "unset binary must exit non-zero");
    assert_eq!(json_env["passed"], serde_json::json!(false));
    assert_eq!(json_env["verdict"], serde_json::json!("missing_binary"));
}

#[test]
fn wrapper_rejects_wrong_and_malformed_expected_sha256_fail_closed() {
    let tmp = TempProbeDir::create("bad-sha256");
    let ndjson = tmp.path().join("valid.ndjson");
    fs::write(&ndjson, MINIMAL_VALID_NDJSON).expect("write valid ndjson");
    let mock_bin = tmp.path().join("bean");
    write_executable_script(&mock_bin, "#!/usr/bin/env bash\nexit 0\n");
    let actual_sha = compute_sha256_hex(&mock_bin);

    let ndjson_str = ndjson.to_str().expect("utf-8 ndjson path");
    let bin_str = mock_bin.to_str().expect("utf-8 mock bin path");

    // 1. Valid 64-hex pin that does not match actual binary SHA-256.
    let wrong_sha = "0000000000000000000000000000000000000000000000000000000000000000";
    assert_ne!(actual_sha, wrong_sha);
    let (code, json) = run_wrapper(
        &[
            "--ndjson",
            ndjson_str,
            "--bean-bin",
            bin_str,
            "--expected-sha256",
            wrong_sha,
        ],
        &[],
    );
    assert_ne!(code, Some(0), "wrong SHA-256 pin must exit non-zero");
    assert_eq!(json["passed"], serde_json::json!(false));
    assert_eq!(json["verdict"], serde_json::json!("sha256_mismatch"));
    assert_eq!(json["binary_sha256"], serde_json::json!(actual_sha));

    // 2. Non-hex / short --expected-sha256 fails closed.
    let (code_fmt, json_fmt) = run_wrapper(
        &[
            "--ndjson",
            ndjson_str,
            "--bean-bin",
            bin_str,
            "--expected-sha256",
            "not-a-valid-sha256",
        ],
        &[],
    );
    assert_ne!(code_fmt, Some(0), "malformed SHA-256 pin must exit non-zero");
    assert_eq!(json_fmt["passed"], serde_json::json!(false));
    assert_eq!(json_fmt["verdict"], serde_json::json!("invalid_sha256_pin"));
}

#[test]
fn wrapper_rejects_malformed_and_empty_ndjson_fail_closed() {
    let tmp = TempProbeDir::create("bad-ndjson");
    let mock_bin = tmp.path().join("bean");
    write_executable_script(&mock_bin, "#!/usr/bin/env bash\nexit 0\n");
    let bin_str = mock_bin.to_str().expect("utf-8 mock bin path");

    // 1. Truncated JSON syntax error.
    let bad_json = tmp.path().join("truncated.ndjson");
    fs::write(&bad_json, "{\"meta\":{\"format\":\n").expect("write truncated ndjson");
    let (code1, json1) = run_wrapper(
        &[
            "--ndjson",
            bad_json.to_str().expect("utf-8 path"),
            "--bean-bin",
            bin_str,
        ],
        &[],
    );
    assert_ne!(code1, Some(0), "truncated NDJSON must exit non-zero");
    assert_eq!(json1["passed"], serde_json::json!(false));
    assert_eq!(json1["verdict"], serde_json::json!("malformed_ndjson"));

    // 2. Non-object JSON record (array instead of object).
    let non_obj = tmp.path().join("array.ndjson");
    fs::write(&non_obj, "[1, 2, 3]\n").expect("write non-object ndjson");
    let (code2, json2) = run_wrapper(
        &[
            "--ndjson",
            non_obj.to_str().expect("utf-8 path"),
            "--bean-bin",
            bin_str,
        ],
        &[],
    );
    assert_ne!(code2, Some(0), "non-object NDJSON line must exit non-zero");
    assert_eq!(json2["passed"], serde_json::json!(false));
    assert_eq!(json2["verdict"], serde_json::json!("malformed_ndjson"));

    // 3. Empty file.
    let empty_file = tmp.path().join("empty.ndjson");
    fs::write(&empty_file, "").expect("write empty ndjson");
    let (code3, json3) = run_wrapper(
        &[
            "--ndjson",
            empty_file.to_str().expect("utf-8 path"),
            "--bean-bin",
            bin_str,
        ],
        &[],
    );
    assert_ne!(code3, Some(0), "empty NDJSON must exit non-zero");
    assert_eq!(json3["passed"], serde_json::json!(false));
    assert_eq!(json3["verdict"], serde_json::json!("malformed_ndjson"));
}

#[test]
fn wrapper_propagates_accept_reject_decline_and_mean_env_fallback() {
    let tmp = TempProbeDir::create("verdicts");
    let ndjson = tmp.path().join("valid.ndjson");
    fs::write(&ndjson, MINIMAL_VALID_NDJSON).expect("write valid ndjson");
    let expected_b3 = blake3::hash(MINIMAL_VALID_NDJSON.as_bytes())
        .to_hex()
        .to_string();
    let ndjson_str = ndjson.to_str().expect("utf-8 ndjson path");

    // 1. Accept (exit 0) with exact SHA-256 pin.
    let accept_bin = tmp.path().join("bean");
    write_executable_script(&accept_bin, "#!/usr/bin/env bash\nexit 0\n");
    let accept_sha = compute_sha256_hex(&accept_bin);
    let (c_acc, j_acc) = run_wrapper(
        &[
            "--ndjson",
            ndjson_str,
            "--bean-bin",
            accept_bin.to_str().expect("utf-8 path"),
            "--expected-sha256",
            &accept_sha,
        ],
        &[],
    );
    assert_eq!(c_acc, Some(0), "accept must exit 0");
    assert_eq!(j_acc["passed"], serde_json::json!(true));
    assert_eq!(j_acc["verdict"], serde_json::json!("accepted"));
    assert_eq!(j_acc["exit_code"], serde_json::json!(0));
    assert_eq!(j_acc["binary_sha256"], serde_json::json!(accept_sha));
    assert_eq!(j_acc["ndjson_blake3"], serde_json::json!(expected_b3));
    assert!(j_acc["elapsed_ms"].as_u64().is_some());

    // 2. Reject (exit 1) fails closed.
    let reject_bin = tmp.path().join("bean-reject");
    write_executable_script(
        &reject_bin,
        "#!/usr/bin/env bash\necho 'bean: rejected: body type mismatch (at line 20)' >&2\nexit 1\n",
    );
    let (c_rej, j_rej) = run_wrapper(
        &[
            "--ndjson",
            ndjson_str,
            "--bean-bin",
            reject_bin.to_str().expect("utf-8 path"),
        ],
        &[],
    );
    assert_eq!(c_rej, Some(1), "rejected proof must exit 1");
    assert_eq!(j_rej["passed"], serde_json::json!(false));
    assert_eq!(j_rej["verdict"], serde_json::json!("rejected"));
    assert_eq!(j_rej["exit_code"], serde_json::json!(1));
    assert!(j_rej["reason"]
        .as_str()
        .expect("reason string")
        .contains("body type mismatch"));

    // 3. Decline (exit 2) fails closed (declined is NEVER accepted).
    let decline_bin = tmp.path().join("bean-decline");
    write_executable_script(
        &decline_bin,
        "#!/usr/bin/env bash\necho 'bean: declined: literal application of Nat.pow' >&2\nexit 2\n",
    );
    let (c_dec, j_dec) = run_wrapper(
        &[
            "--ndjson",
            ndjson_str,
            "--bean-bin",
            decline_bin.to_str().expect("utf-8 path"),
        ],
        &[],
    );
    assert_eq!(c_dec, Some(2), "declined proof must exit 2");
    assert_eq!(j_dec["passed"], serde_json::json!(false));
    assert_eq!(j_dec["verdict"], serde_json::json!("declined"));
    assert_eq!(j_dec["exit_code"], serde_json::json!(2));

    // 4. NOBLE_MEAN_BIN fallback auto-labels kernel as `ocaml-mean`.
    let mean_bin = tmp.path().join("mean");
    write_executable_script(&mean_bin, "#!/usr/bin/env bash\nexit 0\n");
    let (c_mean, j_mean) = run_wrapper(
        &["--ndjson", ndjson_str],
        &[("NOBLE_MEAN_BIN", mean_bin.to_str().expect("utf-8 path"))],
    );
    assert_eq!(c_mean, Some(0), "mean env fallback accept must exit 0");
    assert_eq!(j_mean["passed"], serde_json::json!(true));
    assert_eq!(j_mean["kernel"], serde_json::json!("ocaml-mean"));
}

#[test]
fn docs_and_wrapper_have_zero_host_local_paths_and_required_contracts() {
    let source_path = lean_checks_source_path();
    let doc_path = report_doc_path();

    let source_text = fs::read_to_string(&source_path).expect("read xtask/src/lean_checks.rs");
    let doc_text = fs::read_to_string(&doc_path).expect("read mean-bean-polyglot-4th-kernel.md");

    let forbidden_prefixes = ["/home/", "/Users/", "/users/", "/tmp/"];
    for &(label, text) in &[
        ("xtask/src/lean_checks.rs", source_text.as_str()),
        ("docs/mean-bean-polyglot-4th-kernel.md", doc_text.as_str()),
    ] {
        for forbidden in forbidden_prefixes {
            assert!(
                !text.contains(forbidden),
                "forbidden host-local path `{forbidden}` found in {label}"
            );
        }
    }

    for required_code in [
        "#![forbid(unsafe_code)]",
        "pub fn run_verify_mean_bean",
        EXPECTED_SCHEMA,
    ] {
        assert!(
            source_text.contains(required_code),
            "xtask/src/lean_checks.rs missing required contract `{required_code}`"
        );
    }

    // Verify key pinned facts and design sections exist in the engineering report.
    for required in [
        "c0763341fdac1b8bb14731cbb9937273dc04f2df",
        "bean/bean_backend.ml",
        "PINNED_PERMITTED_AXIOM_MERKLE_PINS",
        "option_b_sandbox.rs",
        "runner.rs",
        "< 256 MiB",
        "Upstream Friction:",
    ] {
        assert!(
            doc_text.contains(required),
            "docs/mean-bean-polyglot-4th-kernel.md missing required section/fact `{required}`"
        );
    }
}
