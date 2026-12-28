#![forbid(unsafe_code)]
//! Negative-control and workflow-structure tests for Noble's Vein integration:
//!   - Repo-root `.vein.toml` policy & zero-growth ratchet validation
//!   - `workflows/shared.ncl`, `workflows/noble-vein-audit.ncl`, and
//!     `workflows/noble-vein-proof-index.ncl` typechecking, evaluation, Lattice import,
//!     and fail-closed `merge` + `condition` gate structure
//!   - Live synthetic schema-drift (Rust <-> Nickel) and weaker-validator / algo-equiv
//!     negative controls when `vein` is available via `VEIN_BIN` or `PATH`
//!   - Hygiene Gate 5 zero-stray-`.olean` invariant in `verification/gpu-lower/proofs/`

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("noble-ci-gates lives at crates/noble-ci-gates")
        .to_path_buf()
}

fn strict_tool_availability_required() -> bool {
    env::var("NOBLE_REQUIRE_VEIN_TOOLS")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false)
        || env::var("CI")
            .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
            .unwrap_or(false)
}

/// Resolve an external tool binary via `env_var` or `PATH`.
///
/// Fail-closed behavior:
/// - If `env_var` is explicitly set (non-empty) and points to a missing/non-file path, panics
///   immediately rather than silently falling back or skipping.
/// - If `NOBLE_REQUIRE_VEIN_TOOLS=1` or `CI=true` and the binary is absent, panics immediately.
/// - Otherwise emits an explicit diagnostic on stderr naming the missing tool and env var.
fn resolve_tool(env_var: &str, bin_name: &str) -> Option<PathBuf> {
    if let Ok(explicit) = env::var(env_var) {
        let trimmed = explicit.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            assert!(
                p.is_file(),
                "{env_var}=`{trimmed}` was explicitly configured but does not point to an executable file"
            );
            return Some(p);
        }
    }
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(bin_name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    assert!(
        !strict_tool_availability_required(),
        "required tool `{bin_name}` not found in `{env_var}` or PATH while NOBLE_REQUIRE_VEIN_TOOLS/CI is enabled"
    );
    eprintln!(
        "[vein_audit_controls] NOTICE: `{bin_name}` not found on PATH and `{env_var}` unset; set `{env_var}` or `NOBLE_REQUIRE_VEIN_TOOLS=1` to enforce fail-closed live execution"
    );
    None
}

fn assert_no_hardcoded_nix_store_literals(rel: &str, content: &str) {
    assert!(
        !content.contains("/nix/store/"),
        "{rel} must not contain hardcoded Nix store paths (Hygiene Gate 13)"
    );
}

#[test]
fn repo_vein_toml_config_is_valid_zero_growth_and_sandbox_pure() {
    let root = repo_root();
    let cfg_path = root.join(".vein.toml");
    let raw = fs::read_to_string(&cfg_path).expect("read .vein.toml");
    assert_no_hardcoded_nix_store_literals(".vein.toml", &raw);

    // Core structural policy checks
    for required in [
        "exclude =",
        "\"target/**\"",
        "\"verification/gpu-lower/proofs/**/*.olean\"",
        "[allowlist]",
        "[ratchet]",
        "max_new_seams = 0",
        "max_new_clusters = 0",
        "fail_on_cluster_growth = true",
        "max_new_type_clusters = 0",
    ] {
        assert!(
            raw.contains(required),
            ".vein.toml missing required policy line `{required}`"
        );
    }

    // Live validation against `vein --config .vein.toml` when `vein` is available.
    if let Some(vein) = resolve_tool("VEIN_BIN", "vein") {
        let out = Command::new(&vein)
            .current_dir(&root)
            .args(["--config", ".vein.toml", "--json", "crates/noble-ssa-ast"])
            .output()
            .expect("spawn vein --config .vein.toml");
        assert!(
            out.status.success(),
            "vein rejected .vein.toml: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let parsed: Value =
            serde_json::from_slice(&out.stdout).expect("vein --json output must be valid JSON");
        assert!(
            parsed["files_indexed"].as_u64().unwrap_or(0) > 0,
            "expected vein to index noble-ssa-ast files"
        );
        assert_eq!(
            parsed["files_skipped_parse_error"].as_u64(),
            Some(0),
            "expected zero parse errors in noble-ssa-ast"
        );
    }
}

#[test]
fn lattice_vein_workflows_typecheck_evaluate_and_enforce_fail_closed_gates() {
    let root = repo_root();
    let shared_src =
        fs::read_to_string(root.join("workflows/shared.ncl")).expect("read workflows/shared.ncl");
    let audit_src = fs::read_to_string(root.join("workflows/noble-vein-audit.ncl"))
        .expect("read workflows/noble-vein-audit.ncl");
    let index_src = fs::read_to_string(root.join("workflows/noble-vein-proof-index.ncl"))
        .expect("read workflows/noble-vein-proof-index.ncl");

    assert_no_hardcoded_nix_store_literals("workflows/shared.ncl", &shared_src);
    assert_no_hardcoded_nix_store_literals("workflows/noble-vein-audit.ncl", &audit_src);
    assert_no_hardcoded_nix_store_literals("workflows/noble-vein-proof-index.ncl", &index_src);

    for sym in [
        "Port =",
        "Node =",
        "Edge =",
        "shell_node =",
        "merge_node =",
        "condition_node =",
        "fail_closed_branches =",
    ] {
        assert!(
            shared_src.contains(sym),
            "workflows/shared.ncl missing primitive `{sym}`"
        );
    }

    for (name, src) in [
        ("workflows/noble-vein-audit.ncl", &audit_src),
        ("workflows/noble-vein-proof-index.ncl", &index_src),
    ] {
        assert!(
            src.contains("import \"./shared.ncl\""),
            "{name} must import ./shared.ncl"
        );
        assert!(
            src.contains("shared.merge_node"),
            "{name} must use native Lattice merge_node"
        );
        assert!(
            src.contains("shared.condition_node"),
            "{name} must use native Lattice condition_node"
        );
        assert!(
            src.contains("GATE_PASS") && src.contains("GATE_FAIL"),
            "{name} must emit explicit GATE_PASS / GATE_FAIL verdicts"
        );
        assert!(
            src.contains("exit 1"),
            "{name} must fail closed with exit 1 on gate failure"
        );
    }

    assert!(
        index_src.contains("mktemp -d"),
        "workflows/noble-vein-proof-index.ncl must allocate scratch directory via mktemp -d"
    );
    assert!(
        !index_src.contains("/tmp/vein-w6-index"),
        "workflows/noble-vein-proof-index.ncl must not hardcode /tmp/vein-w6-index"
    );
    assert!(
        !index_src.contains("DumpElab.lean") && !index_src.contains("\"LEAN_BIN\""),
        "workflows/noble-vein-proof-index.ncl must not retain dead LEAN_BIN or unexecuted DumpElab.lean"
    );
    assert!(
        index_src.contains("trap 'rm -rf \"$SCRATCH_DIR\"' EXIT"),
        "workflows/noble-vein-proof-index.ncl must clean up isolated scratch directory"
    );
    assert!(
        index_src.contains("-name '*.olean'"),
        "workflows/noble-vein-proof-index.ncl must enforce zero stray .olean files"
    );
    assert!(
        index_src.contains("missing_or_invalid_verified_fleet_index"),
        "workflows/noble-vein-proof-index.ncl Stage 4 must verify verified-fleet-index.json exists and is valid JSON"
    );
    for required_audit_check in [
        "semantic-drift.sarif",
        "algo-equiv.json",
        "schema-drift.json",
        "rust-nickel-drift.json",
        "nickel-seams.json",
        "arch-audit.json",
        "require_head_missing_semantic_drift_sarif",
        "require_head_missing_rust_nickel_drift",
        "GATE_FAIL:missing_or_invalid_arch_audit",
    ] {
        assert!(
            audit_src.contains(required_audit_check),
            "workflows/noble-vein-audit.ncl Stage 5 missing fail-closed check `{required_audit_check}`"
        );
    }
    assert!(
        !audit_src.contains("grep -Fq '\"drifted_groups\": 0'"),
        "workflows/noble-vein-audit.ncl must not use whitespace-sensitive grep for schema-drift JSON"
    );

    if let Some(nickel) = resolve_tool("NICKEL_BIN", "nickel") {
        for rel in [
            "workflows/shared.ncl",
            "workflows/noble-vein-audit.ncl",
            "workflows/noble-vein-proof-index.ncl",
        ] {
            let tc = Command::new(&nickel)
                .current_dir(&root)
                .args(["typecheck", rel])
                .output()
                .expect("run nickel typecheck");
            assert!(
                tc.status.success(),
                "nickel typecheck failed on {rel}: {}",
                String::from_utf8_lossy(&tc.stderr)
            );
        }

        for (rel, expected_name) in [
            ("workflows/noble-vein-audit.ncl", "noble-vein-audit"),
            (
                "workflows/noble-vein-proof-index.ncl",
                "noble-vein-proof-index",
            ),
        ] {
            let ev = Command::new(&nickel)
                .current_dir(&root)
                .args(["export", "--format", "json", rel])
                .output()
                .expect("run nickel export");
            assert!(
                ev.status.success(),
                "nickel export failed on {rel}: {}",
                String::from_utf8_lossy(&ev.stderr)
            );
            let dag: Value =
                serde_json::from_slice(&ev.stdout).expect("exported DAG must be valid JSON");
            assert_eq!(dag["meta"]["name"].as_str(), Some(expected_name));
            let configs = dag["configs"].as_array().expect("configs array");
            let has_merge = configs.iter().any(|c| {
                c["kind"] == "merge"
                    && c["merge_policy"] == "settled"
                    && c["merge_required_inputs"]
                        .as_array()
                        .is_some_and(|a| !a.is_empty())
            });
            assert!(has_merge, "{rel} missing native settled merge node");
            let has_fail_closed_cond = configs.iter().any(|c| {
                c["kind"] == "condition"
                    && c["condition_branches"].as_array().is_some_and(|branches| {
                        branches
                            .iter()
                            .any(|b| b["predicate"] == "json_eq:/passed=true")
                            && branches
                                .iter()
                                .any(|b| b["predicate"] == "json_eq:/passed=false")
                    })
            });
            assert!(
                has_fail_closed_cond,
                "{rel} missing fail-closed json_eq condition node (/passed=true|false)"
            );
        }
    }

    if let Some(lattice) = resolve_tool("LATTICE_BIN", "lattice") {
        let tmp = TempDirGuard::new("noble-lattice-import-check");
        let data_dir = tmp.path().join("lattice-data");
        fs::create_dir_all(&data_dir).expect("mkdir lattice-data");
        for rel in [
            "workflows/noble-vein-audit.ncl",
            "workflows/noble-vein-proof-index.ncl",
        ] {
            let imp = Command::new(&lattice)
                .current_dir(&root)
                .args(["import", "--data-dir"])
                .arg(&data_dir)
                .arg(rel)
                .output()
                .expect("run lattice import");
            assert!(
                imp.status.success(),
                "lattice import failed on {rel}: {}",
                String::from_utf8_lossy(&imp.stderr)
            );
        }
    }
}

#[test]
fn vein_schema_drift_negative_control_rejects_drifted_rust_nickel_contract() {
    let Some(vein) = resolve_tool("VEIN_BIN", "vein") else {
        return;
    };

    // 1. Drifted Rust <-> Nickel fixture: Nickel omits `strict` required by Rust.
    let drifted = TempDirGuard::new("noble-vein-schema-drift-neg");
    let drifted_src = drifted.path().join("src");
    fs::create_dir_all(&drifted_src).expect("mkdir drifted src");
    fs::write(
        drifted_src.join("policy.rs"),
        "pub struct PolicyEnvelope {\n    pub schema: String,\n    pub max_bytes: u64,\n    pub strict: bool,\n}\n",
    )
    .expect("write drifted policy.rs");
    fs::write(
        drifted.path().join("policy.ncl"),
        "let PolicyEnvelope = {\n  schema | String,\n  max_bytes | Number,\n} in\nPolicyEnvelope\n",
    )
    .expect("write drifted policy.ncl");

    let neg = Command::new(&vein)
        .args(["--json", "--check-schema-drift", "--fail-on-schema-drift"])
        .arg(drifted.path())
        .output()
        .expect("run vein --check-schema-drift negative control");
    assert!(
        !neg.status.success(),
        "expected vein --fail-on-schema-drift to fail closed on missing Nickel field `strict`"
    );
    let neg_json: Value =
        serde_json::from_slice(&neg.stdout).expect("parse schema-drift negative JSON");
    assert!(
        neg_json["report"]["drifted_groups"].as_u64().unwrap_or(0) >= 1,
        "expected drifted_groups >= 1, got {neg_json}"
    );
    let groups = neg_json["report"]["groups"]
        .as_array()
        .expect("groups array");
    let envelope = groups
        .iter()
        .find(|g| g["schema_name"] == "PolicyEnvelope")
        .expect("PolicyEnvelope group");
    assert_eq!(envelope["alignment"], "drifted");
    let variants_str = envelope["variants"].to_string();
    assert!(
        variants_str.contains("\"strict\""),
        "expected drifted PolicyEnvelope diagnostics to flag `strict`, got {variants_str}"
    );

    // 2. Positive aligned control: Rust and Nickel declare the exact same fields.
    let aligned = TempDirGuard::new("noble-vein-schema-drift-pos");
    let aligned_src = aligned.path().join("src");
    fs::create_dir_all(&aligned_src).expect("mkdir aligned src");
    fs::write(
        aligned_src.join("policy.rs"),
        "pub struct PolicyEnvelope {\n    pub schema: String,\n    pub max_bytes: u64,\n    pub strict: bool,\n}\n",
    )
    .expect("write aligned policy.rs");
    fs::write(
        aligned.path().join("policy.ncl"),
        "let PolicyEnvelope = {\n  schema | String,\n  max_bytes | Number,\n  strict | Bool,\n} in\nPolicyEnvelope\n",
    )
    .expect("write aligned policy.ncl");

    let pos = Command::new(&vein)
        .args(["--json", "--check-schema-drift", "--fail-on-schema-drift"])
        .arg(aligned.path())
        .output()
        .expect("run vein --check-schema-drift positive control");
    assert!(
        pos.status.success(),
        "aligned Rust/Nickel schema should pass: {}",
        String::from_utf8_lossy(&pos.stderr)
    );
    let pos_json: Value =
        serde_json::from_slice(&pos.stdout).expect("parse schema-drift positive JSON");
    assert_eq!(pos_json["report"]["drifted_groups"].as_u64(), Some(0));
    assert!(
        pos_json["report"]["aligned_groups"].as_u64().unwrap_or(0) >= 1,
        "expected aligned_groups >= 1, got {pos_json}"
    );
}

#[test]
fn vein_weaker_validator_and_algo_equiv_negative_controls() {
    let Some(vein) = resolve_tool("VEIN_BIN", "vein") else {
        return;
    };

    // 1. Algorithmic equivalence control (works on both pinned vein and vein 9841e63+).
    let equiv_dir = TempDirGuard::new("noble-vein-algo-equiv");
    let equiv_src = equiv_dir.path().join("src");
    fs::create_dir_all(&equiv_src).expect("mkdir equiv src");
    fs::write(
        equiv_src.join("a.rs"),
        "pub fn is_valid_digit_a(b: u8) -> bool {\n    b >= 48 && b <= 57\n}\n",
    )
    .expect("write a.rs");
    fs::write(
        equiv_src.join("b.rs"),
        "pub fn is_valid_digit_b(x: u8) -> bool {\n    57 >= x && x >= 48\n}\n",
    )
    .expect("write b.rs");

    let eq_out = Command::new(&vein)
        .args(["--json", "--find-algo-equiv"])
        .arg(equiv_dir.path())
        .output()
        .expect("run vein --find-algo-equiv");
    assert!(
        eq_out.status.success(),
        "vein --find-algo-equiv failed: {}",
        String::from_utf8_lossy(&eq_out.stderr)
    );
    let eq_json: Value = serde_json::from_slice(&eq_out.stdout).expect("parse algo-equiv JSON");
    assert!(
        eq_json["match_count"].as_u64().unwrap_or(0) >= 1,
        "expected vein --find-algo-equiv to detect equivalent validators, got {eq_json}"
    );

    // 2. Synthetic weaker-validator drift control.
    let drift_dir = TempDirGuard::new("noble-vein-weaker-validator");
    let drift_src = drift_dir.path().join("src");
    fs::create_dir_all(&drift_src).expect("mkdir drift src");
    fs::write(
        drift_src.join("strict_v.rs"),
        "pub fn check_payload_window(offset: u64, len: u64, limit: u64, flags: u32) -> bool {\n    if len == 0 {\n        return false;\n    }\n    if offset > limit {\n        return false;\n    }\n    if len > limit - offset {\n        return false;\n    }\n    if flags != 0 {\n        return false;\n    }\n    true\n}\n",
    )
    .expect("write strict_v.rs");
    fs::write(
        drift_src.join("weaker_v.rs"),
        "pub fn check_payload_window(offset: u64, len: u64, limit: u64, _flags: u32) -> bool {\n    if len == 0 {\n        return false;\n    }\n    if offset > limit {\n        return false;\n    }\n    if len > limit - offset {\n        return false;\n    }\n    true\n}\n",
    )
    .expect("write weaker_v.rs");

    let help_out = Command::new(&vein)
        .arg("--help")
        .output()
        .expect("run vein --help");
    let help_text = format!(
        "{}{}",
        String::from_utf8_lossy(&help_out.stdout),
        String::from_utf8_lossy(&help_out.stderr)
    );

    if help_text.contains("--find-semantic-drift") {
        // Full Lean-4-backed semantic drift gate on `vein 9841e63+`.
        let sd = Command::new(&vein)
            .args(["--json", "--find-semantic-drift", "--fail-on-weaker-drift"])
            .arg(drift_dir.path())
            .output()
            .expect("run vein --find-semantic-drift");
        assert!(
            !sd.status.success(),
            "expected vein --find-semantic-drift --fail-on-weaker-drift to reject weaker validator"
        );
    } else {
        // On legacy pinned `vein`, verify diverging near-clone seam detection flags the weaker copy.
        let seam = Command::new(&vein)
            .args([
                "--json",
                "--include-same-repo",
                "--min-tokens",
                "8",
                "--explain-diffs",
            ])
            .arg(drift_dir.path())
            .output()
            .expect("run vein diverging near-clone scan");
        assert!(
            seam.status.success(),
            "vein near-clone scan failed: {}",
            String::from_utf8_lossy(&seam.stderr)
        );
        let seam_json: Value = serde_json::from_slice(&seam.stdout).expect("parse near-clone JSON");
        let matches = seam_json["matches"].as_array().expect("matches array");
        assert!(
            !matches.is_empty(),
            "expected vein to detect diverging weaker validator seam, got {seam_json}"
        );
    }
}

#[test]
fn proofs_corpus_has_zero_stray_oleans() {
    let proofs_dir = repo_root().join("verification/gpu-lower/proofs");
    fn count_oleans(dir: &Path) -> usize {
        let mut count = 0usize;
        for ent in fs::read_dir(dir).expect("read proofs dir").flatten() {
            let p = ent.path();
            if p.is_dir() {
                count += count_oleans(&p);
            } else if p.extension().and_then(|e| e.to_str()) == Some("olean") {
                count += 1;
            }
        }
        count
    }
    assert_eq!(
        count_oleans(&proofs_dir),
        0,
        "verification/gpu-lower/proofs/ must retain strictly 0 stray .olean files"
    );
}
