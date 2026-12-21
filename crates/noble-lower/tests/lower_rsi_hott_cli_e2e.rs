#![forbid(unsafe_code)]
//! End-to-End CLI Tests for the 4 RSI, HoTT, and Multi-ISA subcommands wired
//! onto `noble-lower`:
//! 1. `noble-lower evolve-passes [--repo-root <DIR>] [--json] [--out <FILE>]`
//! 2. `noble-lower rep-transport-rsi [--json] [--out <FILE>]`
//! 3. `noble-lower opt-path-groupoid [--repo-root <DIR>] [--json] [--out <FILE>]`
//! 4. `noble-lower pack-multi-target [--ssa <FILE.nssa>] [--repo-root <DIR>] [--out-nfat <FILE>] [--json] [--out <FILE>]`

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

fn noble_lower_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble-lower")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn make_temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble-lower-cli-e2e-{}-{label}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_lower(args: &[&str]) -> Output {
    Command::new(noble_lower_bin())
        .args(args)
        .current_dir(repo_root())
        .output()
        .expect("spawn noble-lower")
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn parse_stdout_json(out: &Output, ctx: &str) -> Value {
    assert!(
        out.status.success(),
        "{ctx} failed (status={:?})\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout.clone()).expect("valid UTF-8 stdout");
    serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!("{ctx} emitted invalid JSON: {e}\nstdout:\n{stdout}")
    })
}

#[test]
fn help_documents_all_four_rsi_hott_multi_isa_subcommands() {
    let out = run_lower(&["--help"]);
    assert!(
        out.status.success(),
        "--help failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).expect("UTF-8 help");
    for needle in [
        "evolve-passes",
        "rep-transport-rsi",
        "opt-path-groupoid",
        "pack-multi-target",
        "--json",
        "--out",
    ] {
        assert!(
            stdout.contains(needle),
            "--help missing `{needle}`:\n{stdout}"
        );
    }
}

#[test]
fn cli_evolve_passes_json_out_and_summary_e2e() {
    let tmp = make_temp_dir("evolve-passes");
    let out_file = tmp.join("evolve_passes_receipt.json");
    let root = repo_root();
    let root_str = root.to_str().expect("UTF-8 repo root");
    let out_str = out_file.to_str().expect("UTF-8 out file");

    let out = run_lower(&[
        "evolve-passes",
        "--repo-root",
        root_str,
        "--json",
        "--out",
        out_str,
    ]);
    let json = parse_stdout_json(&out, "evolve-passes --json");

    // Written --out file must match stdout JSON exactly.
    let file_text = std::fs::read_to_string(&out_file).expect("read --out file");
    let file_json: Value = serde_json::from_str(&file_text).expect("valid JSON in --out file");
    assert_eq!(json, file_json);

    assert_eq!(json["schema"], "noble.self-evolving-passes.v1");
    assert_eq!(json["trust_role"], "untrusted_compiler_evolution");
    assert_eq!(json["execution_admitted"], false);

    let corpus_count = json["corpus_count"].as_u64().expect("corpus_count");
    let base_bytes = json["baseline_total_text_bytes"]
        .as_u64()
        .expect("baseline_total_text_bytes");
    let evo_bytes = json["evolved_total_text_bytes"]
        .as_u64()
        .expect("evolved_total_text_bytes");
    let saved_bytes = json["total_text_bytes_saved"]
        .as_i64()
        .expect("total_text_bytes_saved");
    let mutants_tested = json["mutants_tested"].as_u64().expect("mutants_tested");
    let mutants_killed = json["mutants_killed"].as_u64().expect("mutants_killed");
    let kill_rate = json["mutant_kill_rate_pct"]
        .as_f64()
        .expect("mutant_kill_rate_pct");
    let receipt_b3 = json["receipt_blake3"].as_str().expect("receipt_blake3");

    assert!(corpus_count >= 10, "expected >= 10 corpus kernels, got {corpus_count}");
    assert!(base_bytes > 0 && evo_bytes > 0);
    assert!(saved_bytes > 0, "expected positive saved bytes, got {saved_bytes}");
    assert!(mutants_tested >= 10, "expected >= 10 mutants tested, got {mutants_tested}");
    assert_eq!(mutants_killed, mutants_tested);
    assert!((kill_rate - 100.0).abs() < 1e-9);
    assert!(is_hex64(receipt_b3));

    // Also verify human-readable summary mode (without --json).
    let summary_out = run_lower(&["evolve-passes", "--repo-root", root_str]);
    assert!(summary_out.status.success());
    let summary_str = String::from_utf8(summary_out.stdout).expect("UTF-8 summary");
    assert!(summary_str.contains("noble.self-evolving-passes.v1"));
    assert!(summary_str.contains("execution_admitted=false"));
    assert!(summary_str.contains(receipt_b3));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_rep_transport_rsi_json_out_and_summary_e2e() {
    let tmp = make_temp_dir("rep-transport-rsi");
    let out_file = tmp.join("rep_transport_receipt.json");
    let out_str = out_file.to_str().expect("UTF-8 out file");

    let out = run_lower(&["rep-transport-rsi", "--json", "--out", out_str]);
    let json = parse_stdout_json(&out, "rep-transport-rsi --json");

    let file_text = std::fs::read_to_string(&out_file).expect("read --out file");
    let file_json: Value = serde_json::from_str(&file_text).expect("valid JSON in --out file");
    assert_eq!(json, file_json);

    assert_eq!(json["schema"], "noble.rep-transport-rsi.v1");
    assert_eq!(json["trust_role"], "untrusted_rep_transport_rsi");
    assert_eq!(json["execution_admitted"], false);

    let pairs = json["pairs"].as_array().expect("pairs array");
    assert_eq!(pairs.len(), 3);
    let rep_kinds: Vec<&str> = pairs
        .iter()
        .map(|p| p["rep_kind"].as_str().expect("rep_kind"))
        .collect();
    assert_eq!(
        rep_kinds,
        vec![
            "aos_to_soa_pair64",
            "unpacked2x_u32_to_packed_u64",
            "plain_to_xor_masked64",
        ]
    );

    let bij_vecs = json["total_bijectivity_vectors_checked"]
        .as_u64()
        .expect("total_bijectivity_vectors_checked");
    let comm_vecs = json["total_ssa_commutation_vectors_checked"]
        .as_u64()
        .expect("total_ssa_commutation_vectors_checked");
    let saved_bytes = json["total_code_bytes_saved"]
        .as_i64()
        .expect("total_code_bytes_saved");
    let saved_insns = json["total_insn_count_saved"]
        .as_i64()
        .expect("total_insn_count_saved");
    let receipt_b3 = json["receipt_blake3"].as_str().expect("receipt_blake3");

    assert!(bij_vecs >= 3_072, "expected >= 3072 bijectivity vectors, got {bij_vecs}");
    assert!(comm_vecs >= 384, "expected >= 384 commutation vectors, got {comm_vecs}");
    assert!(saved_bytes > 0, "expected positive code_bytes_saved, got {saved_bytes}");
    assert!(saved_insns > 0, "expected positive insn_count_saved, got {saved_insns}");
    assert!(is_hex64(receipt_b3));

    // Also verify human-readable summary mode.
    let summary_out = run_lower(&["rep-transport-rsi"]);
    assert!(summary_out.status.success());
    let summary_str = String::from_utf8(summary_out.stdout).expect("UTF-8 summary");
    assert!(summary_str.contains("noble.rep-transport-rsi.v1"));
    assert!(summary_str.contains("execution_admitted=false"));
    assert!(summary_str.contains(receipt_b3));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_opt_path_groupoid_json_out_and_summary_e2e() {
    let tmp = make_temp_dir("opt-path-groupoid");
    let out_file = tmp.join("opt_path_groupoid_receipt.json");
    let root = repo_root();
    let root_str = root.to_str().expect("UTF-8 repo root");
    let out_str = out_file.to_str().expect("UTF-8 out file");

    let out = run_lower(&[
        "opt-path-groupoid",
        "--repo-root",
        root_str,
        "--json",
        "--out",
        out_str,
    ]);
    let json = parse_stdout_json(&out, "opt-path-groupoid --json");

    let file_text = std::fs::read_to_string(&out_file).expect("read --out file");
    let file_json: Value = serde_json::from_str(&file_text).expect("valid JSON in --out file");
    assert_eq!(json, file_json);

    assert_eq!(json["schema"], "noble.opt-path-groupoid.v1");
    assert_eq!(json["trust_role"], "untrusted_opt_path_groupoid");
    assert_eq!(json["execution_admitted"], false);
    assert_eq!(json["homotopy_class_count"], 2);
    assert_eq!(json["total_paths_ingested"], 6);
    assert_eq!(json["unique_canonical_paths"], 6);
    assert_eq!(json["homotopic_paths_deduplicated"], 4);

    let classes = json["classes"].as_array().expect("classes array");
    assert_eq!(classes.len(), 2);
    let rep_class = classes
        .iter()
        .find(|c| c["spec_id"] == "spec:rep_2xu32_bitwise_mix.v1")
        .expect("rep transport homotopy class present");
    assert_eq!(rep_class["trajectory_count"], 3);
    assert_eq!(rep_class["homotopic_dedup_count"], 2);
    assert_eq!(rep_class["winner"]["dst_repr_tag"], "packed_u64_swar_16b");

    let receipt_b3 = json["receipt_blake3"].as_str().expect("receipt_blake3");
    assert!(is_hex64(receipt_b3));

    // Also verify human-readable summary mode.
    let summary_out = run_lower(&["opt-path-groupoid", "--repo-root", root_str]);
    assert!(summary_out.status.success());
    let summary_str = String::from_utf8(summary_out.stdout).expect("UTF-8 summary");
    assert!(summary_str.contains("noble.opt-path-groupoid.v1"));
    assert!(summary_str.contains("execution_admitted=false"));
    assert!(summary_str.contains(receipt_b3));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_pack_multi_target_json_out_nfat_and_custom_ssa_e2e() {
    let tmp = make_temp_dir("pack-multi-target");
    let out_file = tmp.join("multi_target_report.json");
    let nfat_file = tmp.join("bundle.nfat");
    let out_str = out_file.to_str().expect("UTF-8 out file");
    let nfat_str = nfat_file.to_str().expect("UTF-8 nfat file");

    let out = run_lower(&[
        "pack-multi-target",
        "--json",
        "--out",
        out_str,
        "--out-nfat",
        nfat_str,
    ]);
    let json = parse_stdout_json(&out, "pack-multi-target --json");

    let file_text = std::fs::read_to_string(&out_file).expect("read --out file");
    let file_json: Value = serde_json::from_str(&file_text).expect("valid JSON in --out file");
    assert_eq!(json, file_json);

    assert_eq!(json["schema"], "noble-npkg-v3-multi-target/v1");
    assert_eq!(json["compiler_trust_role"], "untrusted_lowerer");
    assert_eq!(json["independent_kernel_verified"], false);
    assert_eq!(json["execution_admitted"], false);
    assert_eq!(json["fn_name"], "rising_tide_promotion_gate");
    assert_eq!(json["slice_count"], 5);
    assert_eq!(json["nfat_magic"], "NFAT");
    assert_eq!(json["nfat_version"], 3);

    let spec_id = json["spec_id"].as_str().expect("spec_id");
    assert!(is_hex64(spec_id));
    assert!(is_hex64(
        json["bundle_blake3"].as_str().expect("bundle_blake3")
    ));

    let targets: Vec<&str> = json["targets"]
        .as_array()
        .expect("targets array")
        .iter()
        .map(|t| t.as_str().expect("target str"))
        .collect();
    assert_eq!(targets, vec!["x86_64", "aarch64", "riscv64", "wasm32", "rtl"]);

    let slices = json["slices"].as_array().expect("slices array");
    assert_eq!(slices.len(), 5);
    for slice in slices {
        assert_eq!(slice["spec_id"].as_str(), Some(spec_id));
        assert!(
            slice["payload_len"].as_u64().expect("payload_len") > 0,
            "every target slice must emit non-empty bytes"
        );
    }

    let nfat_bytes = std::fs::read(&nfat_file).expect("read --out-nfat");
    assert_eq!(&nfat_bytes[..4], b"NFAT");
    assert_eq!(
        nfat_bytes.len() as u64,
        json["nfat_bytes_len"].as_u64().expect("nfat_bytes_len")
    );
    assert_eq!(
        blake3::hash(&nfat_bytes).to_hex().as_str(),
        json["nfat_blake3"].as_str().expect("nfat_blake3")
    );

    // Also test explicit --ssa on a memory-buffer crypto kernel + non-JSON summary mode.
    let crypto_ssa = repo_root().join("kernels/crypto/rfc8439_ct_verify.nssa");
    let crypto_out = run_lower(&[
        "pack-multi-target",
        "--ssa",
        crypto_ssa.to_str().expect("UTF-8 crypto path"),
        "--json",
    ]);
    let crypto_json = parse_stdout_json(&crypto_out, "pack-multi-target --ssa crypto");
    assert_eq!(crypto_json["fn_name"], "rfc8439_ct_verify_exec");
    assert_eq!(crypto_json["execution_admitted"], false);
    assert_eq!(crypto_json["slice_count"], 5);

    let summary_out = run_lower(&["pack-multi-target"]);
    assert!(summary_out.status.success());
    let summary_str = String::from_utf8(summary_out.stdout).expect("UTF-8 summary");
    assert!(summary_str.contains("noble-npkg-v3-multi-target/v1"));
    assert!(summary_str.contains("execution_admitted=false"));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_all_four_subcommands_fail_closed_on_unknown_flags_and_invalid_out() {
    let tmp = make_temp_dir("fail-closed");
    let dir_as_out = tmp.to_str().expect("UTF-8 tmp dir");
    let missing_parent_out = tmp.join("does_not_exist_subdir/receipt.json");
    let missing_parent_str = missing_parent_out.to_str().expect("UTF-8 missing out");

    // 1. Unknown flags MUST fail closed with non-zero exit code on every subcommand.
    for subcmd in [
        "evolve-passes",
        "rep-transport-rsi",
        "opt-path-groupoid",
        "pack-multi-target",
    ] {
        let out_unknown = run_lower(&[subcmd, "--definitely-unknown-flag"]);
        assert!(
            !out_unknown.status.success(),
            "{subcmd} with unknown flag MUST fail closed"
        );
        let stderr = String::from_utf8_lossy(&out_unknown.stderr);
        assert!(
            stderr.contains("E_USAGE"),
            "{subcmd} unknown flag should report E_USAGE on stderr, got: {stderr}"
        );

        // Missing value for --out.
        let out_missing_val = run_lower(&[subcmd, "--out"]);
        assert!(
            !out_missing_val.status.success(),
            "{subcmd} with dangling --out MUST fail closed"
        );

        // Flag-like value for --out.
        let out_flag_val = run_lower(&[subcmd, "--out", "--json"]);
        assert!(
            !out_flag_val.status.success(),
            "{subcmd} with `--out --json` MUST fail closed"
        );
    }

    // 2. Invalid --out path targeting an existing directory or missing parent directory MUST fail closed.
    let out_is_dir = run_lower(&["rep-transport-rsi", "--json", "--out", dir_as_out]);
    assert!(
        !out_is_dir.status.success(),
        "rep-transport-rsi with directory --out MUST fail closed"
    );

    let out_missing_dir = run_lower(&[
        "pack-multi-target",
        "--json",
        "--out",
        missing_parent_str,
    ]);
    assert!(
        !out_missing_dir.status.success(),
        "pack-multi-target with missing parent dir --out MUST fail closed"
    );

    // 3. Invalid --repo-root and invalid --ssa MUST fail closed.
    let bad_root = run_lower(&[
        "evolve-passes",
        "--repo-root",
        missing_parent_str,
        "--json",
    ]);
    assert!(
        !bad_root.status.success(),
        "evolve-passes with invalid --repo-root MUST fail closed"
    );

    let bad_root_g = run_lower(&[
        "opt-path-groupoid",
        "--repo-root",
        missing_parent_str,
        "--json",
    ]);
    assert!(
        !bad_root_g.status.success(),
        "opt-path-groupoid with invalid --repo-root MUST fail closed"
    );

    let bad_ssa = run_lower(&[
        "pack-multi-target",
        "--ssa",
        missing_parent_str,
        "--json",
    ]);
    assert!(
        !bad_ssa.status.success(),
        "pack-multi-target with missing --ssa MUST fail closed"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
