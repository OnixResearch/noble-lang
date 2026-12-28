#![forbid(unsafe_code)]
//! End-to-End CLI Tests for the 4 RSI, HoTT, and Multi-ISA subcommands wired
//! onto `noble-lower`:
//! 1. `noble-lower evolve-passes [--repo-root <DIR>] [--json] [--out <FILE>]`
//! 2. `noble-lower rep-transport-rsi [--json] [--out <FILE>]`
//! 3. `noble-lower opt-path-groupoid [--repo-root <DIR>] [--json] [--out <FILE>]`
//! 4. `noble-lower pack-multi-target [--ssa <FILE.nssa> | --nfd1 <FILE.nfd1>]`
//!    `[--fn-name <NAME>] [--repo-root <DIR>] [--out-nfat <FILE>] [--json] [--out <FILE>]`

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use noble_lower::flat_dag_bridge::{DEFAULT_NFD1_EXPORT_NAME, E_FLAT_DAG_INVALID_EXPORT_NAME};
use noble_verify_ext::flat_ssa_dag::{FlatDagArena, E_FLAT_DAG_DIGEST_MISMATCH};
use noble_verify_ext::noble_ssa_ast::parse_store_world_ssa;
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
    serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("{ctx} emitted invalid JSON: {e}\nstdout:\n{stdout}"))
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
        "--nfd1",
        "--fn-name",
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

    assert!(
        corpus_count >= 10,
        "expected >= 10 corpus kernels, got {corpus_count}"
    );
    assert!(base_bytes > 0 && evo_bytes > 0);
    assert!(
        saved_bytes > 0,
        "expected positive saved bytes, got {saved_bytes}"
    );
    assert!(
        mutants_tested >= 10,
        "expected >= 10 mutants tested, got {mutants_tested}"
    );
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

    assert!(
        bij_vecs >= 3_072,
        "expected >= 3072 bijectivity vectors, got {bij_vecs}"
    );
    assert!(
        comm_vecs >= 384,
        "expected >= 384 commutation vectors, got {comm_vecs}"
    );
    assert!(
        saved_bytes > 0,
        "expected positive code_bytes_saved, got {saved_bytes}"
    );
    assert!(
        saved_insns > 0,
        "expected positive insn_count_saved, got {saved_insns}"
    );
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
    assert_eq!(json["input_kind"], "nssa");
    assert!(json.get("nfd1_path").is_none());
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
    assert_eq!(
        targets,
        vec!["x86_64", "aarch64", "riscv64", "wasm32", "rtl"]
    );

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

    let out_missing_dir = run_lower(&["pack-multi-target", "--json", "--out", missing_parent_str]);
    assert!(
        !out_missing_dir.status.success(),
        "pack-multi-target with missing parent dir --out MUST fail closed"
    );

    // 3. Invalid --repo-root and invalid --ssa MUST fail closed.
    let bad_root = run_lower(&["evolve-passes", "--repo-root", missing_parent_str, "--json"]);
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

    let bad_ssa = run_lower(&["pack-multi-target", "--ssa", missing_parent_str, "--json"]);
    assert!(
        !bad_ssa.status.success(),
        "pack-multi-target with missing --ssa MUST fail closed"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_pack_multi_target_nfd1_bit_identical_and_fail_closed_e2e() {
    let tmp = make_temp_dir("pack-multi-target-nfd1");

    for kernel_file in ["os_nvme_boot_init.nssa", "os_linear_ring.nssa"] {
        let ssa_path = repo_root().join("kernels").join("os").join(kernel_file);
        let ssa_src = std::fs::read_to_string(&ssa_path).expect("read OS kernel .nssa");
        let ast_prog = parse_store_world_ssa(&ssa_src).expect("parse .nssa into AST");
        let arena = FlatDagArena::from_store_world_prog(&ast_prog).expect("lower to FlatDagArena");
        let nfd1_wire = arena.encode_nfd1().expect("encode NFD1");

        let stem = kernel_file.trim_end_matches(".nssa");
        let nfd1_path = tmp.join(format!("{stem}.nfd1"));
        let ssa_nfat_path = tmp.join(format!("{stem}_ssa.nfat"));
        let nfd1_nfat_path = tmp.join(format!("{stem}_nfd1.nfat"));
        let nfd1_json_path = tmp.join(format!("{stem}_nfd1.json"));
        std::fs::write(&nfd1_path, &nfd1_wire).expect("write .nfd1 file");

        let ssa_str = ssa_path.to_str().expect("UTF-8 ssa path");
        let nfd1_str = nfd1_path.to_str().expect("UTF-8 nfd1 path");
        let ssa_nfat_str = ssa_nfat_path.to_str().expect("UTF-8 ssa nfat path");
        let nfd1_nfat_str = nfd1_nfat_path.to_str().expect("UTF-8 nfd1 nfat path");
        let nfd1_json_str = nfd1_json_path.to_str().expect("UTF-8 nfd1 json path");

        let ssa_out = run_lower(&[
            "pack-multi-target",
            "--ssa",
            ssa_str,
            "--out-nfat",
            ssa_nfat_str,
            "--json",
        ]);
        let ssa_json = parse_stdout_json(&ssa_out, "pack-multi-target --ssa");
        let fn_name = ssa_json["fn_name"].as_str().expect("fn_name");

        let nfd1_out = run_lower(&[
            "pack-multi-target",
            "--nfd1",
            nfd1_str,
            "--fn-name",
            fn_name,
            "--out-nfat",
            nfd1_nfat_str,
            "--out",
            nfd1_json_str,
            "--json",
        ]);
        let nfd1_json = parse_stdout_json(&nfd1_out, "pack-multi-target --nfd1");

        let written_text = std::fs::read_to_string(&nfd1_json_path).expect("read --out JSON");
        let written_json: Value = serde_json::from_str(&written_text).expect("valid JSON");
        assert_eq!(nfd1_json, written_json);

        assert_eq!(ssa_json["input_kind"], "nssa");
        assert!(ssa_json.get("nfd1_path").is_none());
        assert_eq!(nfd1_json["input_kind"], "nfd1");
        assert_eq!(nfd1_json["nfd1_path"], nfd1_str);
        assert_eq!(nfd1_json["compiler_trust_role"], "untrusted_lowerer");
        assert_eq!(nfd1_json["independent_kernel_verified"], false);
        assert_eq!(nfd1_json["execution_admitted"], false);
        assert_eq!(nfd1_json["fn_name"], ssa_json["fn_name"]);
        assert_eq!(nfd1_json["arity"], ssa_json["arity"]);
        assert_eq!(nfd1_json["spec_id"], ssa_json["spec_id"]);
        assert_eq!(nfd1_json["spec_sem_id"], ssa_json["spec_sem_id"]);
        assert_eq!(nfd1_json["slice_count"], 5);
        assert_eq!(nfd1_json["targets"], ssa_json["targets"]);
        assert_eq!(nfd1_json["nfat_bytes_len"], ssa_json["nfat_bytes_len"]);
        assert_eq!(nfd1_json["nfat_blake3"], ssa_json["nfat_blake3"]);

        let ssa_slices = ssa_json["slices"].as_array().expect("ssa slices");
        let nfd1_slices = nfd1_json["slices"].as_array().expect("nfd1 slices");
        assert_eq!(nfd1_slices.len(), 5);
        for (nfd1_s, ssa_s) in nfd1_slices.iter().zip(ssa_slices.iter()) {
            assert_eq!(nfd1_s["target_tag"], ssa_s["target_tag"]);
            assert_eq!(nfd1_s["spec_id"], ssa_s["spec_id"]);
            assert_eq!(nfd1_s["payload_len"], ssa_s["payload_len"]);
            assert_eq!(nfd1_s["payload_blake3"], ssa_s["payload_blake3"]);
            assert_eq!(nfd1_s["slice_blake3"], ssa_s["slice_blake3"]);
            assert_eq!(
                nfd1_s["static_stack_bound_bytes"],
                ssa_s["static_stack_bound_bytes"]
            );
            assert_eq!(
                nfd1_s["instruction_or_op_count"],
                ssa_s["instruction_or_op_count"]
            );
        }

        let ssa_nfat_bytes = std::fs::read(&ssa_nfat_path).expect("read ssa NFAT");
        let nfd1_nfat_bytes = std::fs::read(&nfd1_nfat_path).expect("read nfd1 NFAT");
        assert_eq!(&nfd1_nfat_bytes[..4], b"NFAT");
        assert_eq!(
            nfd1_nfat_bytes, ssa_nfat_bytes,
            "{kernel_file}: NFAT v3 bytes from --nfd1 and --ssa MUST be 100% bit-identical"
        );
    }

    // Default export name (`DEFAULT_NFD1_EXPORT_NAME`) + human-readable text output.
    let valid_nfd1 = tmp.join("os_nvme_boot_init.nfd1");
    let valid_nfd1_str = valid_nfd1.to_str().expect("UTF-8 nfd1 path");
    let valid_ssa = repo_root().join("kernels/os/os_nvme_boot_init.nssa");
    let valid_ssa_str = valid_ssa.to_str().expect("UTF-8 ssa path");

    let default_json_out = run_lower(&["pack-multi-target", "--nfd1", valid_nfd1_str, "--json"]);
    let default_json = parse_stdout_json(&default_json_out, "pack-multi-target --nfd1 default");
    assert_eq!(default_json["input_kind"], "nfd1");
    assert_eq!(default_json["fn_name"], DEFAULT_NFD1_EXPORT_NAME);
    assert_eq!(default_json["execution_admitted"], false);
    assert_eq!(default_json["independent_kernel_verified"], false);
    assert_eq!(default_json["slice_count"], 5);

    let text_out = run_lower(&["pack-multi-target", "--nfd1", valid_nfd1_str]);
    assert!(
        text_out.status.success(),
        "text mode --nfd1 failed: {}",
        String::from_utf8_lossy(&text_out.stderr)
    );
    let text_stdout = String::from_utf8(text_out.stdout).expect("UTF-8 text stdout");
    assert!(text_stdout.contains("input_kind=nfd1"));
    assert!(text_stdout.contains("execution_admitted=false"));
    assert!(text_stdout.contains(valid_nfd1_str));

    // Negative control 1: both --ssa and --nfd1 fail closed.
    let both_out = run_lower(&[
        "pack-multi-target",
        "--ssa",
        valid_ssa_str,
        "--nfd1",
        valid_nfd1_str,
        "--json",
    ]);
    assert!(
        !both_out.status.success(),
        "both --ssa and --nfd1 MUST fail closed"
    );
    let both_stderr = String::from_utf8_lossy(&both_out.stderr);
    assert!(
        both_stderr.contains("E_USAGE"),
        "expected E_USAGE, got: {both_stderr}"
    );

    // Negative control 2: --fn-name with --ssa (or default .nssa) fails closed.
    let fn_with_ssa = run_lower(&[
        "pack-multi-target",
        "--ssa",
        valid_ssa_str,
        "--fn-name",
        "override_name",
        "--json",
    ]);
    assert!(
        !fn_with_ssa.status.success(),
        "--fn-name with --ssa MUST fail closed"
    );
    let fn_with_ssa_stderr = String::from_utf8_lossy(&fn_with_ssa.stderr);
    assert!(
        fn_with_ssa_stderr.contains("E_USAGE"),
        "expected E_USAGE, got: {fn_with_ssa_stderr}"
    );

    let fn_with_default = run_lower(&["pack-multi-target", "--fn-name", "override_name", "--json"]);
    assert!(
        !fn_with_default.status.success(),
        "--fn-name without --nfd1 MUST fail closed"
    );
    let fn_with_default_stderr = String::from_utf8_lossy(&fn_with_default.stderr);
    assert!(
        fn_with_default_stderr.contains("E_USAGE"),
        "expected E_USAGE, got: {fn_with_default_stderr}"
    );

    // Negative control 3: 1-bit tampered .nfd1 rejected with E_FLAT_DAG_DIGEST_MISMATCH.
    let mut tampered_bytes = std::fs::read(&valid_nfd1).expect("read valid nfd1");
    tampered_bytes[16] ^= 0x01;
    let tampered_path = tmp.join("tampered.nfd1");
    std::fs::write(&tampered_path, &tampered_bytes).expect("write tampered nfd1");
    let tampered_out = run_lower(&[
        "pack-multi-target",
        "--nfd1",
        tampered_path.to_str().expect("UTF-8 tampered path"),
        "--json",
    ]);
    assert!(
        !tampered_out.status.success(),
        "1-bit tampered .nfd1 MUST fail closed"
    );
    let tampered_stderr = String::from_utf8_lossy(&tampered_out.stderr);
    assert!(
        tampered_stderr.contains(E_FLAT_DAG_DIGEST_MISMATCH),
        "expected {E_FLAT_DAG_DIGEST_MISMATCH}, got: {tampered_stderr}"
    );

    // Negative control 4: invalid --fn-name rejected with E_FLAT_DAG_INVALID_EXPORT_NAME.
    for bad_fn in ["123bad", "bad-name"] {
        let bad_fn_out = run_lower(&[
            "pack-multi-target",
            "--nfd1",
            valid_nfd1_str,
            "--fn-name",
            bad_fn,
            "--json",
        ]);
        assert!(
            !bad_fn_out.status.success(),
            "invalid --fn-name `{bad_fn}` MUST fail closed"
        );
        let bad_fn_stderr = String::from_utf8_lossy(&bad_fn_out.stderr);
        assert!(
            bad_fn_stderr.contains(E_FLAT_DAG_INVALID_EXPORT_NAME),
            "expected {E_FLAT_DAG_INVALID_EXPORT_NAME} for `{bad_fn}`, got: {bad_fn_stderr}"
        );
    }

    // Negative control 5: missing --nfd1 file fails closed.
    let missing_nfd1 = tmp.join("does_not_exist.nfd1");
    let missing_out = run_lower(&[
        "pack-multi-target",
        "--nfd1",
        missing_nfd1.to_str().expect("UTF-8 missing nfd1 path"),
        "--json",
    ]);
    assert!(
        !missing_out.status.success(),
        "missing --nfd1 MUST fail closed"
    );
    let missing_stderr = String::from_utf8_lossy(&missing_out.stderr);
    assert!(
        missing_stderr.contains("E_MULTI_TARGET_IO"),
        "expected E_MULTI_TARGET_IO, got: {missing_stderr}"
    );

    // Negative control 6: symlink and directory --nfd1 inputs fail closed.
    #[cfg(unix)]
    {
        let link_path = tmp.join("symlink.nfd1");
        std::os::unix::fs::symlink(&valid_nfd1, &link_path).expect("create symlink");
        let link_out = run_lower(&[
            "pack-multi-target",
            "--nfd1",
            link_path.to_str().expect("UTF-8 symlink path"),
            "--json",
        ]);
        assert!(
            !link_out.status.success(),
            "symlink --nfd1 MUST fail closed"
        );
        let link_stderr = String::from_utf8_lossy(&link_out.stderr);
        assert!(
            link_stderr.contains("E_MULTI_TARGET_IO"),
            "expected E_MULTI_TARGET_IO for symlink, got: {link_stderr}"
        );
    }

    let dir_out = run_lower(&[
        "pack-multi-target",
        "--nfd1",
        tmp.to_str().expect("UTF-8 tmp dir"),
        "--json",
    ]);
    assert!(
        !dir_out.status.success(),
        "directory --nfd1 MUST fail closed"
    );
    let dir_stderr = String::from_utf8_lossy(&dir_out.stderr);
    assert!(
        dir_stderr.contains("E_MULTI_TARGET_IO"),
        "expected E_MULTI_TARGET_IO for dir, got: {dir_stderr}"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[cfg(unix)]
#[test]
fn cli_pack_multi_target_rejects_symlink_outputs_and_ancestor_symlink_inputs() {
    use std::os::unix::fs::symlink;

    let tmp = make_temp_dir("symlink-hardening");
    let victim_dir = tmp.join("victim");
    let real_in_dir = tmp.join("real_in");
    std::fs::create_dir_all(&victim_dir).expect("create victim dir");
    std::fs::create_dir_all(&real_in_dir).expect("create real_in dir");

    let victim_out = victim_dir.join("victim_out.json");
    let victim_nfat = victim_dir.join("victim_nfat.bin");
    std::fs::write(&victim_out, b"VICTIM_OUT_SENTINEL").expect("write victim_out");
    std::fs::write(&victim_nfat, b"VICTIM_NFAT_SENTINEL").expect("write victim_nfat");

    let ssa_src = std::fs::read_to_string(repo_root().join("kernels/os/os_nvme_boot_init.nssa"))
        .expect("read os_nvme_boot_init.nssa");
    let ast_prog = parse_store_world_ssa(&ssa_src).expect("parse .nssa");
    let arena = FlatDagArena::from_store_world_prog(&ast_prog).expect("lower to FlatDagArena");
    let nfd1_wire = arena.encode_nfd1().expect("encode NFD1");

    let valid_nfd1 = real_in_dir.join("valid.nfd1");
    let valid_ssa = real_in_dir.join("valid.nssa");
    std::fs::write(&valid_nfd1, &nfd1_wire).expect("write valid.nfd1");
    std::fs::write(&valid_ssa, &ssa_src).expect("write valid.nssa");
    let valid_nfd1_str = valid_nfd1.to_str().expect("UTF-8 nfd1 path");

    // 1. Leaf symlink --out MUST fail closed without touching victim_out.
    let link_out = tmp.join("link_out.json");
    symlink(&victim_out, &link_out).expect("symlink --out");
    let leaf_out_res = run_lower(&[
        "pack-multi-target",
        "--nfd1",
        valid_nfd1_str,
        "--out",
        link_out.to_str().expect("UTF-8 link_out"),
        "--json",
    ]);
    assert!(
        !leaf_out_res.status.success(),
        "leaf symlink --out MUST fail closed"
    );
    let leaf_out_err = String::from_utf8_lossy(&leaf_out_res.stderr);
    assert!(
        leaf_out_err.contains("E_IO"),
        "expected E_IO for leaf symlink --out, got: {leaf_out_err}"
    );
    assert_eq!(
        std::fs::read(&victim_out).expect("read victim_out"),
        b"VICTIM_OUT_SENTINEL"
    );

    // 2. Leaf symlink --out-nfat MUST fail closed without touching victim_nfat.
    let link_nfat = tmp.join("link_nfat.nfat");
    symlink(&victim_nfat, &link_nfat).expect("symlink --out-nfat");
    let leaf_nfat_res = run_lower(&[
        "pack-multi-target",
        "--nfd1",
        valid_nfd1_str,
        "--out-nfat",
        link_nfat.to_str().expect("UTF-8 link_nfat"),
        "--json",
    ]);
    assert!(
        !leaf_nfat_res.status.success(),
        "leaf symlink --out-nfat MUST fail closed"
    );
    let leaf_nfat_err = String::from_utf8_lossy(&leaf_nfat_res.stderr);
    assert!(
        leaf_nfat_err.contains("E_IO"),
        "expected E_IO for leaf symlink --out-nfat, got: {leaf_nfat_err}"
    );
    assert_eq!(
        std::fs::read(&victim_nfat).expect("read victim_nfat"),
        b"VICTIM_NFAT_SENTINEL"
    );

    // 3. Ancestor symlink --out & --out-nfat MUST fail closed without writing inside victim_dir.
    let sym_out_dir = tmp.join("sym_out_dir");
    symlink(&victim_dir, &sym_out_dir).expect("symlink ancestor out dir");
    let anc_out = sym_out_dir.join("escaped.json");
    let anc_nfat = sym_out_dir.join("escaped.nfat");
    let anc_out_res = run_lower(&[
        "pack-multi-target",
        "--nfd1",
        valid_nfd1_str,
        "--out",
        anc_out.to_str().expect("UTF-8 anc_out"),
        "--json",
    ]);
    assert!(
        !anc_out_res.status.success(),
        "ancestor symlink --out MUST fail closed"
    );
    assert!(!victim_dir.join("escaped.json").exists());

    let anc_nfat_res = run_lower(&[
        "pack-multi-target",
        "--nfd1",
        valid_nfd1_str,
        "--out-nfat",
        anc_nfat.to_str().expect("UTF-8 anc_nfat"),
        "--json",
    ]);
    assert!(
        !anc_nfat_res.status.success(),
        "ancestor symlink --out-nfat MUST fail closed"
    );
    assert!(!victim_dir.join("escaped.nfat").exists());

    // 4. Ancestor symlink --nfd1 AND leaf/ancestor symlink --ssa MUST fail closed.
    let sym_in_dir = tmp.join("sym_in_dir");
    symlink(&real_in_dir, &sym_in_dir).expect("symlink ancestor in dir");
    let anc_nfd1 = sym_in_dir.join("valid.nfd1");
    let anc_nfd1_res = run_lower(&[
        "pack-multi-target",
        "--nfd1",
        anc_nfd1.to_str().expect("UTF-8 anc_nfd1"),
        "--json",
    ]);
    assert!(
        !anc_nfd1_res.status.success(),
        "ancestor symlink --nfd1 MUST fail closed"
    );
    assert!(
        String::from_utf8_lossy(&anc_nfd1_res.stderr).contains("E_MULTI_TARGET_IO"),
        "expected E_MULTI_TARGET_IO for ancestor symlink --nfd1"
    );

    let leaf_ssa_link = tmp.join("leaf_link.nssa");
    symlink(&valid_ssa, &leaf_ssa_link).expect("symlink leaf --ssa");
    for (label, ssa_arg) in [
        ("leaf symlink --ssa", leaf_ssa_link),
        ("ancestor symlink --ssa", sym_in_dir.join("valid.nssa")),
    ] {
        let res = run_lower(&[
            "pack-multi-target",
            "--ssa",
            ssa_arg.to_str().expect("UTF-8 ssa_arg"),
            "--json",
        ]);
        assert!(!res.status.success(), "{label} MUST fail closed");
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert!(
            stderr.contains("E_MULTI_TARGET_IO"),
            "expected E_MULTI_TARGET_IO for {label}, got: {stderr}"
        );
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_pack_multi_target_rejects_duplicate_flags_and_nfd1_with_repo_root() {
    let tmp = make_temp_dir("dup-flags");
    let ssa_path = repo_root().join("kernels/os/os_nvme_boot_init.nssa");
    let ssa_src = std::fs::read_to_string(&ssa_path).expect("read .nssa");
    let ast_prog = parse_store_world_ssa(&ssa_src).expect("parse .nssa");
    let arena = FlatDagArena::from_store_world_prog(&ast_prog).expect("lower to FlatDagArena");
    let nfd1_path = tmp.join("dup_test.nfd1");
    std::fs::write(&nfd1_path, arena.encode_nfd1().expect("encode NFD1")).expect("write .nfd1");

    let nfd1_str = nfd1_path.to_str().expect("UTF-8 nfd1");
    let ssa_str = ssa_path.to_str().expect("UTF-8 ssa");
    let root = repo_root();
    let root_str = root.to_str().expect("UTF-8 root");
    let out_a = tmp.join("a.json");
    let out_b = tmp.join("b.json");
    let out_a_str = out_a.to_str().expect("UTF-8 out_a");
    let out_b_str = out_b.to_str().expect("UTF-8 out_b");
    let nfat_a = tmp.join("a.nfat");
    let nfat_b = tmp.join("b.nfat");
    let nfat_a_str = nfat_a.to_str().expect("UTF-8 nfat_a");
    let nfat_b_str = nfat_b.to_str().expect("UTF-8 nfat_b");

    let cases: Vec<(&str, Vec<&str>)> = vec![
        (
            "duplicate --nfd1",
            vec![
                "pack-multi-target",
                "--nfd1",
                nfd1_str,
                "--nfd1",
                nfd1_str,
                "--json",
            ],
        ),
        (
            "duplicate --ssa",
            vec![
                "pack-multi-target",
                "--ssa",
                ssa_str,
                "--ssa",
                ssa_str,
                "--json",
            ],
        ),
        (
            "duplicate --fn-name",
            vec![
                "pack-multi-target",
                "--nfd1",
                nfd1_str,
                "--fn-name",
                "foo",
                "--fn-name",
                "bar",
                "--json",
            ],
        ),
        (
            "duplicate --out",
            vec![
                "pack-multi-target",
                "--nfd1",
                nfd1_str,
                "--out",
                out_a_str,
                "--out",
                out_b_str,
                "--json",
            ],
        ),
        (
            "duplicate --out-nfat",
            vec![
                "pack-multi-target",
                "--nfd1",
                nfd1_str,
                "--out-nfat",
                nfat_a_str,
                "--out-nfat",
                nfat_b_str,
                "--json",
            ],
        ),
        (
            "duplicate --repo-root",
            vec![
                "pack-multi-target",
                "--repo-root",
                root_str,
                "--repo-root",
                root_str,
                "--json",
            ],
        ),
        (
            "--nfd1 with --repo-root",
            vec![
                "pack-multi-target",
                "--nfd1",
                nfd1_str,
                "--repo-root",
                root_str,
                "--json",
            ],
        ),
    ];

    for (label, argv) in cases {
        let out = run_lower(&argv);
        assert!(!out.status.success(), "{label} MUST fail closed");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("E_USAGE"),
            "{label}: expected E_USAGE, got: {stderr}"
        );
    }

    let _ = std::fs::remove_dir_all(&tmp);
}
