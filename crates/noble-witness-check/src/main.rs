#![forbid(unsafe_code)]
//! Standalone Out-of-Tree PCC Witness Checker CLI (`noble-witness-check`).

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

use noble_pcc::cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked};
use noble_pcc::pcc_elf::{resolve_default_lean_bin, ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_pcc::pcc_store_world::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS;
use noble_witness_check::npkg::run_verify_npkg_cli_with_env;
use noble_witness_check::{
    escape_audit_text, parse_lms_pubkey_hex, run_certify_native_refine_cli, run_show_export_cli,
    run_verify_package_so_cli, self_disclosure, verify_lms_manifest_json,
    verify_option_b_export_standalone, verify_receipt_json, LiveReplayConfig,
    OptionBStandaloneRequest, ReceiptCheckOptions, WitnessCheckError,
};

fn capture_toolchain_env() -> ToolchainSearchEnv {
    let toolchain_dir = std::env::var_os(NOBLE_TOOLCHAIN_DIR_ENV)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    let path_dirs = std::env::var_os("PATH")
        .map(|v| {
            std::env::split_paths(&v)
                .filter(|d| !d.as_os_str().is_empty())
                .collect()
        })
        .unwrap_or_default();
    ToolchainSearchEnv { toolchain_dir, path_dirs }
}

fn print_usage() {
    eprintln!(
        "noble-witness-check {} — Standalone Out-of-Tree Noble PCC Witness Checker\n\
         Subcommands:\n\
           verify-lms-manifest    Verify SP 800-208 LMS_SHAKE_M32_H5 SpecProfileManifest\n\
           verify-receipt         Offline structural check of ReleaseReceipt (never fabricates live replay)\n\
           verify-package-so      Static zero-unsafe ELF64 + LMS verification of noble-package .so\n\
           verify-npkg            Static/live zero-unsafe verification of single-file .npkg container\n\
           verify-option-b-export Check a statement; --nonvacuous-theorem NAME with --live-replay,\n\
                                  --ssa, --prog-def and --entry-pre-def certifies StoreWorld and emits a receipt\n\
           export-option-b-ssa    Elaborate untrusted StoreWorld Lean 4.35 in bwrap/seccomp sandbox,\n\
                                  verify against consumer-derived .nssa AST, and write .ndjson (admitted: false)\n\
           certify-native-refine  Verify @pre/@post/@inv NSSA + NobleNativeRefine + NobleRegionBridge\n\
                                  Option B export via #![no_std] NoStdLeanKernel and emit a receipt\n\
           show-export            Read-only ASCII-escaped audit view (--show <ROOT> [--hashes])\n\
                                  for Option B NDJSON or NLD1 exports (admitted: false)\n\
           self-disclosure        Emit exact TCB self-disclosure JSON",
        env!("CARGO_PKG_VERSION")
    );
}

fn exit_json_err(status: &str, code: &str, msg: &str, exit_code: i32) -> ! {
    let payload = serde_json::json!({ "status": status, "verified": false, "error_code": code, "error": msg });
    println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    std::process::exit(exit_code);
}

fn emit_ok<T: serde::Serialize>(val: &T) {
    println!("{}", serde_json::to_string_pretty(val).unwrap_or_default());
}

fn check_flag_allowlist(rest: &[String], cmd: &str, value_flags: &[&str], bool_flags: &[&str]) -> Result<(), WitnessCheckError> {
    let mut seen = BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if value_flags.contains(&tok) {
            if idx + 1 >= rest.len() {
                return Err(WitnessCheckError::new("E_USAGE", format!("{cmd}: flag `{tok}` requires a value")));
            }
            idx += 2;
        } else if bool_flags.contains(&tok) {
            if !seen.insert(tok) {
                return Err(WitnessCheckError::new("E_USAGE", format!("{cmd}: duplicate flag `{tok}`")));
            }
            idx += 1;
        } else {
            return Err(WitnessCheckError::new("E_USAGE", format!("{cmd}: unknown argument `{tok}`")));
        }
    }
    Ok(())
}

fn opt_arg(rest: &[String], flag: &str) -> Result<Option<String>, WitnessCheckError> {
    cli_arg_val_checked(rest, flag).map_err(|e| WitnessCheckError::new("E_USAGE", e.message))
}

fn req_arg(rest: &[String], flag: &str, cmd: &str) -> Result<String, WitnessCheckError> {
    opt_arg(rest, flag)?.ok_or_else(|| WitnessCheckError::new("E_USAGE", format!("{cmd} requires {flag} <VALUE>")))
}

fn read_text(path: &str, label: &str) -> Result<String, WitnessCheckError> {
    fs::read_to_string(path).map_err(|e| WitnessCheckError::new("E_IO", format!("failed reading {label} `{path}`: {e}")))
}

fn read_bytes(path: &str, label: &str) -> Result<Vec<u8>, WitnessCheckError> {
    fs::read(path).map_err(|e| WitnessCheckError::new("E_IO", format!("failed reading {label} `{path}`: {e}")))
}

fn handle_result(res: Result<(), WitnessCheckError>) {
    if let Err(err) = res {
        let code = if err.code == "E_USAGE" || err.code == "E_IO" { 2 } else { 1 };
        exit_json_err(if code == 2 { "error" } else { "rejected" }, err.code, &err.message, code);
    }
}

fn handle_show_result(res: Result<noble_witness_check::ShowExportAuditReport, WitnessCheckError>) {
    match res.and_then(|report| report.to_strict_ascii_json()) {
        Ok(ascii_json) => println!("{ascii_json}"),
        Err(err) => {
            let code = if err.code == "E_USAGE" || err.code == "E_IO" { 2 } else { 1 };
            let safe_msg = escape_audit_text(&err.message);
            exit_json_err(if code == 2 { "error" } else { "rejected" }, err.code, &safe_msg, code);
        }
    }
}

fn run_verify_lms_manifest(rest: &[String]) -> Result<(), WitnessCheckError> {
    check_flag_allowlist(rest, "verify-lms-manifest", &["--manifest", "--lms-pubkey-hex", "--obligation-sexp"], &[])?;
    let raw_manifest = read_text(&req_arg(rest, "--manifest", "verify-lms-manifest")?, "manifest")?;
    let pubkey = parse_lms_pubkey_hex(&req_arg(rest, "--lms-pubkey-hex", "verify-lms-manifest")?)?;
    let raw_sexp = match opt_arg(rest, "--obligation-sexp")? { Some(p) => Some(read_text(&p, "obligation-sexp")?), None => None };
    emit_ok(&verify_lms_manifest_json(&raw_manifest, &pubkey, &[], raw_sexp.as_deref())?);
    Ok(())
}

fn run_verify_receipt(rest: &[String]) -> Result<(), WitnessCheckError> {
    check_flag_allowlist(
        rest, "verify-receipt",
        &["--receipt", "--manifest", "--lms-pubkey-hex", "--expected-claim-id", "--expected-artifact-blake3"], &[],
    )?;
    let raw_receipt = read_text(&req_arg(rest, "--receipt", "verify-receipt")?, "receipt")?;
    let raw_manifest = match opt_arg(rest, "--manifest")? { Some(p) => Some(read_text(&p, "manifest")?), None => None };
    let pubkey_hex = opt_arg(rest, "--lms-pubkey-hex")?;
    let expected_claim = opt_arg(rest, "--expected-claim-id")?;
    let expected_artifact = opt_arg(rest, "--expected-artifact-blake3")?;
    let witness = verify_receipt_json(&raw_receipt, &ReceiptCheckOptions {
        expected_claim_id_hex: expected_claim.as_deref(),
        expected_artifact_blake3_hex: expected_artifact.as_deref(),
        manifest_json: raw_manifest.as_deref(),
        lms_pubkey_hex: pubkey_hex.as_deref(),
        resolved_sw_imports: &[],
    })?;
    emit_ok(&witness);
    Ok(())
}

fn run_verify_option_b_export(rest: &[String]) -> Result<(), WitnessCheckError> {
    check_flag_allowlist(
        rest, "verify-option-b-export",
        &[
            "--ndjson", "--manifest", "--lms-pubkey-hex", "--target-theorem", "--artifact-def",
            "--artifact-len", "--candidate-ssa-blake3", "--artifact-blake3",
            "--expected-prop-merkle", "--obligation-sexp", "--ssa", "--prog-def",
            "--entry-pre-def", "--spec-def", "--spec-ast-blake3", "--lean-bin", "--timeout-ms", "--nonvacuous-theorem",
        ],
        &["--live-replay", "--artifact-chunked", "--require-spec-verified"],
    )?;
    let raw_ndjson = read_bytes(&req_arg(rest, "--ndjson", "verify-option-b-export")?, "ndjson")?;
    let raw_manifest = read_text(&req_arg(rest, "--manifest", "verify-option-b-export")?, "manifest")?;
    let pubkey = parse_lms_pubkey_hex(&req_arg(rest, "--lms-pubkey-hex", "verify-option-b-export")?)?;
    let target_theorem = req_arg(rest, "--target-theorem", "verify-option-b-export")?;
    let artifact_def = req_arg(rest, "--artifact-def", "verify-option-b-export")?;
    let artifact_len_u64 = parse_opt_u64_checked(rest, "--artifact-len")
        .map_err(|e| WitnessCheckError::new("E_USAGE", e.message))?
        .ok_or_else(|| WitnessCheckError::new("E_USAGE", "verify-option-b-export requires --artifact-len <VALUE>"))?;
    let artifact_len = usize::try_from(artifact_len_u64)
        .map_err(|_| WitnessCheckError::new("E_USAGE", "--artifact-len exceeds usize"))?;
    let artifact_chunked = cli_has_flag(rest, "--artifact-chunked");
    let candidate_ssa = req_arg(rest, "--candidate-ssa-blake3", "verify-option-b-export")?;
    let artifact_b3 = req_arg(rest, "--artifact-blake3", "verify-option-b-export")?;
    let expected_prop_merkle = opt_arg(rest, "--expected-prop-merkle")?;
    let obligation_sexp = match opt_arg(rest, "--obligation-sexp")? {
        Some(p) => Some(read_text(&p, "obligation-sexp")?),
        None => None,
    };
    let ssa_source = match opt_arg(rest, "--ssa")? {
        Some(p) => Some(read_text(&p, "ssa")?),
        None => None,
    };
    let prog_def = opt_arg(rest, "--prog-def")?;
    let entry_pre_def = opt_arg(rest, "--entry-pre-def")?;
    let spec_def = opt_arg(rest, "--spec-def")?;
    let spec_ast_b3 = opt_arg(rest, "--spec-ast-blake3")?;
    let require_spec_verified = cli_has_flag(rest, "--require-spec-verified");
    let tc_env = capture_toolchain_env();
    let lean_bin = opt_arg(rest, "--lean-bin")?
        .map(PathBuf::from)
        .unwrap_or_else(|| resolve_default_lean_bin(&tc_env));
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .map_err(|e| WitnessCheckError::new("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let replay_cfg = cli_has_flag(rest, "--live-replay").then_some(LiveReplayConfig { lean_bin, timeout_ms });
    let request = OptionBStandaloneRequest {
        raw_ndjson: &raw_ndjson,
        manifest_json: &raw_manifest,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: &target_theorem,
        artifact_def_name: &artifact_def,
        artifact_len,
        artifact_chunked,
        expected_candidate_ssa_blake3: &candidate_ssa,
        expected_artifact_blake3: &artifact_b3,
        expected_prop_merkle_blake3: expected_prop_merkle.as_deref(),
        obligation_sexp: obligation_sexp.as_deref(),
        ssa_source: ssa_source.as_deref(),
        prog_def_name: prog_def.as_deref(),
        entry_pre_def_name: entry_pre_def.as_deref(),
        spec_def_name: spec_def.as_deref(),
        spec_ast_blake3: spec_ast_b3.as_deref(),
        require_spec_verified,
        live_replay: replay_cfg.as_ref(),
    };
    if let Some(name) = opt_arg(rest, "--nonvacuous-theorem")? {
        emit_ok(&noble_witness_check::option_b::certify_store_world_export(&request, &name)?);
    } else {
        emit_ok(&verify_option_b_export_standalone(&request)?);
    }
    Ok(())
}

fn run_export_option_b_ssa(rest: &[String]) -> Result<(), WitnessCheckError> {
    check_flag_allowlist(
        rest,
        "export-option-b-ssa",
        &[
            "--ssa", "--lean", "--module", "--artifact-bin", "--spec-id", "--contract-id",
            "--abi-id", "--max-stack-bytes", "--target-theorem", "--artifact-def", "--prog-def",
            "--entry-pre-def", "--nonvacuous-theorem", "--proof-dir", "--out-ndjson",
            "--base-cache-dir", "--lean-bin", "--timeout-ms",
        ],
        &["--artifact-chunked"],
    )?;
    let ssa_source = read_text(&req_arg(rest, "--ssa", "export-option-b-ssa")?, "ssa")?;
    let untrusted_lean_source = read_text(&req_arg(rest, "--lean", "export-option-b-ssa")?, "lean")?;
    let module_name = req_arg(rest, "--module", "export-option-b-ssa")?;
    let artifact_bytes = read_bytes(&req_arg(rest, "--artifact-bin", "export-option-b-ssa")?, "artifact-bin")?;
    let spec_id_hex = req_arg(rest, "--spec-id", "export-option-b-ssa")?;
    let contract_id_hex = req_arg(rest, "--contract-id", "export-option-b-ssa")?;
    let abi_id_hex = req_arg(rest, "--abi-id", "export-option-b-ssa")?;
    let max_stack_bytes = parse_opt_u64_checked(rest, "--max-stack-bytes")
        .map_err(|e| WitnessCheckError::new("E_USAGE", e.message))?
        .ok_or_else(|| WitnessCheckError::new("E_USAGE", "export-option-b-ssa requires --max-stack-bytes <U64>"))?;
    let target_theorem = req_arg(rest, "--target-theorem", "export-option-b-ssa")?;
    let artifact_def_name = req_arg(rest, "--artifact-def", "export-option-b-ssa")?;
    let prog_def_name = req_arg(rest, "--prog-def", "export-option-b-ssa")?;
    let entry_pre_def_name = req_arg(rest, "--entry-pre-def", "export-option-b-ssa")?;
    let nonvacuous_theorem_name = req_arg(rest, "--nonvacuous-theorem", "export-option-b-ssa")?;
    let proof_dir = PathBuf::from(req_arg(rest, "--proof-dir", "export-option-b-ssa")?);
    let out_ndjson = PathBuf::from(req_arg(rest, "--out-ndjson", "export-option-b-ssa")?);
    let base_cache_dir = opt_arg(rest, "--base-cache-dir")?.map(PathBuf::from);
    let tc_env = capture_toolchain_env();
    let lean_bin = opt_arg(rest, "--lean-bin")?
        .map(PathBuf::from)
        .unwrap_or_else(|| resolve_default_lean_bin(&tc_env));
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .map_err(|e| WitnessCheckError::new("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let artifact_chunked = cli_has_flag(rest, "--artifact-chunked");
    let summary = noble_witness_check::option_b::export_store_world_option_b_ssa(
        &noble_witness_check::option_b::OptionBExportSsaRequest {
            ssa_source: &ssa_source,
            untrusted_lean_source: &untrusted_lean_source,
            module_name: &module_name,
            artifact_bytes: &artifact_bytes,
            artifact_chunked,
            spec_id_hex: &spec_id_hex,
            contract_id_hex: &contract_id_hex,
            abi_id_hex: &abi_id_hex,
            max_stack_bytes,
            target_theorem: &target_theorem,
            artifact_def_name: &artifact_def_name,
            prog_def_name: &prog_def_name,
            entry_pre_def_name: &entry_pre_def_name,
            nonvacuous_theorem_name: &nonvacuous_theorem_name,
            proof_dir: &proof_dir,
            out_ndjson: &out_ndjson,
            base_cache_dir: base_cache_dir.as_deref(),
            lean_bin: &lean_bin,
            timeout_ms,
        },
    )?;
    emit_ok(&summary);
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-witness-check {}", env!("CARGO_PKG_VERSION"));
        return;
    }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") {
        print_usage();
        return;
    }
    let Some(sub) = args.get(1).map(String::as_str) else {
        print_usage();
        std::process::exit(2);
    };
    let rest = &args[2..];
    match sub {
        "verify-lms-manifest" => handle_result(run_verify_lms_manifest(rest)),
        "verify-receipt" => handle_result(run_verify_receipt(rest)),
        "verify-package-so" => handle_result(run_verify_package_so_cli(rest).map(|v| emit_ok(&v))),
        "verify-npkg" => handle_result(run_verify_npkg_cli_with_env(rest, &capture_toolchain_env()).map(|v| emit_ok(&v))),
        "verify-option-b-export" => handle_result(run_verify_option_b_export(rest)),
        "export-option-b-ssa" => handle_result(run_export_option_b_ssa(rest)),
        "certify-native-refine" => handle_result(run_certify_native_refine_cli(rest).map(|v| emit_ok(&v))),
        "show-export" => handle_show_result(run_show_export_cli(rest)),
        "--show" => handle_show_result(run_show_export_cli(&args[1..])),
        "self-disclosure" => {
            if !rest.is_empty() {
                exit_json_err("error", "E_USAGE", &format!("self-disclosure accepts no arguments, got `{}`", rest[0]), 2);
            }
            emit_ok(&self_disclosure());
        }
        other => exit_json_err("error", "E_USAGE", &format!("unknown subcommand `{other}`"), 2),
    }
}
