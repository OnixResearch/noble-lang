#![forbid(unsafe_code)]
//! Standalone Out-of-Tree PCC Witness Checker CLI (`noble-witness-check`).

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

use noble_pcc::cli::cli_arg_val_checked;
use noble_pcc::pcc_elf::{ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_witness_check::npkg::run_verify_npkg_cli_with_env;
use noble_witness_check::{
    escape_audit_text, parse_lms_pubkey_hex, run_certify_native_refine_cli, run_show_export_cli,
    run_verify_package_so_cli, self_disclosure, verify_lms_manifest_json, verify_receipt_json,
    ReceiptCheckOptions, WitnessCheckError,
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
    emit_ok(&noble_witness_check::option_b::run_verify_option_b_export_cli(rest, &capture_toolchain_env())?);
    Ok(())
}

fn run_export_option_b_ssa(rest: &[String]) -> Result<(), WitnessCheckError> {
    emit_ok(&noble_witness_check::option_b::run_export_option_b_ssa_cli(rest, &capture_toolchain_env())?);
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
