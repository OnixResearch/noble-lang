#![forbid(unsafe_code)]
//! Standalone Out-of-Tree PCC Witness Checker CLI (`noble-witness-check`).

use std::fs;
use std::path::PathBuf;

use noble_pcc::cli::cli_arg_val_checked;
use noble_pcc::pcc_elf::{ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_witness_check::npkg::run_verify_npkg_cli_with_env;
use noble_witness_check::option_b::run_verify_option_b_export_cli;
use noble_witness_check::{
    check_flag_allowlist, parse_lms_pubkey_hex, run_verify_package_so_cli, self_disclosure,
    verify_lms_manifest_json, verify_receipt_json, ReceiptCheckOptions, WitnessCheckError,
};

fn capture_toolchain_env() -> ToolchainSearchEnv {
    let toolchain_dir = std::env::var_os(NOBLE_TOOLCHAIN_DIR_ENV).filter(|v| !v.is_empty()).map(PathBuf::from);
    let path_dirs = std::env::var_os("PATH")
        .map(|v| std::env::split_paths(&v).filter(|d| !d.as_os_str().is_empty()).collect())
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

fn run_verify_lms_manifest(rest: &[String]) -> Result<(), WitnessCheckError> {
    check_flag_allowlist(rest, "verify-lms-manifest", &["--manifest", "--lms-pubkey-hex"], &[])?;
    let raw_manifest = read_text(&req_arg(rest, "--manifest", "verify-lms-manifest")?, "manifest")?;
    let pubkey = parse_lms_pubkey_hex(&req_arg(rest, "--lms-pubkey-hex", "verify-lms-manifest")?)?;
    emit_ok(&verify_lms_manifest_json(&raw_manifest, &pubkey, &[])?);
    Ok(())
}

fn run_verify_receipt(rest: &[String]) -> Result<(), WitnessCheckError> {
    check_flag_allowlist(
        rest, "verify-receipt",
        &["--receipt", "--manifest", "--lms-pubkey-hex", "--expected-claim-id", "--expected-artifact-blake3"], &[],
    )?;
    let raw_receipt = read_text(&req_arg(rest, "--receipt", "verify-receipt")?, "receipt")?;
    let raw_manifest = match opt_arg(rest, "--manifest")? { Some(p) => Some(read_text(&p, "manifest")?), None => None };
    let (pubkey_hex, expected_claim, expected_artifact) = (
        opt_arg(rest, "--lms-pubkey-hex")?, opt_arg(rest, "--expected-claim-id")?, opt_arg(rest, "--expected-artifact-blake3")?,
    );
    emit_ok(&verify_receipt_json(&raw_receipt, &ReceiptCheckOptions {
        expected_claim_id_hex: expected_claim.as_deref(),
        expected_artifact_blake3_hex: expected_artifact.as_deref(),
        manifest_json: raw_manifest.as_deref(),
        lms_pubkey_hex: pubkey_hex.as_deref(),
        resolved_sw_imports: &[],
    })?);
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" { println!("noble-witness-check {}", env!("CARGO_PKG_VERSION")); return; }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") { print_usage(); return; }
    let Some(sub) = args.get(1).map(String::as_str) else { print_usage(); std::process::exit(2); };
    let rest = &args[2..];
    match sub {
        "verify-lms-manifest" => handle_result(run_verify_lms_manifest(rest)),
        "verify-receipt" => handle_result(run_verify_receipt(rest)),
        "verify-package-so" => handle_result(run_verify_package_so_cli(rest).map(|v| emit_ok(&v))),
        "verify-npkg" => handle_result(run_verify_npkg_cli_with_env(rest, &capture_toolchain_env()).map(|v| emit_ok(&v))),
        "verify-option-b-export" => handle_result(run_verify_option_b_export_cli(rest, &capture_toolchain_env()).map(|v| emit_ok(&v))),
        "self-disclosure" => {
            if !rest.is_empty() { exit_json_err("error", "E_USAGE", &format!("self-disclosure accepts no arguments, got `{}`", rest[0]), 2); }
            emit_ok(&self_disclosure());
        }
        other => exit_json_err("error", "E_USAGE", &format!("unknown subcommand `{other}`"), 2),
    }
}
