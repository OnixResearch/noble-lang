#![forbid(unsafe_code)]
//! Standalone Out-of-Tree PCC Witness Checker CLI (`noble-witness-check`).
use std::{fs, path::PathBuf};
use noble_pcc::{cli::cli_arg_val_checked, pcc_elf::{ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV}};
use noble_witness_check::{check_flag_allowlist, npkg::run_verify_npkg_cli_with_env, option_b::run_verify_option_b_export_cli, parse_lms_pubkey_hex, run_verify_package_so_cli, self_disclosure, verify_lms_manifest_json, verify_receipt_json, ReceiptCheckOptions, WitnessCheckError};

fn tc_env() -> ToolchainSearchEnv {
    ToolchainSearchEnv {
        toolchain_dir: std::env::var_os(NOBLE_TOOLCHAIN_DIR_ENV).filter(|v| !v.is_empty()).map(PathBuf::from),
        path_dirs: std::env::var_os("PATH").map(|v| std::env::split_paths(&v).filter(|d| !d.as_os_str().is_empty()).collect()).unwrap_or_default(),
    }
}
fn usage() { eprintln!("noble-witness-check {} — Standalone Out-of-Tree Noble PCC Witness Checker\nSubcommands: verify-lms-manifest | verify-receipt | verify-package-so | verify-npkg | verify-option-b-export | self-disclosure", env!("CARGO_PKG_VERSION")); }
fn exit_err(status: &str, code: &str, msg: &str, ec: i32) -> ! { println!("{}", serde_json::to_string_pretty(&serde_json::json!({"status": status, "verified": false, "error_code": code, "error": msg})).unwrap_or_default()); std::process::exit(ec); }
fn emit_ok<T: serde::Serialize>(v: &T) { println!("{}", serde_json::to_string_pretty(v).unwrap_or_default()); }
fn opt_arg(rest: &[String], flag: &str) -> Result<Option<String>, WitnessCheckError> { cli_arg_val_checked(rest, flag).map_err(|e| WitnessCheckError::new("E_USAGE", e.message)) }
fn req_arg(rest: &[String], flag: &str, cmd: &str) -> Result<String, WitnessCheckError> { opt_arg(rest, flag)?.ok_or_else(|| WitnessCheckError::new("E_USAGE", format!("{cmd} requires {flag} <VALUE>"))) }
fn read_text(p: &str, lbl: &str) -> Result<String, WitnessCheckError> { fs::read_to_string(p).map_err(|e| WitnessCheckError::new("E_IO", format!("read {lbl} `{p}`: {e}"))) }
fn handle(res: Result<(), WitnessCheckError>) {
    if let Err(e) = res { let ec = if matches!(e.code, "E_USAGE" | "E_IO") { 2 } else { 1 }; exit_err(if ec == 2 { "error" } else { "rejected" }, e.code, &e.message, ec); }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" { println!("noble-witness-check {}", env!("CARGO_PKG_VERSION")); return; }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") { usage(); return; }
    let Some(sub) = args.get(1).map(String::as_str) else { usage(); std::process::exit(2); };
    let rest = &args[2..];
    match sub {
        "verify-lms-manifest" => handle((|| {
            check_flag_allowlist(rest, "verify-lms-manifest", &["--manifest", "--lms-pubkey-hex"], &[])?;
            emit_ok(&verify_lms_manifest_json(&read_text(&req_arg(rest, "--manifest", "verify-lms-manifest")?, "manifest")?, &parse_lms_pubkey_hex(&req_arg(rest, "--lms-pubkey-hex", "verify-lms-manifest")?)?, &[])?); Ok(())
        })()),
        "verify-receipt" => handle((|| {
            check_flag_allowlist(rest, "verify-receipt", &["--receipt", "--manifest", "--lms-pubkey-hex", "--expected-claim-id", "--expected-artifact-blake3"], &[])?;
            let (raw_r, raw_m) = (read_text(&req_arg(rest, "--receipt", "verify-receipt")?, "receipt")?, opt_arg(rest, "--manifest")?.map(|p| read_text(&p, "manifest")).transpose()?);
            let (pk, cl, art) = (opt_arg(rest, "--lms-pubkey-hex")?, opt_arg(rest, "--expected-claim-id")?, opt_arg(rest, "--expected-artifact-blake3")?);
            emit_ok(&verify_receipt_json(&raw_r, &ReceiptCheckOptions { expected_claim_id_hex: cl.as_deref(), expected_artifact_blake3_hex: art.as_deref(), manifest_json: raw_m.as_deref(), lms_pubkey_hex: pk.as_deref(), resolved_sw_imports: &[] })?); Ok(())
        })()),
        "verify-package-so" => handle(run_verify_package_so_cli(rest).map(|v| emit_ok(&v))),
        "verify-npkg" => handle(run_verify_npkg_cli_with_env(rest, &tc_env()).map(|v| emit_ok(&v))),
        "verify-option-b-export" => handle(run_verify_option_b_export_cli(rest, &tc_env()).map(|v| emit_ok(&v))),
        "self-disclosure" if !rest.is_empty() => exit_err("error", "E_USAGE", &format!("self-disclosure accepts no arguments, got `{}`", rest[0]), 2),
        "self-disclosure" => emit_ok(&self_disclosure()),
        other => exit_err("error", "E_USAGE", &format!("unknown subcommand `{other}`"), 2),
    }
}
