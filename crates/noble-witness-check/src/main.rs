#![forbid(unsafe_code)]
use noble_pcc::pcc_elf::{ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_witness_check::{
    npkg::run_verify_npkg_cli_with_env, option_b::run_verify_option_b_export_cli, *,
};
use std::{env, path::PathBuf, process};
fn tc_env() -> ToolchainSearchEnv {
    ToolchainSearchEnv {
        toolchain_dir: env::var_os(NOBLE_TOOLCHAIN_DIR_ENV)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from),
        path_dirs: env::var_os("PATH")
            .map(|v| {
                env::split_paths(&v)
                    .filter(|d| !d.as_os_str().is_empty())
                    .collect()
            })
            .unwrap_or_default(),
    }
}
fn exit_err(code: &str, msg: &str, ec: i32) -> ! {
    let status = if ec == 2 { "error" } else { "rejected" };
    let v =
        serde_json::json!({"status": status, "verified": false, "error_code": code, "error": msg});
    println!("{}", serde_json::to_string_pretty(&v).unwrap_or_default());
    process::exit(ec);
}
fn handle<T: serde::Serialize>(res: Result<T, WitnessCheckError>) {
    match res {
        Ok(v) => println!("{}", serde_json::to_string_pretty(&v).unwrap_or_default()),
        Err(e) => exit_err(
            e.code,
            &e.message,
            if matches!(e.code, "E_USAGE" | "E_IO") {
                2
            } else {
                1
            },
        ),
    }
}
fn main() {
    let args: Vec<String> = env::args().collect();
    let usage = || {
        eprintln!(
            "noble-witness-check {} — Standalone Out-of-Tree Noble PCC Witness Checker\n\
             Subcommands: verify-lms-manifest | verify-receipt | verify-package-so | \
             verify-npkg | verify-option-b-export | self-disclosure",
            env!("CARGO_PKG_VERSION")
        )
    };
    let Some(sub) = args.get(1).map(String::as_str) else {
        usage();
        process::exit(2);
    };
    if args.len() == 2 && matches!(sub, "--version" | "--help" | "-h") {
        if sub == "--version" {
            println!("noble-witness-check {}", env!("CARGO_PKG_VERSION"));
        } else {
            usage();
        }
        return;
    }
    let rest = &args[2..];
    match sub {
        "verify-lms-manifest" => handle(run_verify_lms_manifest_cli(rest)),
        "verify-receipt" => handle(run_verify_receipt_cli(rest)),
        "verify-package-so" => handle(run_verify_package_so_cli(rest)),
        "verify-npkg" => handle(run_verify_npkg_cli_with_env(rest, &tc_env())),
        "verify-option-b-export" => handle(run_verify_option_b_export_cli(rest, &tc_env())),
        "self-disclosure" if rest.is_empty() => handle(Ok(self_disclosure())),
        "self-disclosure" => exit_err(
            "E_USAGE",
            &format!("self-disclosure accepts no arguments, got `{}`", rest[0]),
            2,
        ),
        other => exit_err("E_USAGE", &format!("unknown subcommand `{other}`"), 2),
    }
}
