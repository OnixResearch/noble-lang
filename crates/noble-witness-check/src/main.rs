#![forbid(unsafe_code)]
use noble_pcc::{
    cli::cli_arg_val_checked,
    pcc_elf::{ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV},
};
use noble_witness_check::{
    check_flag_allowlist, npkg::run_verify_npkg_cli_with_env,
    option_b::run_verify_option_b_export_cli, parse_lms_pubkey_hex, run_verify_package_so_cli,
    self_disclosure, verify_lms_manifest_json, verify_receipt_json, ReceiptCheckOptions,
    WitnessCheckError,
};
use std::{fs, path::PathBuf};
fn tc_env() -> ToolchainSearchEnv {
    ToolchainSearchEnv {
        toolchain_dir: std::env::var_os(NOBLE_TOOLCHAIN_DIR_ENV)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from),
        path_dirs: std::env::var_os("PATH")
            .map(|v| {
                std::env::split_paths(&v)
                    .filter(|d| !d.as_os_str().is_empty())
                    .collect()
            })
            .unwrap_or_default(),
    }
}
fn exit_err(status: &str, code: &str, msg: &str, ec: i32) -> ! {
    let payload = serde_json::json!({
        "status": status,
        "verified": false,
        "error_code": code,
        "error": msg,
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&payload).unwrap_or_default()
    );
    std::process::exit(ec);
}
fn handle<T: serde::Serialize>(res: Result<T, WitnessCheckError>) {
    match res {
        Ok(v) => println!("{}", serde_json::to_string_pretty(&v).unwrap_or_default()),
        Err(e) => {
            let ec = if matches!(e.code, "E_USAGE" | "E_IO") {
                2
            } else {
                1
            };
            exit_err(
                if ec == 2 { "error" } else { "rejected" },
                e.code,
                &e.message,
                ec,
            );
        }
    }
}
fn main() {
    let (args, usage): (Vec<String>, _) = (std::env::args().collect(), || {
        eprintln!(
            "noble-witness-check {} — Standalone Out-of-Tree Noble PCC Witness Checker\n\
             Subcommands: verify-lms-manifest | verify-receipt | verify-package-so | \
             verify-npkg | verify-option-b-export | self-disclosure",
            env!("CARGO_PKG_VERSION")
        )
    });
    let Some(sub) = args.get(1).map(String::as_str) else {
        usage();
        std::process::exit(2);
    };
    if args.len() == 2 && matches!(sub, "--version" | "--help" | "-h") {
        if sub == "--version" {
            println!("noble-witness-check {}", env!("CARGO_PKG_VERSION"));
        } else {
            usage();
        }
        return;
    }
    let (rest, opt, rd) = (
        &args[2..],
        |f: &str| {
            cli_arg_val_checked(&args[2..], f)
                .map_err(|e| WitnessCheckError::new("E_USAGE", e.message))
        },
        |p: &str, l: &str| {
            fs::read_to_string(p)
                .map_err(|e| WitnessCheckError::new("E_IO", format!("read {l} `{p}`: {e}")))
        },
    );
    let req = |f: &str| {
        opt(f)?
            .ok_or_else(|| WitnessCheckError::new("E_USAGE", format!("{sub} requires {f} <VALUE>")))
    };
    match sub {
        "verify-lms-manifest" => handle((|| {
            check_flag_allowlist(rest, sub, &["--manifest", "--lms-pubkey-hex"], &[])?;
            verify_lms_manifest_json(
                &rd(&req("--manifest")?, "manifest")?,
                &parse_lms_pubkey_hex(&req("--lms-pubkey-hex")?)?,
                &[],
            )
        })()),
        "verify-receipt" => handle((|| {
            check_flag_allowlist(
                rest,
                sub,
                &[
                    "--receipt",
                    "--manifest",
                    "--lms-pubkey-hex",
                    "--expected-claim-id",
                    "--expected-artifact-blake3",
                ],
                &[],
            )?;
            let (r, m, pk, cl, art) = (
                rd(&req("--receipt")?, "receipt")?,
                opt("--manifest")?.map(|p| rd(&p, "manifest")).transpose()?,
                opt("--lms-pubkey-hex")?,
                opt("--expected-claim-id")?,
                opt("--expected-artifact-blake3")?,
            );
            verify_receipt_json(
                &r,
                &ReceiptCheckOptions {
                    expected_claim_id_hex: cl.as_deref(),
                    expected_artifact_blake3_hex: art.as_deref(),
                    manifest_json: m.as_deref(),
                    lms_pubkey_hex: pk.as_deref(),
                    resolved_sw_imports: &[],
                },
            )
        })()),
        "verify-package-so" => handle(run_verify_package_so_cli(rest)),
        "verify-npkg" => handle(run_verify_npkg_cli_with_env(rest, &tc_env())),
        "verify-option-b-export" => handle(run_verify_option_b_export_cli(rest, &tc_env())),
        "self-disclosure" if rest.is_empty() => handle(Ok(self_disclosure())),
        "self-disclosure" => exit_err(
            "error",
            "E_USAGE",
            &format!("self-disclosure accepts no arguments, got `{}`", rest[0]),
            2,
        ),
        other => exit_err(
            "error",
            "E_USAGE",
            &format!("unknown subcommand `{other}`"),
            2,
        ),
    }
}
