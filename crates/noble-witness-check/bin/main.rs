#![forbid(unsafe_code)]
use noble_os_port::StdHostIoPort;
use noble_pcc::pcc_elf::{ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_verify_core::ports::JsonWriter;
use noble_witness_check::{
    npkg::run_verify_npkg_cli_with_env, option_b::run_verify_option_b_export_cli, *,
};
use std::{env, process};

fn tc_env() -> ToolchainSearchEnv {
    ToolchainSearchEnv {
        toolchain_dir: env::var_os(NOBLE_TOOLCHAIN_DIR_ENV)
            .filter(|v| !v.is_empty())
            .map(|v| v.to_string_lossy().into_owned()),
        path_dirs: env::var_os("PATH")
            .map(|v| {
                env::split_paths(&v)
                    .filter(|d| !d.as_os_str().is_empty())
                    .map(|d| d.to_string_lossy().into_owned())
                    .collect()
            })
            .unwrap_or_default(),
    }
}

fn exit_err(code: &str, msg: &str, ec: i32) -> ! {
    let status = if ec == 2 { "error" } else { "rejected" };
    let mut w = JsonWriter::new(true);
    w.begin_obj();
    w.field_str("status", status);
    w.field_bool("verified", false);
    w.field_str("error_code", code);
    w.field_str("error", msg);
    w.end_obj();
    println!("{}", w.finish());
    process::exit(ec);
}

fn handle_json(res: Result<String, WitnessCheckError>) {
    match res {
        Ok(json) => println!("{}", pretty_print_compact_json(&json)),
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
    let v = env!("CARGO_PKG_VERSION");
    let usage = || {
        eprintln!(
            "noble-witness-check {v} — Standalone Out-of-Tree Noble PCC Witness Checker\n\
             Subcommands: verify-lms-manifest | verify-receipt | \
             verify-npkg | verify-option-b-export | self-disclosure"
        )
    };
    let Some(sub) = args.get(1).map(String::as_str) else {
        usage();
        process::exit(2);
    };
    if args.len() == 2 && matches!(sub, "--version" | "--help" | "-h") {
        if sub == "--version" {
            println!("noble-witness-check {v}");
        } else {
            usage();
        }
        return;
    }
    let io = StdHostIoPort::new();
    let rest = &args[2..];
    match sub {
        "verify-lms-manifest" => {
            handle_json(run_verify_lms_manifest_cli(&io, rest).map(|w| w.json_str().to_owned()))
        }
        "verify-receipt" => {
            handle_json(run_verify_receipt_cli(&io, rest).map(|w| w.json_str().to_owned()))
        }
        "verify-npkg" => handle_json(
            run_verify_npkg_cli_with_env(&io, rest, &tc_env()).map(|w| w.json_str().to_owned()),
        ),
        "verify-option-b-export" => {
            handle_json(run_verify_option_b_export_cli(&io, rest, &tc_env()))
        }
        "self-disclosure" if rest.is_empty() => {
            handle_json(Ok(self_disclosure().json_str().to_owned()))
        }
        "self-disclosure" => exit_err(
            "E_USAGE",
            &format!("self-disclosure accepts no arguments, got `{}`", rest[0]),
            2,
        ),
        other => exit_err("E_USAGE", &format!("unknown subcommand `{other}`"), 2),
    }
}
