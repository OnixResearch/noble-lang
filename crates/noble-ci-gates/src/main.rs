#![forbid(unsafe_code)]
//! Unified Noble CI-gate CLI (`noble-ci-gates`).

use std::process::ExitCode;

use noble_ci_gates::baseline_manifest::run_baseline_manifest_cli;
use noble_ci_gates::find_repo_root;
use noble_ci_gates::mjs_ratchet::run_mjs_ratchet_cli;
use noble_ci_gates::route_coverage::run_route_coverage_cli;

fn print_usage() {
    eprintln!(
        "Usage: noble-ci-gates <subcommand> [options]\n\
         \n\
         Subcommands:\n\
         \x20 baseline-manifest [--out <PATH>] [--check] [--noble-lower <BIN>] [--jobs <N>]\n\
         \x20 route-coverage --lean-bin <LEAN> --olean-dir <DIR> [--check] [--only <SUBSTR>]\n\
         \x20                [--noble-lower <BIN>] [--noble-pcc-legacy <BIN>] [--timeout-ms <MS>]\n\
         \x20 mjs-ratchet [--max <CEILING>] [--exclude-prefix <PREFIX>]...\n"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let Some(subcmd) = args.get(1).map(String::as_str) else {
        print_usage();
        return ExitCode::from(2);
    };
    if subcmd == "--help" || subcmd == "-h" {
        print_usage();
        return ExitCode::SUCCESS;
    }

    let cwd = match std::env::current_dir() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("noble-ci-gates: failed reading current_dir: {e}");
            return ExitCode::FAILURE;
        }
    };
    let repo_root = match find_repo_root(&cwd) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("noble-ci-gates: {e}");
            return ExitCode::FAILURE;
        }
    };

    let rest = &args[2..];
    let res = match subcmd {
        "baseline-manifest" => run_baseline_manifest_cli(&repo_root, rest),
        "route-coverage" => run_route_coverage_cli(&repo_root, rest),
        "mjs-ratchet" => run_mjs_ratchet_cli(&repo_root, rest),
        other => {
            eprintln!("noble-ci-gates: unknown subcommand `{other}`");
            print_usage();
            return ExitCode::from(2);
        }
    };

    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("noble-ci-gates {subcmd}: {msg}");
            ExitCode::FAILURE
        }
    }
}
