#![forbid(unsafe_code)]
//! Unified Noble CI-gate CLI (`noble-ci-gates`).

use std::process::ExitCode;

use noble_ci_gates::baseline_manifest::run_baseline_manifest_cli;
use noble_ci_gates::find_repo_root;
use noble_ci_gates::full_parser_refinement::run_full_parser_refinement_cli;
use noble_ci_gates::lap_constructor_audit::run_lap_constructor_audit_cli;
use noble_ci_gates::lean_dup_check::run_lean_core_uniqueness_cli;
use noble_ci_gates::mjs_ratchet::run_mjs_ratchet_cli;
use noble_ci_gates::pcc_safety_diagnose::run_pcc_safety_diagnose_cli;
use noble_ci_gates::proof_attachment_gate::run_proof_attachment_gate_cli;
use noble_ci_gates::route_coverage::run_route_coverage_cli;
use noble_ci_gates::tcb_footprint::run_tcb_footprint_cli;
use noble_ci_gates::tcb_rule_ledger::run_tcb_rule_ledger_cli;
use noble_ci_gates::verify_release_claims::run_verify_release_claims_cli;
use noble_ci_gates::verus_ast_gate::run_verus_ast_audit_cli;

fn print_usage() {
    eprintln!(
        "Usage: noble-ci-gates <subcommand> [options]\n\
         \n\
         Subcommands:\n\
         \x20 baseline-manifest [--out <PATH>] [--check] [--noble-lower <BIN>]\n\
         \x20                   [--lean-bin <LEAN>] [--olean-dir <DIR>] [--jobs <N>]\n\
         \x20 route-coverage --lean-bin <LEAN> --olean-dir <DIR> [--check] [--only <SUBSTR>]\n\
         \x20                [--noble-lower <BIN>] [--timeout-ms <MS>]\n\
         \x20 mjs-ratchet [--max <CEILING>] [--closure <PATH>] [--exclude-prefix <PREFIX>]...\n\
         \x20 tcb-footprint-report [--json | --markdown] [--repo-root <DIR>]\n\
         \x20 check-tcb-rule-ledger [--repo-root <DIR>]\n\
         \x20 pcc-safety-diagnose --lean-bin <LEAN> --olean-dir <DIR> [--noble-lower <BIN>]\n\
         \x20                     [--consumer-lean <PATH>] <kernel.nssa>...\n\
         \x20 check-full-parser-refinement [--noble-lower <BIN>] [--check] [--strict-release-claim]\n\
         \x20                              [--strict-route-ledger] [--fuzz <N>] [--json] [--keep]\n\
         \x20                              [--module <PATH>] [--release-script <PATH>] [--transport-script <PATH>]\n\
         \x20 verify-release-claims [--check-only] [--live-replay] [--olean-dir <DIR>]\n\
         \x20                       [--out-admitted-composed-elf <PATH>] [--out-admitted-composed-json <PATH>]\n\
         \x20 lean-core-uniqueness [--proof-dir <DIR>] [--json]\n\
         \x20 lap-constructor-audit [--repo-root <DIR>] [--json]\n\
         \x20 verus-ast-audit [--repo-root <DIR>] [--pins <PATH>] [--ast-pins <PATH>]\n\
         \x20                 [--write-ast-pins <PATH>] [--strict-pin-tokens] [--allow-legacy-truncated-pins] [--include-inventory]\n\
         \x20 check-proof-attachment [--repo-root <DIR>] [--ledger <PATH>] [--json]\n"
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
        "tcb-footprint-report" => run_tcb_footprint_cli(&repo_root, rest),
        "check-tcb-rule-ledger" => run_tcb_rule_ledger_cli(&repo_root, rest),
        "pcc-safety-diagnose" => run_pcc_safety_diagnose_cli(&repo_root, rest),
        "check-full-parser-refinement" => run_full_parser_refinement_cli(&repo_root, rest),
        "verify-release-claims" => run_verify_release_claims_cli(&repo_root, rest),
        "lean-core-uniqueness" => run_lean_core_uniqueness_cli(&repo_root, rest),
        "lap-constructor-audit" => run_lap_constructor_audit_cli(&repo_root, rest),
        "verus-ast-audit" => run_verus_ast_audit_cli(&repo_root, rest),
        "check-proof-attachment" => run_proof_attachment_gate_cli(&repo_root, rest),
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
