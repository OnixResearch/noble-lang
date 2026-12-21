#![forbid(unsafe_code)]

use std::env;
use std::process::ExitCode;

use noble_workflow_tools::{
    ebpf, extract_bytes, hints, levenshtein, proof_oracle, rsi_factory, rtl, sandbox,
    self_rsi_loop, ship, specialize,
};

fn usage() -> &'static str {
    "noble-workflow-tools — Unified Rust CLI for Noble Workflows & Standalone NSSA Tools\n\
\n\
Subcommands:\n\
  extract-bytes        Extract verbatim Lean 4.35 x86-64 machine bytes (smp-crypto|smp-spsc|lean-chunks)\n\
  smp-crypto-verdict   Evaluate SMP crypto pipeline receipts and emit pipeline-verdict.json\n\
  levenshtein-report   Aggregate Levenshtein benchmark outputs into report.json\n\
  levenshtein-balls    Render self-contained HTML chart from Levenshtein report.json\n\
  rsi-factory          Run RSI factory stages, campaign, fleet, or synth subcommands\n\
  self-rsi             Run self-dogfooding closed-loop RSI (catalog|spec-audit|prefilter|lower-pareto|distill-feedback|run-campaign)\n\
  proof-oracle         Run structured proof oracle (scan|diagnose|distill|mine|review-loop)\n\
  sandbox              Run loopback-only WAN mesh daemon (E_WAN_LOOPBACK_ONLY) or Pure Noble OS image build\n\
  rtl                  Lower .nssa streaming kernels to IEEE 1800 SystemVerilog + simulate/validate\n\
  ebpf                 Lower .nssa XDP filters to bpfel EM_BPF ELF64 + validate\n\
  specialize           Partially evaluate firewall policies into zero-loop StoreWorld .nssa\n\
  hints                Check declarative .nssa contracts (E_LEMMA_SYNTAX_FORBIDDEN) & Micromega cuts\n\
  ship                 Sign/verify post-quantum LMS_SHAKE_M32_H5 impl_certs (rejects classical algos)"
}

fn dispatch(args: &[String]) -> Result<(), String> {
    let Some(subcmd) = args.first().map(String::as_str) else {
        println!("{}", usage());
        return Ok(());
    };
    let rest = &args[1..];
    match subcmd {
        "--help" | "-h" | "help" => {
            println!("{}", usage());
            Ok(())
        }
        "extract-bytes" => extract_bytes::run_extract_bytes_cli(rest),
        "smp-crypto-verdict" => extract_bytes::run_smp_crypto_verdict_cli(rest),
        "levenshtein-report" => levenshtein::run_levenshtein_report_cli(rest),
        "levenshtein-balls" => levenshtein::run_levenshtein_balls_cli(rest),
        "rsi-factory" => rsi_factory::run_rsi_factory_cli(rest),
        "self-rsi" => self_rsi_loop::run_self_rsi_cli(rest),
        "proof-oracle" => proof_oracle::run_proof_oracle_cli(rest),
        "sandbox" => sandbox::run_sandbox_cli(rest),
        "rtl" => rtl::run_rtl_cli(rest),
        "ebpf" => ebpf::run_ebpf_cli(rest),
        "specialize" => specialize::run_specialize_cli(rest),
        "hints" => hints::run_hints_cli(rest),
        "ship" => ship::run_ship_cli(rest),
        other => Err(format!("Unknown subcommand '{other}'\n\n{}", usage())),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match dispatch(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("{err}");
            ExitCode::FAILURE
        }
    }
}
