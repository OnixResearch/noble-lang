#![forbid(unsafe_code)]
//! CLI entrypoint for `noble-bench-suite`.
//!
//! Usage:
//!   noble-bench-suite run [--suite all|nostd|dogfood-scan|sqlite-ca|ring]
//!                         [--json <OUT.json>] [--markdown <OUT.md>]
//!                         [--baseline <BASE.json>] [--max-regression-pct <PCT>]
//!   noble-bench-suite compare <BASE.json> <CURR.json> [--max-regression-pct <PCT>]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use noble_bench_suite::{
    compare_reports, default_repo_root, render_markdown_report, run_bench_suite, BenchSuiteError,
    BenchSuiteReport, SuiteRunConfig, SuiteSelection, E_BENCH_REGRESSION,
};

const DEFAULT_MAX_REGRESSION_PCT: f64 = 25.0;

#[derive(Debug)]
enum CliCommand {
    Run {
        selection: SuiteSelection,
        json_out: Option<PathBuf>,
        markdown_out: Option<PathBuf>,
        baseline: Option<PathBuf>,
        max_regression_pct: f64,
    },
    Compare {
        baseline: PathBuf,
        current: PathBuf,
        max_regression_pct: f64,
    },
    Help,
}

fn usage() -> &'static str {
    "Usage:\n  \
     noble-bench-suite run [--suite all|nostd|dogfood-scan|sqlite-ca|ring] [--json <OUT.json>] [--markdown <OUT.md>] [--baseline <BASE.json>] [--max-regression-pct <PCT>]\n  \
     noble-bench-suite compare <BASE.json> <CURR.json> [--max-regression-pct <PCT>]"
}

fn parse_f64_flag(flag: &str, raw: Option<String>) -> Result<f64, String> {
    let val = raw.ok_or_else(|| format!("{flag} requires a numeric value"))?;
    val.parse::<f64>()
        .map_err(|e| format!("invalid value `{val}` for {flag}: {e}"))
}

fn parse_args() -> Result<CliCommand, String> {
    let mut args = env::args().skip(1);
    let Some(sub) = args.next() else {
        return Err(usage().to_string());
    };
    match sub.as_str() {
        "--help" | "-h" | "help" => Ok(CliCommand::Help),
        "run" => {
            let mut selection = SuiteSelection::All;
            let mut json_out: Option<PathBuf> = None;
            let mut markdown_out: Option<PathBuf> = None;
            let mut baseline: Option<PathBuf> = None;
            let mut max_regression_pct: f64 = DEFAULT_MAX_REGRESSION_PCT;

            while let Some(arg) = args.next() {
                match arg.as_str() {
                    "--suite" => {
                        let raw = args
                            .next()
                            .ok_or_else(|| "--suite requires a value".to_string())?;
                        selection = SuiteSelection::parse(&raw).map_err(|e| e.to_string())?;
                    }
                    "--json" => {
                        let p = args
                            .next()
                            .ok_or_else(|| "--json requires a file path".to_string())?;
                        json_out = Some(PathBuf::from(p));
                    }
                    "--markdown" => {
                        let p = args
                            .next()
                            .ok_or_else(|| "--markdown requires a file path".to_string())?;
                        markdown_out = Some(PathBuf::from(p));
                    }
                    "--baseline" => {
                        let p = args
                            .next()
                            .ok_or_else(|| "--baseline requires a file path".to_string())?;
                        baseline = Some(PathBuf::from(p));
                    }
                    "--max-regression-pct" => {
                        max_regression_pct = parse_f64_flag("--max-regression-pct", args.next())?;
                    }
                    "--help" | "-h" => return Ok(CliCommand::Help),
                    other => return Err(format!("unknown argument `{other}`\n{}", usage())),
                }
            }
            Ok(CliCommand::Run {
                selection,
                json_out,
                markdown_out,
                baseline,
                max_regression_pct,
            })
        }
        "compare" => {
            let base_raw = args
                .next()
                .ok_or_else(|| format!("compare requires <BASE.json> <CURR.json>\n{}", usage()))?;
            let curr_raw = args
                .next()
                .ok_or_else(|| format!("compare requires <BASE.json> <CURR.json>\n{}", usage()))?;
            let mut max_regression_pct: f64 = DEFAULT_MAX_REGRESSION_PCT;
            while let Some(arg) = args.next() {
                match arg.as_str() {
                    "--max-regression-pct" => {
                        max_regression_pct = parse_f64_flag("--max-regression-pct", args.next())?;
                    }
                    "--help" | "-h" => return Ok(CliCommand::Help),
                    other => return Err(format!("unknown argument `{other}`\n{}", usage())),
                }
            }
            Ok(CliCommand::Compare {
                baseline: PathBuf::from(base_raw),
                current: PathBuf::from(curr_raw),
                max_regression_pct,
            })
        }
        other => Err(format!("unknown subcommand `{other}`\n{}", usage())),
    }
}

fn read_report_json(path: &PathBuf) -> Result<BenchSuiteReport, BenchSuiteError> {
    let raw = fs::read_to_string(path)
        .map_err(|e| BenchSuiteError::Io(format!("read `{}`: {e}", path.display())))?;
    serde_json::from_str(&raw)
        .map_err(|e| BenchSuiteError::Parse(format!("parse `{}`: {e}", path.display())))
}

fn main() -> ExitCode {
    let cmd = match parse_args() {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::from(2);
        }
    };

    match cmd {
        CliCommand::Help => {
            println!("{}", usage());
            ExitCode::SUCCESS
        }
        CliCommand::Run {
            selection,
            json_out,
            markdown_out,
            baseline,
            max_regression_pct,
        } => {
            let repo_root = match default_repo_root() {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(1);
                }
            };
            let report = match run_bench_suite(&repo_root, SuiteRunConfig::full(selection)) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(1);
                }
            };

            let json_text = match serde_json::to_string_pretty(&report) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("E_BENCH_IO: serialize report JSON: {e}");
                    return ExitCode::from(1);
                }
            };
            let md_text = render_markdown_report(&report);

            if let Some(path) = &json_out {
                if let Some(parent) = path.parent() {
                    if !parent.as_os_str().is_empty() {
                        if let Err(e) = fs::create_dir_all(parent) {
                            eprintln!("E_BENCH_IO: create dir `{}`: {e}", parent.display());
                            return ExitCode::from(1);
                        }
                    }
                }
                if let Err(e) = fs::write(path, &json_text) {
                    eprintln!("E_BENCH_IO: write `{}`: {e}", path.display());
                    return ExitCode::from(1);
                }
            }
            if let Some(path) = &markdown_out {
                if let Some(parent) = path.parent() {
                    if !parent.as_os_str().is_empty() {
                        if let Err(e) = fs::create_dir_all(parent) {
                            eprintln!("E_BENCH_IO: create dir `{}`: {e}", parent.display());
                            return ExitCode::from(1);
                        }
                    }
                }
                if let Err(e) = fs::write(path, &md_text) {
                    eprintln!("E_BENCH_IO: write `{}`: {e}", path.display());
                    return ExitCode::from(1);
                }
            }

            print!("{md_text}");

            if let Some(base_path) = baseline {
                let base_report = match read_report_json(&base_path) {
                    Ok(r) => r,
                    Err(e) => {
                        eprintln!("{e}");
                        return ExitCode::from(1);
                    }
                };
                let cmp = match compare_reports(&base_report, &report, max_regression_pct) {
                    Ok(c) => c,
                    Err(e) => {
                        eprintln!("{e}");
                        return ExitCode::from(1);
                    }
                };
                if !cmp.passed {
                    eprintln!(
                        "{E_BENCH_REGRESSION}: {} metric(s) exceeded max regression threshold {:.2}%:",
                        cmp.failed_metrics.len(),
                        cmp.max_regression_pct
                    );
                    for f in &cmp.failed_metrics {
                        eprintln!(
                            "  - {}: baseline={:.4}, current={:.4}, regression={:+.2}%",
                            f.metric_id, f.baseline_value, f.current_value, f.regression_pct
                        );
                    }
                    return ExitCode::from(1);
                }
            }

            ExitCode::SUCCESS
        }
        CliCommand::Compare {
            baseline,
            current,
            max_regression_pct,
        } => {
            let base_report = match read_report_json(&baseline) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(1);
                }
            };
            let curr_report = match read_report_json(&current) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(1);
                }
            };
            let cmp = match compare_reports(&base_report, &curr_report, max_regression_pct) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(1);
                }
            };
            match serde_json::to_string_pretty(&cmp) {
                Ok(s) => println!("{s}"),
                Err(e) => {
                    eprintln!("E_BENCH_IO: serialize comparison JSON: {e}");
                    return ExitCode::from(1);
                }
            }
            if !cmp.passed {
                eprintln!(
                    "{E_BENCH_REGRESSION}: {} metric(s) regressed past {:.2}% threshold",
                    cmp.failed_metrics.len(),
                    cmp.max_regression_pct
                );
                return ExitCode::from(1);
            }
            ExitCode::SUCCESS
        }
    }
}
