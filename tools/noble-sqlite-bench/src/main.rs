#![forbid(unsafe_code)]
//! CLI entrypoint for `noble-sqlite-bench`: runs the full 5-benchmark head-to-head race
//! (NobleSQLite triple-kernel-verified x86-64/AVX-512 + `noble-sqlite` SQL engine vs
//! Clang `-O3 -march=native` vs official `libsqlite3`), prints the comparison table,
//! and emits the content-addressed JSON receipt.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use noble_sqlite_bench::{format_race_table, run_head_to_head_race, BenchConfig};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutputMode {
    Both,
    TableOnly,
    JsonOnly,
}

fn parse_args() -> Result<(OutputMode, Option<PathBuf>), String> {
    let mut mode = OutputMode::Both;
    let mut json_out: Option<PathBuf> = None;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--json" => mode = OutputMode::JsonOnly,
            "--table" => mode = OutputMode::TableOnly,
            "--json-out" => {
                let path = args
                    .next()
                    .ok_or_else(|| "--json-out requires a file path".to_string())?;
                json_out = Some(PathBuf::from(path));
            }
            "--help" | "-h" => {
                return Err(
                    "Usage: noble-sqlite-bench [--table | --json] [--json-out <path>]".to_string(),
                );
            }
            other => {
                return Err(format!("unknown argument `{other}`"));
            }
        }
    }
    Ok((mode, json_out))
}

fn main() -> ExitCode {
    let (mode, json_out) = match parse_args() {
        Ok(v) => v,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::from(2);
        }
    };

    let outcome = match run_head_to_head_race(BenchConfig::full()) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("noble-sqlite-bench failed: {e}");
            return ExitCode::from(1);
        }
    };

    let json_text = match serde_json::to_string_pretty(&outcome.receipt) {
        Ok(j) => j,
        Err(e) => {
            eprintln!("failed to serialize receipt JSON: {e}");
            return ExitCode::from(1);
        }
    };

    if let Some(path) = json_out {
        if let Err(e) = fs::write(&path, &json_text) {
            eprintln!("failed to write receipt JSON to `{}`: {e}", path.display());
            return ExitCode::from(1);
        }
    }

    match mode {
        OutputMode::Both => {
            print!("{}", format_race_table(&outcome.receipt));
            println!("{json_text}");
        }
        OutputMode::TableOnly => {
            print!("{}", format_race_table(&outcome.receipt));
        }
        OutputMode::JsonOnly => {
            println!("{json_text}");
        }
    }

    ExitCode::SUCCESS
}
