#![forbid(unsafe_code)]
//! CLI entrypoint for `noble-sqlite`:
//! - `noble-sqlite pack --out <PATH.npkg> [--json]`
//! - `noble-sqlite run --npkg <PATH.npkg> --db <PATH.db> --exec "<SQL>" [--wal] [--fsync] [--json]`
//! - `noble-sqlite inspect --npkg <PATH.npkg> [--json]`

use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::PathBuf;
use std::process::ExitCode;

use noble_sqlite::{
    inspect_npkg_bytes, load_and_verify_npkg_file, pack_sqlite_npkg_to_file, NpkgRunOptions,
    NpkgVfsRunner,
};

fn print_usage() {
    eprintln!(
        "Usage:\n  \
         noble-sqlite pack --out <PATH.npkg> [--json]\n  \
         noble-sqlite run --npkg <PATH.npkg> --db <PATH.db> [--exec <SQL>] [--wal] [--fsync] [--json]\n  \
         noble-sqlite inspect --npkg <PATH.npkg> [--json]"
    );
}

fn main() -> ExitCode {
    match run_cli() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}

fn run_cli() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(subcmd) = args.first().map(String::as_str) else {
        print_usage();
        return Err("missing subcommand (expected `pack`, `run`, or `inspect`)".to_string());
    };
    if subcmd == "-h" || subcmd == "--help" {
        print_usage();
        return Ok(());
    }

    let rest = &args[1..];
    match subcmd {
        "pack" => cmd_pack(rest),
        "run" => cmd_run(rest),
        "inspect" => cmd_inspect(rest),
        other => {
            print_usage();
            Err(format!("unknown subcommand `{other}`"))
        }
    }
}

fn cmd_pack(args: &[String]) -> Result<(), String> {
    let mut out_path: Option<PathBuf> = None;
    let mut json_mode = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--out" | "-o" => {
                i += 1;
                let p = args
                    .get(i)
                    .ok_or_else(|| "missing file path after --out".to_string())?;
                out_path = Some(PathBuf::from(p));
            }
            "--json" => json_mode = true,
            "-h" | "--help" => {
                print_usage();
                return Ok(());
            }
            other => return Err(format!("unknown flag `{other}` for `pack`")),
        }
        i += 1;
    }

    let out = out_path.ok_or_else(|| "missing required `--out <PATH.npkg>`".to_string())?;
    let built = pack_sqlite_npkg_to_file(&out).map_err(|e| e.to_string())?;

    if json_mode {
        let json =
            serde_json::to_string_pretty(&built.manifest).map_err(|e| format!("json error: {e}"))?;
        println!("{json}");
    } else {
        println!(
            "packed {} ({} B, blake3={}, slices={}, symbols={}, admitted={})",
            out.display(),
            built.manifest.total_npkg_bytes,
            built.manifest.npkg_blake3,
            built.manifest.slices.len(),
            built.manifest.symbols.len(),
            built.manifest.admitted
        );
    }
    Ok(())
}

fn cmd_run(args: &[String]) -> Result<(), String> {
    let mut npkg_path: Option<PathBuf> = None;
    let mut db_path: Option<PathBuf> = None;
    let mut exec_sql: Option<String> = None;
    let mut wal_mode = false;
    let mut fsync = false;
    let mut json_mode = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--npkg" => {
                i += 1;
                let p = args
                    .get(i)
                    .ok_or_else(|| "missing path after --npkg".to_string())?;
                npkg_path = Some(PathBuf::from(p));
            }
            "--db" => {
                i += 1;
                let p = args
                    .get(i)
                    .ok_or_else(|| "missing path after --db".to_string())?;
                db_path = Some(PathBuf::from(p));
            }
            "--exec" | "-e" => {
                i += 1;
                let s = args
                    .get(i)
                    .ok_or_else(|| "missing SQL after --exec".to_string())?;
                exec_sql = Some(s.clone());
            }
            "--wal" => wal_mode = true,
            "--fsync" => fsync = true,
            "--json" => json_mode = true,
            "-h" | "--help" => {
                print_usage();
                return Ok(());
            }
            other => return Err(format!("unknown flag `{other}` for `run`")),
        }
        i += 1;
    }

    let npkg = npkg_path.ok_or_else(|| "missing required `--npkg <PATH.npkg>`".to_string())?;
    let db = db_path.ok_or_else(|| "missing required `--db <PATH.db>`".to_string())?;
    let sql = match exec_sql {
        Some(s) => s,
        None => {
            let mut buf = String::new();
            io::stdin()
                .read_to_string(&mut buf)
                .map_err(|e| format!("failed to read stdin: {e}"))?;
            buf
        }
    };

    let handle = load_and_verify_npkg_file(&npkg).map_err(|e| e.to_string())?;
    let runner = NpkgVfsRunner::from_verified_npkg(&handle).map_err(|e| e.to_string())?;
    let out = runner
        .run_script(&db, &sql, NpkgRunOptions { wal_mode, fsync })
        .map_err(|e| e.to_string())?;

    if json_mode {
        let json = serde_json::to_string_pretty(&out).map_err(|e| format!("json error: {e}"))?;
        println!("{json}");
    } else {
        for stmt in &out.statements {
            if let Some(status) = &stmt.integrity_status {
                println!("{status}");
            }
            for row in &stmt.rows {
                let line: Vec<String> = row
                    .iter()
                    .map(|v| match v {
                        Some(n) => n.to_string(),
                        None => String::new(),
                    })
                    .collect();
                println!("{}", line.join("|"));
            }
        }
    }
    Ok(())
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    let mut npkg_path: Option<PathBuf> = None;
    let mut json_mode = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--npkg" => {
                i += 1;
                let p = args
                    .get(i)
                    .ok_or_else(|| "missing path after --npkg".to_string())?;
                npkg_path = Some(PathBuf::from(p));
            }
            "--json" => json_mode = true,
            "-h" | "--help" => {
                print_usage();
                return Ok(());
            }
            other => return Err(format!("unknown flag `{other}` for `inspect`")),
        }
        i += 1;
    }

    let npkg = npkg_path.ok_or_else(|| "missing required `--npkg <PATH.npkg>`".to_string())?;
    let bytes = fs::read(&npkg).map_err(|e| format!("read `{}`: {e}", npkg.display()))?;
    let report = inspect_npkg_bytes(&bytes).map_err(|e| e.to_string())?;

    if json_mode {
        let json = serde_json::to_string_pretty(&report).map_err(|e| format!("json error: {e}"))?;
        println!("{json}");
    } else {
        println!(
            "format={} elf_kind={} size={} B blake3={} slices={:?} symbols={} admitted={}",
            report.format,
            report.elf_kind,
            report.total_file_len,
            report.npkg_blake3,
            report.fat_slices,
            report.symbols.len(),
            report.admitted
        );
    }
    Ok(())
}
