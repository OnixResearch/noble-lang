#![forbid(unsafe_code)]
//! `noble-core` CLI: compiles `.ncore` source into canonical, `noble-ssa`-validated
//! `StoreWorld` `.nssa` and emits structured JSON metadata.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use noble_core::{compile_to_store_world_with_store, CoreError, CoreErrorCode};
use noble_ssa::nssa_store_world_ir::StoreWorldCalleeStore;

fn print_error(err: &CoreError) {
    let payload = serde_json::json!({
        "status": "error",
        "error_code": err.code.as_str(),
        "line": err.line,
        "message": err.message,
    });
    eprintln!("{payload}");
}

fn run_cli(args: &[String]) -> Result<(), CoreError> {
    if args.len() < 2 {
        return Err(CoreError::new(
            CoreErrorCode::Parse,
            None,
            "usage: noble-core compile <file.ncore> [--out-nssa <out.nssa>] [--callee-store <path>]",
        ));
    }

    if args[1] != "compile" {
        return Err(CoreError::new(
            CoreErrorCode::Parse,
            None,
            format!(
                "unknown subcommand '{}' (expected 'compile')",
                args[1]
            ),
        ));
    }

    let mut input_path: Option<PathBuf> = None;
    let mut out_nssa: Option<PathBuf> = None;
    let mut callee_store_path: Option<PathBuf> = None;

    let mut i = 2usize;
    while i < args.len() {
        match args[i].as_str() {
            "--out-nssa" => {
                let Some(val) = args.get(i + 1) else {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        None,
                        "--out-nssa requires a file path",
                    ));
                };
                out_nssa = Some(PathBuf::from(val));
                i += 2;
            }
            "--callee-store" => {
                let Some(val) = args.get(i + 1) else {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        None,
                        "--callee-store requires a path",
                    ));
                };
                callee_store_path = Some(PathBuf::from(val));
                i += 2;
            }
            other if other.starts_with("--") => {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    None,
                    format!("unknown flag '{other}'"),
                ));
            }
            other => {
                if input_path.is_some() {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        None,
                        format!("unexpected extra positional argument '{other}'"),
                    ));
                }
                input_path = Some(PathBuf::from(other));
                i += 1;
            }
        }
    }

    let Some(in_path) = input_path else {
        return Err(CoreError::new(
            CoreErrorCode::Parse,
            None,
            "missing <file.ncore> input path",
        ));
    };

    let source = fs::read_to_string(&in_path).map_err(|e| {
        CoreError::new(
            CoreErrorCode::Io,
            None,
            format!("failed reading {}: {e}", in_path.display()),
        )
    })?;

    let sw_store = match callee_store_path {
        Some(ref p) => {
            let store = StoreWorldCalleeStore::load_from_path(p).map_err(|e| {
                CoreError::new(
                    CoreErrorCode::SsaValidation,
                    None,
                    format!("failed loading callee store ({}): {}", e.code, e.message),
                )
            })?;
            Some(store)
        }
        None => None,
    };

    let output = compile_to_store_world_with_store(&source, sw_store.as_ref())?;

    if let Some(out_path) = out_nssa {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    CoreError::new(
                        CoreErrorCode::Io,
                        None,
                        format!("failed creating directory {}: {e}", parent.display()),
                    )
                })?;
            }
        }
        fs::write(&out_path, &output.nssa).map_err(|e| {
            CoreError::new(
                CoreErrorCode::Io,
                None,
                format!("failed writing {}: {e}", out_path.display()),
            )
        })?;
    }

    let json = serde_json::to_string_pretty(&output).map_err(|e| {
        CoreError::new(
            CoreErrorCode::Io,
            None,
            format!("failed serializing compile JSON: {e}"),
        )
    })?;
    println!("{json}");
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    match run_cli(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            print_error(&err);
            ExitCode::FAILURE
        }
    }
}
