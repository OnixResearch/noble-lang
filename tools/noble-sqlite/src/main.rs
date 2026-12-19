#![forbid(unsafe_code)]

use std::env;
use std::io::{self, Read};
use std::process::ExitCode;

use noble_sqlite::{Database, JsonQueryOutput, QueryResult};

fn print_usage() {
    eprintln!("Usage: noble-sqlite <db_path|:memory:> [--exec <SQL>] [--json]");
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {}", msg);
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        print_usage();
        return if args.is_empty() {
            Err("missing database path".to_string())
        } else {
            Ok(())
        };
    }

    let mut db_path: Option<String> = None;
    let mut exec_sql: Option<String> = None;
    let mut json_mode = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--exec" | "-e" => {
                i += 1;
                let sql = args
                    .get(i)
                    .ok_or_else(|| "missing SQL argument after --exec".to_string())?;
                exec_sql = Some(sql.clone());
            }
            "--json" => {
                json_mode = true;
            }
            arg if arg.starts_with('-') => {
                return Err(format!("unknown flag '{}'", arg));
            }
            arg => {
                if db_path.is_some() {
                    return Err(format!("unexpected positional argument '{}'", arg));
                }
                db_path = Some(arg.to_string());
            }
        }
        i += 1;
    }

    let path = db_path.ok_or_else(|| "missing database path".to_string())?;
    let mut db = if path == ":memory:" {
        Database::open_in_memory().map_err(|e| e.to_string())?
    } else {
        Database::open(&path).map_err(|e| e.to_string())?
    };

    let sql = match exec_sql {
        Some(s) => s,
        None => {
            let mut buf = String::new();
            io::stdin()
                .read_to_string(&mut buf)
                .map_err(|e| format!("failed to read stdin: {}", e))?;
            buf
        }
    };

    let results = db.execute_script(&sql).map_err(|e| e.to_string())?;
    emit_results(&results, json_mode)?;
    db.checkpoint().map_err(|e| e.to_string())?;
    Ok(())
}

fn emit_results(results: &[QueryResult], json_mode: bool) -> Result<(), String> {
    if json_mode {
        let non_empty: Vec<JsonQueryOutput> = results
            .iter()
            .filter(|r| !r.columns.is_empty() || r.rows_affected > 0)
            .map(JsonQueryOutput::from)
            .collect();
        let text = if non_empty.len() == 1 {
            serde_json::to_string_pretty(&non_empty[0]).map_err(|e| e.to_string())?
        } else {
            serde_json::to_string_pretty(&non_empty).map_err(|e| e.to_string())?
        };
        println!("{}", text);
        return Ok(());
    }

    for res in results {
        for row in &res.rows {
            println!("{}", row.to_pipe_line());
        }
    }
    Ok(())
}
