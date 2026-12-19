#![forbid(unsafe_code)]
//! CLI for `noble-nostd-to-nssa`:
//! - `noble-nostd-to-nssa convert <IN.rs> --out-dir <DIR> [--fn <NAME>] [--compile-x86] [--compile-wasm] [--json]`
//! - `noble-nostd-to-nssa scan <IN.rs> [--json]`

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use noble_nostd_to_nssa::{
    compile_nssa_to_wasm, compile_nssa_to_x86, convert_nostd_file, ConversionReport,
    ConvertOptions, FunctionConversionStatus,
};

fn usage() -> &'static str {
    "Usage:\n  \
     noble-nostd-to-nssa convert <IN.rs> --out-dir <DIR> [--fn <NAME>] [--compile-x86] [--compile-wasm] [--json]\n  \
     noble-nostd-to-nssa scan <IN.rs> [--json]"
}

fn print_human_report(report: &ConversionReport) {
    println!(
        "source={} blake3={} consts={} enums={} structs={} verus_stripped={} test_stripped={}",
        report.source_path,
        report.source_blake3,
        report.const_count,
        report.enum_count,
        report.struct_count,
        report.stripped_verus_items,
        report.stripped_test_items
    );
    println!(
        "trust_role={} execution_admitted={} source_verified={} converted={} rejected={} report_blake3={}",
        report.trust_role,
        report.execution_admitted,
        report.source_verified,
        report.converted_count,
        report.rejected_count,
        report.report_blake3
    );
    for f in &report.functions {
        match f {
            FunctionConversionStatus::Converted {
                fn_name,
                line,
                col,
                arity,
                ssa_blake3,
                nssa_source: _,
                abi_params: _,
                return_encoding: _,
                compiled,
            } => {
                let extra = match compiled {
                    Some(c) => format!(
                        " x86_bytes={:?} wasm_bytes={:?}",
                        c.x86_text_len, c.wasm_len
                    ),
                    None => String::new(),
                };
                println!(
                    "  [CONVERTED] {fn_name} (line {line}, col {col}, arity={arity}) ssa_blake3={ssa_blake3}{extra}"
                );
            }
            FunctionConversionStatus::Rejected {
                fn_name,
                line,
                col,
                code,
                reason,
            } => {
                println!(
                    "  [REJECTED]  {fn_name} (line {line}, col {col}) {code}: {reason}"
                );
            }
        }
    }
}

fn write_converted_artifacts(
    out_dir: &Path,
    report: &ConversionReport,
    compile_x86: bool,
    compile_wasm: bool,
) -> Result<(), String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create out-dir `{}`: {e}", out_dir.display()))?;

    for f in &report.functions {
        if let FunctionConversionStatus::Converted {
            fn_name,
            line: _,
            col: _,
            arity: _,
            ssa_blake3: _,
            nssa_source,
            abi_params: _,
            return_encoding: _,
            compiled: _,
        } = f
        {
            let nssa_path = out_dir.join(format!("{fn_name}.nssa"));
            fs::write(&nssa_path, nssa_source)
                .map_err(|e| format!("failed to write `{}`: {e}", nssa_path.display()))?;
            if compile_x86 {
                let art = compile_nssa_to_x86(nssa_source)?;
                let bin_path = out_dir.join(format!("{fn_name}.x86_64.bin"));
                fs::write(&bin_path, &art.text_bytes)
                    .map_err(|e| format!("failed to write `{}`: {e}", bin_path.display()))?;
            }
            if compile_wasm {
                let wart = compile_nssa_to_wasm(nssa_source).map_err(|e| e.to_string())?;
                let wasm_path = out_dir.join(format!("{fn_name}.wasm"));
                fs::write(&wasm_path, &wart.wasm_bytes)
                    .map_err(|e| format!("failed to write `{}`: {e}", wasm_path.display()))?;
            }
        }
    }

    let report_json = serde_json::to_string_pretty(report)
        .map_err(|e| format!("failed to serialize conversion report: {e}"))?;
    let report_path = out_dir.join("conversion-report.json");
    fs::write(&report_path, report_json)
        .map_err(|e| format!("failed to write `{}`: {e}", report_path.display()))?;
    Ok(())
}

fn run_cli() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(cmd) = args.first().map(String::as_str) else {
        return Err(usage().to_string());
    };

    match cmd {
        "scan" => {
            if args.len() < 2 {
                return Err(usage().to_string());
            }
            let in_path = PathBuf::from(&args[1]);
            let mut json_out = false;
            let mut i = 2usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--json" => json_out = true,
                    other => return Err(format!("unknown flag `{other}`\n{}", usage())),
                }
                i = i.saturating_add(1);
            }
            let opts = ConvertOptions {
                only_fn: None,
                compile_x86: false,
                compile_wasm: false,
            };
            let report = convert_nostd_file(&in_path, &opts)?;
            if json_out {
                let txt = serde_json::to_string_pretty(&report)
                    .map_err(|e| format!("json error: {e}"))?;
                println!("{txt}");
            } else {
                print_human_report(&report);
            }
            Ok(())
        }
        "convert" => {
            if args.len() < 2 {
                return Err(usage().to_string());
            }
            let in_path = PathBuf::from(&args[1]);
            let mut out_dir: Option<PathBuf> = None;
            let mut only_fn: Option<String> = None;
            let mut compile_x86 = false;
            let mut compile_wasm = false;
            let mut json_out = false;

            let mut i = 2usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--out-dir" => {
                        i = i.saturating_add(1);
                        let val = args
                            .get(i)
                            .ok_or_else(|| "missing value after `--out-dir`".to_string())?;
                        out_dir = Some(PathBuf::from(val));
                    }
                    "--fn" => {
                        i = i.saturating_add(1);
                        let val = args
                            .get(i)
                            .ok_or_else(|| "missing value after `--fn`".to_string())?;
                        only_fn = Some(val.clone());
                    }
                    "--compile-x86" => compile_x86 = true,
                    "--compile-wasm" => compile_wasm = true,
                    "--json" => json_out = true,
                    other => return Err(format!("unknown flag `{other}`\n{}", usage())),
                }
                i = i.saturating_add(1);
            }

            let out_dir = out_dir.ok_or_else(|| {
                format!("`convert` requires `--out-dir <DIR>`\n{}", usage())
            })?;
            let opts = ConvertOptions {
                only_fn: only_fn.clone(),
                compile_x86,
                compile_wasm,
            };
            let report = convert_nostd_file(&in_path, &opts)?;
            if let Some(target_fn) = &only_fn {
                if report.functions.is_empty() {
                    return Err(format!(
                        "function `{target_fn}` not found in `{}`",
                        in_path.display()
                    ));
                }
                if report.converted_count == 0 {
                    if let Some(FunctionConversionStatus::Rejected {
                        fn_name,
                        line,
                        col,
                        code,
                        reason,
                    }) = report.functions.first()
                    {
                        return Err(format!(
                            "{code} in `{fn_name}` (line {line}, col {col}): {reason}"
                        ));
                    }
                }
            }
            write_converted_artifacts(&out_dir, &report, compile_x86, compile_wasm)?;
            if json_out {
                let txt = serde_json::to_string_pretty(&report)
                    .map_err(|e| format!("json error: {e}"))?;
                println!("{txt}");
            } else {
                print_human_report(&report);
            }
            Ok(())
        }
        "-h" | "--help" => {
            println!("{}", usage());
            Ok(())
        }
        other => Err(format!("unknown subcommand `{other}`\n{}", usage())),
    }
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
