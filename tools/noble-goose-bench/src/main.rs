#![forbid(unsafe_code)]

mod elf_pack;
mod summary;

use elf_pack::{build_elf64_shared_object, extract_elf64_dynsym_sizes, SymbolBlob};
use serde_json::{json, Value};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use summary::{evaluate_goose_bench, MIN_TIMED_SAMPLES};

struct NssaKernelSpec {
    symbol: &'static str,
    filename: &'static str,
}

const NOBLE_GOOSE_KERNELS: [NssaKernelSpec; 5] = [
    NssaKernelSpec {
        symbol: "noble_records_var_sum",
        filename: "records_var_packed.nssa",
    },
    NssaKernelSpec {
        symbol: "noble_relptr_bst_exec",
        filename: "relptr_bst_pool.nssa",
    },
    NssaKernelSpec {
        symbol: "noble_csr_validate",
        filename: "csr_validate.nssa",
    },
    NssaKernelSpec {
        symbol: "noble_csr_bfs_checkfree",
        filename: "csr_bfs_checkfree.nssa",
    },
    NssaKernelSpec {
        symbol: "noble_csr_bfs_checked",
        filename: "csr_bfs_checked.nssa",
    },
];

fn blake3_hex(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

fn read_cpu_model_name() -> String {
    if let Ok(raw) = fs::read_to_string("/proc/cpuinfo") {
        for line in raw.lines() {
            if let Some(rest) = line.strip_prefix("model name") {
                if let Some((_, val)) = rest.split_once(':') {
                    return val.trim().to_owned();
                }
            }
        }
    }
    "unknown-x86_64".to_owned()
}

fn capture_tool_version(bin: &str, arg: &str) -> Result<String, String> {
    let out = Command::new(bin)
        .arg(arg)
        .output()
        .map_err(|e| format!("failed to run `{bin} {arg}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "`{bin} {arg}` exited with {:?}",
            out.status.code()
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    Ok(stdout
        .lines()
        .next()
        .unwrap_or("unknown")
        .trim()
        .to_owned())
}

fn run_checked(cmd: &mut Command, desc: &str) -> Result<Vec<u8>, String> {
    let out = cmd
        .output()
        .map_err(|e| format!("failed to spawn {desc}: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        return Err(format!(
            "{desc} failed (exit={:?})\nstdout:\n{stdout}\nstderr:\n{stderr}",
            out.status.code()
        ));
    }
    Ok(out.stdout)
}

fn parse_flag_value(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx)
        .cloned()
        .ok_or_else(|| format!("missing value for {flag}"))
}

fn write_json_pretty(path: &Path, val: &Value) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
        }
    }
    let rendered = serde_json::to_string_pretty(val)
        .map_err(|e| format!("failed to serialize JSON for {}: {e}", path.display()))?;
    fs::write(path, format!("{rendered}\n"))
        .map_err(|e| format!("failed to write {}: {e}", path.display()))
}

fn cmd_build_noble_so(args: &[String]) -> Result<(), String> {
    let mut noble_lower_bin = PathBuf::new();
    let mut nssa_dir = PathBuf::from("tools/noble-goose-bench/nssa");
    let mut prebuilt_noble_so: Option<PathBuf> = None;
    let mut out_dir = PathBuf::new();
    let mut manifest_out = PathBuf::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--noble-lower-bin" => {
                noble_lower_bin =
                    PathBuf::from(parse_flag_value(args, &mut i, "--noble-lower-bin")?);
            }
            "--nssa-dir" => {
                nssa_dir = PathBuf::from(parse_flag_value(args, &mut i, "--nssa-dir")?);
            }
            "--noble-so" => {
                let raw = parse_flag_value(args, &mut i, "--noble-so")?;
                if !raw.trim().is_empty() {
                    prebuilt_noble_so = Some(PathBuf::from(raw));
                }
            }
            "--out-dir" => {
                out_dir = PathBuf::from(parse_flag_value(args, &mut i, "--out-dir")?);
            }
            "--manifest-out" => {
                manifest_out = PathBuf::from(parse_flag_value(args, &mut i, "--manifest-out")?);
            }
            other => return Err(format!("unknown flag for build-noble-so: {other}")),
        }
        i += 1;
    }

    if out_dir.as_os_str().is_empty() || manifest_out.as_os_str().is_empty() {
        return Err("build-noble-so requires --out-dir and --manifest-out".to_owned());
    }

    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;
    let so_path = out_dir.join("libnoble_goose.so");

    if let Some(override_so) = prebuilt_noble_so {
        let bytes = fs::read(&override_so)
            .map_err(|e| format!("failed to read --noble-so {}: {e}", override_so.display()))?;
        let dynsym = extract_elf64_dynsym_sizes(&bytes)?;
        let mut sym_records = Vec::new();
        for spec in &NOBLE_GOOSE_KERNELS {
            let sz = dynsym.get(spec.symbol).copied().ok_or_else(|| {
                format!(
                    "--noble-so {} missing required exported symbol '{}'",
                    override_so.display(),
                    spec.symbol
                )
            })?;
            sym_records.push(json!({
                "symbol": spec.symbol,
                "code_bytes": sz,
            }));
        }
        fs::write(&so_path, &bytes)
            .map_err(|e| format!("failed to stage {}: {e}", so_path.display()))?;

        let manifest = json!({
            "schema": "noble-goose-build/v1",
            "trust_role": "benchmark_build_artifact_outside_tcb",
            "source_mode": "prebuilt_noble_so_override",
            "so_path": so_path.display().to_string(),
            "so_blake3": blake3_hex(&bytes),
            "so_size_bytes": bytes.len(),
            "kernel_count": sym_records.len(),
            "symbols": sym_records,
        });
        write_json_pretty(&manifest_out, &manifest)?;
        println!("build_noble_goose_so:pass");
        return Ok(());
    }

    if noble_lower_bin.as_os_str().is_empty() {
        return Err(
            "build-noble-so requires --noble-lower-bin when --noble-so override is not supplied"
                .to_owned(),
        );
    }

    let raw_dir = out_dir.join("compiled-kernels");
    fs::create_dir_all(&raw_dir)
        .map_err(|e| format!("failed to create {}: {e}", raw_dir.display()))?;

    let mut blobs: Vec<SymbolBlob> = Vec::with_capacity(NOBLE_GOOSE_KERNELS.len());
    let mut sym_records: Vec<Value> = Vec::with_capacity(NOBLE_GOOSE_KERNELS.len());

    for spec in &NOBLE_GOOSE_KERNELS {
        let ssa_path = nssa_dir.join(spec.filename);
        let ssa_bytes = fs::read(&ssa_path)
            .map_err(|e| format!("failed to read {}: {e}", ssa_path.display()))?;
        let bin_path = raw_dir.join(format!("{}.bin", spec.symbol));
        let json_path = raw_dir.join(format!("{}.json", spec.symbol));

        let stdout = run_checked(
            Command::new(&noble_lower_bin)
                .arg("compile-store-world-regalloc")
                .arg("--ssa")
                .arg(&ssa_path)
                .arg("--canonical-linked-pcc")
                .arg("--fn-name")
                .arg(spec.symbol)
                .arg("--out-bin")
                .arg(&bin_path)
                .arg("--out-json")
                .arg(&json_path),
            &format!("noble-lower compile {}", spec.filename),
        )?;

        let compile_receipt: Value = serde_json::from_slice(&stdout).map_err(|e| {
            format!(
                "failed to parse noble-lower JSON output for {}: {e}",
                spec.filename
            )
        })?;
        if compile_receipt.get("status").and_then(Value::as_str) != Some("ok") {
            return Err(format!(
                "noble-lower failed for {}: {}",
                spec.filename, compile_receipt
            ));
        }
        let code_bytes = fs::read(&bin_path)
            .map_err(|e| format!("failed to read {}: {e}", bin_path.display()))?;

        sym_records.push(json!({
            "symbol": spec.symbol,
            "nssa_file": spec.filename,
            "nssa_blake3": blake3_hex(&ssa_bytes),
            "code_bytes": code_bytes.len(),
            "code_blake3": blake3_hex(&code_bytes),
            "emit_mode": compile_receipt.get("emit_mode"),
            "static_stack_bound_bytes": compile_receipt.get("static_stack_bound_bytes"),
            "baseline_linked_text_len": compile_receipt.get("baseline_linked_text_len"),
            "linked_size_reduction_pct": compile_receipt.get("linked_size_reduction_pct"),
            "regs_allocated": compile_receipt.get("regs_allocated"),
            "spilled_slots": compile_receipt.get("spilled_slots"),
        }));

        blobs.push(SymbolBlob {
            name: spec.symbol.to_owned(),
            bytes: code_bytes,
        });
    }

    let packed = build_elf64_shared_object(&blobs)?;
    fs::write(&so_path, &packed.elf_bytes)
        .map_err(|e| format!("failed to write {}: {e}", so_path.display()))?;

    let extracted = extract_elf64_dynsym_sizes(&packed.elf_bytes)?;
    for rec in &mut sym_records {
        let sym = rec
            .get("symbol")
            .and_then(Value::as_str)
            .ok_or_else(|| "internal symbol record missing symbol".to_owned())?
            .to_owned();
        let (vaddr, size) = packed
            .symbol_offsets
            .get(&sym)
            .copied()
            .ok_or_else(|| format!("packed symbol_offsets missing '{sym}'"))?;
        if extracted.get(&sym).copied() != Some(size) {
            return Err(format!(
                "packed libnoble_goose.so .dynsym mismatch for symbol '{sym}'"
            ));
        }
        if let Some(obj) = rec.as_object_mut() {
            obj.insert("vaddr".to_owned(), json!(format!("0x{vaddr:x}")));
        }
    }

    let manifest = json!({
        "schema": "noble-goose-build/v1",
        "trust_role": "benchmark_build_artifact_outside_tcb",
        "source_mode": "compiled_from_nssa_dir",
        "nssa_dir": nssa_dir.display().to_string(),
        "so_path": so_path.display().to_string(),
        "so_blake3": blake3_hex(&packed.elf_bytes),
        "so_size_bytes": packed.elf_bytes.len(),
        "text_len_bytes": packed.text_len_bytes,
        "kernel_count": sym_records.len(),
        "symbols": sym_records,
    });
    write_json_pretty(&manifest_out, &manifest)?;
    println!("build_noble_goose_so:pass");
    Ok(())
}

fn cmd_run_bench(args: &[String]) -> Result<(), String> {
    let mut noble_so = PathBuf::new();
    let mut clang_bin = String::from("clang");
    let mut ref_c = PathBuf::from("tools/noble-goose-bench/ref_goose_kernels.c");
    let mut harness_c = PathBuf::from("tools/noble-goose-bench/zen5_goose_bench.c");
    let mut out_dir = PathBuf::new();
    let mut receipt_out = PathBuf::new();
    let mut samples: u32 = 40;
    let mut warmups: u32 = 5;
    let mut cpu: u32 = 2;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--noble-so" => {
                noble_so = PathBuf::from(parse_flag_value(args, &mut i, "--noble-so")?);
            }
            "--clang-bin" => {
                clang_bin = parse_flag_value(args, &mut i, "--clang-bin")?;
            }
            "--ref-c" => {
                ref_c = PathBuf::from(parse_flag_value(args, &mut i, "--ref-c")?);
            }
            "--harness-c" => {
                harness_c = PathBuf::from(parse_flag_value(args, &mut i, "--harness-c")?);
            }
            "--out-dir" => {
                out_dir = PathBuf::from(parse_flag_value(args, &mut i, "--out-dir")?);
            }
            "--receipt-out" => {
                receipt_out = PathBuf::from(parse_flag_value(args, &mut i, "--receipt-out")?);
            }
            "--samples" => {
                let raw = parse_flag_value(args, &mut i, "--samples")?;
                samples = raw
                    .parse::<u32>()
                    .map_err(|e| format!("invalid --samples '{raw}': {e}"))?;
            }
            "--warmups" => {
                let raw = parse_flag_value(args, &mut i, "--warmups")?;
                warmups = raw
                    .parse::<u32>()
                    .map_err(|e| format!("invalid --warmups '{raw}': {e}"))?;
            }
            "--cpu" => {
                let raw = parse_flag_value(args, &mut i, "--cpu")?;
                cpu = raw
                    .parse::<u32>()
                    .map_err(|e| format!("invalid --cpu '{raw}': {e}"))?;
            }
            other => return Err(format!("unknown flag for run-bench: {other}")),
        }
        i += 1;
    }

    if noble_so.as_os_str().is_empty()
        || out_dir.as_os_str().is_empty()
        || receipt_out.as_os_str().is_empty()
    {
        return Err("run-bench requires --noble-so, --out-dir, and --receipt-out".to_owned());
    }
    if usize::try_from(samples).unwrap_or(0) < MIN_TIMED_SAMPLES {
        return Err(format!(
            "--samples must be >= {MIN_TIMED_SAMPLES} (got {samples})"
        ));
    }

    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;

    let o2_so = out_dir.join("libref_goose_o2.so");
    let o3_so = out_dir.join("libref_goose_o3_native.so");
    let harness_bin = out_dir.join("zen5_goose_bench");

    let _ = run_checked(
        Command::new(&clang_bin)
            .args([
                "-std=c99",
                "-O2",
                "-fPIC",
                "-shared",
                "-Wall",
                "-Wextra",
                "-Werror",
            ])
            .arg(&ref_c)
            .arg("-o")
            .arg(&o2_so),
        "compile libref_goose_o2.so",
    )?;

    let _ = run_checked(
        Command::new(&clang_bin)
            .env("NIX_ENFORCE_NO_NATIVE", "0")
            .args([
                "-std=c99",
                "-O3",
                "-march=native",
                "-fPIC",
                "-shared",
                "-Wall",
                "-Wextra",
                "-Werror",
            ])
            .arg(&ref_c)
            .arg("-o")
            .arg(&o3_so),
        "compile libref_goose_o3_native.so",
    )?;

    let _ = run_checked(
        Command::new(&clang_bin)
            .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness_c)
            .args(["-ldl", "-lm", "-o"])
            .arg(&harness_bin),
        "compile zen5_goose_bench",
    )?;

    let noble_bytes = fs::read(&noble_so)
        .map_err(|e| format!("failed to read {}: {e}", noble_so.display()))?;
    let o2_bytes =
        fs::read(&o2_so).map_err(|e| format!("failed to read {}: {e}", o2_so.display()))?;
    let o3_bytes =
        fs::read(&o3_so).map_err(|e| format!("failed to read {}: {e}", o3_so.display()))?;

    let noble_sizes = extract_elf64_dynsym_sizes(&noble_bytes)?;
    let o2_sizes = extract_elf64_dynsym_sizes(&o2_bytes)?;
    let o3_sizes = extract_elf64_dynsym_sizes(&o3_bytes)?;

    let bench_stdout = run_checked(
        Command::new(&harness_bin)
            .arg("--noble-so")
            .arg(&noble_so)
            .arg("--clang-o2-so")
            .arg(&o2_so)
            .arg("--clang-o3-native-so")
            .arg(&o3_so)
            .arg("--samples")
            .arg(samples.to_string())
            .arg("--warmups")
            .arg(warmups.to_string())
            .arg("--cpu")
            .arg(cpu.to_string()),
        "run zen5_goose_bench",
    )?;

    let mut raw_bench: Value = serde_json::from_slice(&bench_stdout)
        .map_err(|e| format!("failed to parse zen5_goose_bench JSON: {e}"))?;

    if let Some(entries) = raw_bench.get_mut("entries").and_then(Value::as_array_mut) {
        for entry in entries.iter_mut() {
            let compiler = entry
                .get("compiler")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned();
            let sym = entry
                .get("symbol")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned();
            let size_map = match compiler.as_str() {
                "noble_regalloc" => &noble_sizes,
                "clang_o2" => &o2_sizes,
                "clang_o3_native" => &o3_sizes,
                other => {
                    return Err(format!("unknown benchmark compiler '{other}'"));
                }
            };
            let code_bytes = size_map.get(&sym).copied().ok_or_else(|| {
                format!("ELF64 .dynsym missing symbol '{sym}' for compiler '{compiler}'")
            })?;
            if let Some(obj) = entry.as_object_mut() {
                obj.insert("code_bytes".to_owned(), json!(code_bytes));
            }
        }
    }

    let clang_version = capture_tool_version(&clang_bin, "--version")?;
    let passed = raw_bench.get("passed").and_then(Value::as_bool) == Some(true);
    let receipt = json!({
        "schema": "noble-goose-bench-receipt/v1",
        "trust_role": "benchmark_raw_measurement_outside_tcb",
        "passed": passed,
        "cpu_model": read_cpu_model_name(),
        "clang_version": clang_version,
        "clang_o2_flags": "-std=c99 -O2 -fPIC -shared -Wall -Wextra -Werror",
        "clang_o3_native_flags": "NIX_ENFORCE_NO_NATIVE=0 -std=c99 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror",
        "noble_so_blake3": blake3_hex(&noble_bytes),
        "clang_o2_so_blake3": blake3_hex(&o2_bytes),
        "clang_o3_native_so_blake3": blake3_hex(&o3_bytes),
        "benchmark": raw_bench,
    });

    write_json_pretty(&receipt_out, &receipt)?;
    if !passed {
        return Err("zen5_goose_bench reported failed equivalence or tamper control".to_owned());
    }
    println!("run_goose_flat_bench:pass");
    Ok(())
}

fn cmd_summarize_and_gate(args: &[String]) -> Result<(), String> {
    let mut build_json_path = PathBuf::new();
    let mut bench_json_path = PathBuf::new();
    let mut out_json = PathBuf::new();
    let mut out_md = PathBuf::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--build-json" => {
                build_json_path = PathBuf::from(parse_flag_value(args, &mut i, "--build-json")?);
            }
            "--bench-json" => {
                bench_json_path = PathBuf::from(parse_flag_value(args, &mut i, "--bench-json")?);
            }
            "--out-json" => {
                out_json = PathBuf::from(parse_flag_value(args, &mut i, "--out-json")?);
            }
            "--out-md" => {
                out_md = PathBuf::from(parse_flag_value(args, &mut i, "--out-md")?);
            }
            other => return Err(format!("unknown flag for summarize-and-gate: {other}")),
        }
        i += 1;
    }

    if build_json_path.as_os_str().is_empty()
        || bench_json_path.as_os_str().is_empty()
        || out_json.as_os_str().is_empty()
        || out_md.as_os_str().is_empty()
    {
        return Err(
            "summarize-and-gate requires --build-json, --bench-json, --out-json, and --out-md"
                .to_owned(),
        );
    }

    let read_json = |p: &Path| -> Result<Value, String> {
        let raw = fs::read_to_string(p)
            .map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        serde_json::from_str(&raw).map_err(|e| format!("failed to parse {}: {e}", p.display()))
    };

    let build_manifest = read_json(&build_json_path)?;
    let raw_receipt = read_json(&bench_json_path)?;
    let eval = evaluate_goose_bench(&build_manifest, &raw_receipt);

    write_json_pretty(&out_json, &eval.verdict_json)?;
    if let Some(parent) = out_md.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
        }
    }
    fs::write(&out_md, &eval.markdown)
        .map_err(|e| format!("failed to write {}: {e}", out_md.display()))?;

    if eval.all_passed {
        println!("noble-goose-bench:all-passed");
    } else {
        println!("noble-goose-bench:denied");
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let res = match args.get(1).map(String::as_str) {
        Some("build-noble-so") => cmd_build_noble_so(&args[2..]),
        Some("run-bench") => cmd_run_bench(&args[2..]),
        Some("summarize-and-gate") => cmd_summarize_and_gate(&args[2..]),
        _ => Err(
            "Usage: noble-goose-bench <build-noble-so|run-bench|summarize-and-gate> [args...]"
                .to_owned(),
        ),
    };
    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("ERROR: {msg}");
            ExitCode::FAILURE
        }
    }
}
