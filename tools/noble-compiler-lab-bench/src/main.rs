#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const REQUIRED_CRYPTO_KERNELS: [&str; 9] = [
    "noble_chacha20_block",
    "noble_poly1305_mac",
    "noble_keccak_f1600",
    "noble_mlkem1024_ntt",
    "noble_mlkem1024_ntt_cached",
    "noble_mldsa87_ntt",
    "noble_mldsa87_ntt_cached",
    "noble_sha3_sponge_absorb_pad",
    "noble_rfc8439_ct_verify",
];

const MIN_TIMED_SAMPLES: usize = 30;

fn blake3_file_hex(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed to read {} for blake3: {e}", path.display()))?;
    Ok(blake3::hash(&bytes).to_hex().to_string())
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, String> {
    let slice = bytes
        .get(off..off + 2)
        .ok_or_else(|| format!("ELF64 truncated reading u16 at offset {off}"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, String> {
    let slice = bytes
        .get(off..off + 4)
        .ok_or_else(|| format!("ELF64 truncated reading u32 at offset {off}"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, String> {
    let slice = bytes
        .get(off..off + 8)
        .ok_or_else(|| format!("ELF64 truncated reading u64 at offset {off}"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_cstr(bytes: &[u8], start: usize) -> Result<String, String> {
    if start >= bytes.len() {
        return Err(format!("ELF64 string offset {start} out of bounds"));
    }
    let tail = &bytes[start..];
    let nul_pos = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| format!("ELF64 unterminated string at offset {start}"))?;
    String::from_utf8(tail[..nul_pos].to_vec())
        .map_err(|e| format!("ELF64 invalid UTF-8 symbol name at offset {start}: {e}"))
}

/// Pure, safe ELF64 `.dynsym` (SHT_DYNSYM = 11) and `PT_DYNAMIC` symbol size extractor.
/// Supports both standard Clang-emitted `.so`s (via `SHT_DYNSYM` section header) and
/// minimal `libnoble_crypto.so` (via `PT_DYNAMIC` `DT_SYMTAB`/`DT_STRTAB`/`DT_HASH`).
fn extract_elf64_dynsym_sizes(bytes: &[u8]) -> Result<BTreeMap<String, u64>, String> {
    if bytes.len() < 64 {
        return Err("ELF64 image shorter than 64-byte header".to_owned());
    }
    if bytes.get(0..4) != Some(&[0x7f, b'E', b'L', b'F']) {
        return Err("invalid ELF magic".to_owned());
    }
    if bytes.get(4) != Some(&2) || bytes.get(5) != Some(&1) {
        return Err("only ELF64 little-endian objects are supported".to_owned());
    }

    let mut symbols = BTreeMap::new();

    // Strategy 1: Scan section headers for SHT_DYNSYM (11) or SHT_SYMTAB (2).
    let e_shoff = usize::try_from(read_u64_le(bytes, 40)?)
        .map_err(|_| "ELF64 e_shoff overflows usize".to_owned())?;
    let e_shentsize = usize::from(read_u16_le(bytes, 58)?);
    let e_shnum = usize::from(read_u16_le(bytes, 60)?);

    if e_shoff != 0 && e_shentsize >= 64 && e_shnum > 0 {
        for idx in 0..e_shnum {
            let sh_base = e_shoff
                .checked_add(idx.saturating_mul(e_shentsize))
                .ok_or_else(|| "ELF64 section header offset overflow".to_owned())?;
            let sh_type = read_u32_le(bytes, sh_base + 4)?;
            if sh_type != 11 && sh_type != 2 {
                continue;
            }
            let sh_offset = usize::try_from(read_u64_le(bytes, sh_base + 24)?)
                .map_err(|_| "ELF64 sh_offset overflow".to_owned())?;
            let sh_size = usize::try_from(read_u64_le(bytes, sh_base + 32)?)
                .map_err(|_| "ELF64 sh_size overflow".to_owned())?;
            let sh_link = usize::try_from(read_u32_le(bytes, sh_base + 40)?)
                .map_err(|_| "ELF64 sh_link overflow".to_owned())?;
            let sh_entsize = usize::try_from(read_u64_le(bytes, sh_base + 56)?)
                .map_err(|_| "ELF64 sh_entsize overflow".to_owned())?;
            if sh_entsize < 24 || sh_link >= e_shnum {
                continue;
            }
            let str_sh_base = e_shoff + sh_link * e_shentsize;
            let str_off = usize::try_from(read_u64_le(bytes, str_sh_base + 24)?)
                .map_err(|_| "ELF64 strtab sh_offset overflow".to_owned())?;
            let str_size = usize::try_from(read_u64_le(bytes, str_sh_base + 32)?)
                .map_err(|_| "ELF64 strtab sh_size overflow".to_owned())?;
            let strtab = bytes
                .get(str_off..str_off.saturating_add(str_size))
                .ok_or_else(|| "ELF64 strtab section out of bounds".to_owned())?;

            let count = sh_size / sh_entsize;
            for sym_i in 0..count {
                let sym_off = sh_offset + sym_i * sh_entsize;
                let st_name = usize::try_from(read_u32_le(bytes, sym_off)?)
                    .map_err(|_| "st_name overflow".to_owned())?;
                let st_info = *bytes
                    .get(sym_off + 4)
                    .ok_or_else(|| "st_info out of bounds".to_owned())?;
                let st_size = read_u64_le(bytes, sym_off + 16)?;
                let st_type = st_info & 0x0f;
                if st_name != 0 && st_type == 2 && st_size > 0 {
                    let name = read_cstr(strtab, st_name)?;
                    symbols.entry(name).or_insert(st_size);
                }
            }
        }
    }

    // Strategy 2: Fallback to PT_DYNAMIC (for minimal sectionless-dynsym ET_DYN like libnoble_crypto.so).
    if symbols.is_empty() {
        let e_phoff = usize::try_from(read_u64_le(bytes, 32)?)
            .map_err(|_| "ELF64 e_phoff overflow".to_owned())?;
        let e_phentsize = usize::from(read_u16_le(bytes, 54)?);
        let e_phnum = usize::from(read_u16_le(bytes, 56)?);

        let mut dyn_off: Option<usize> = None;
        let mut dyn_sz: usize = 0;
        let mut loads: Vec<(u64, u64, u64)> = Vec::new();

        for i in 0..e_phnum {
            let ph = e_phoff + i * e_phentsize;
            let p_type = read_u32_le(bytes, ph)?;
            let p_offset = read_u64_le(bytes, ph + 8)?;
            let p_vaddr = read_u64_le(bytes, ph + 16)?;
            let p_filesz = read_u64_le(bytes, ph + 32)?;
            if p_type == 1 {
                loads.push((p_vaddr, p_filesz, p_offset));
            } else if p_type == 2 {
                dyn_off = Some(
                    usize::try_from(p_offset).map_err(|_| "PT_DYNAMIC offset overflow".to_owned())?,
                );
                dyn_sz =
                    usize::try_from(p_filesz).map_err(|_| "PT_DYNAMIC size overflow".to_owned())?;
            }
        }

        let vaddr_to_off = |va: u64| -> Result<usize, String> {
            for &(seg_va, seg_sz, seg_off) in &loads {
                if va >= seg_va && va < seg_va.saturating_add(seg_sz) {
                    let delta = va - seg_va;
                    return usize::try_from(seg_off.saturating_add(delta))
                        .map_err(|_| "vaddr mapping overflow".to_owned());
                }
            }
            Err(format!("vaddr 0x{va:x} not mapped in PT_LOAD"))
        };

        if let Some(d_off) = dyn_off {
            let mut dt_hash: Option<u64> = None;
            let mut dt_strtab: Option<u64> = None;
            let mut dt_symtab: Option<u64> = None;
            let mut dt_strsz: Option<usize> = None;
            let mut dt_syment: usize = 24;

            let entries = dyn_sz / 16;
            for i in 0..entries {
                let tag = read_u64_le(bytes, d_off + i * 16)?;
                let val = read_u64_le(bytes, d_off + i * 16 + 8)?;
                match tag {
                    0 => break,
                    4 => dt_hash = Some(val),
                    5 => dt_strtab = Some(val),
                    6 => dt_symtab = Some(val),
                    10 => {
                        dt_strsz = Some(
                            usize::try_from(val).map_err(|_| "DT_STRSZ overflow".to_owned())?,
                        );
                    }
                    11 => {
                        dt_syment =
                            usize::try_from(val).map_err(|_| "DT_SYMENT overflow".to_owned())?;
                    }
                    _ => {}
                }
            }

            if let (Some(h_va), Some(str_va), Some(sym_va), Some(str_sz)) =
                (dt_hash, dt_strtab, dt_symtab, dt_strsz)
            {
                let h_off = vaddr_to_off(h_va)?;
                let nchain = usize::try_from(read_u32_le(bytes, h_off + 4)?)
                    .map_err(|_| "DT_HASH nchain overflow".to_owned())?;
                let str_off = vaddr_to_off(str_va)?;
                let sym_off_base = vaddr_to_off(sym_va)?;
                let strtab = bytes
                    .get(str_off..str_off.saturating_add(str_sz))
                    .ok_or_else(|| "DT_STRTAB out of bounds".to_owned())?;

                for sym_i in 0..nchain {
                    let sym_off = sym_off_base + sym_i * dt_syment;
                    let st_name = usize::try_from(read_u32_le(bytes, sym_off)?)
                        .map_err(|_| "st_name overflow".to_owned())?;
                    let st_info = *bytes
                        .get(sym_off + 4)
                        .ok_or_else(|| "st_info out of bounds".to_owned())?;
                    let st_size = read_u64_le(bytes, sym_off + 16)?;
                    let st_type = st_info & 0x0f;
                    if st_name != 0 && st_type == 2 && st_size > 0 {
                        let name = read_cstr(strtab, st_name)?;
                        symbols.entry(name).or_insert(st_size);
                    }
                }
            }
        }
    }

    Ok(symbols)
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

fn clean_dir_if_exists(dir: &Path) -> Result<(), String> {
    if dir.exists() {
        fs::remove_dir_all(dir)
            .map_err(|e| format!("failed to clean {}: {e}", dir.display()))?;
    }
    Ok(())
}

fn parse_flag_value(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx)
        .cloned()
        .ok_or_else(|| format!("missing value for {flag}"))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct StoreWorldProbeResult {
    kernel_path: String,
    exit_code: Option<i32>,
    verdict: String,
    err_code: String,
    detail: String,
    upstream_gap_note: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CompilerLabBenchRowSummary {
    backend: String,
    size: u64,
    seed: u64,
    cache: String,
    outcome: String,
    measured_samples: usize,
    compilation_p50_ns: Option<f64>,
    execution_p50_ns: Option<f64>,
    total_p50_ns: Option<f64>,
    total_p99_ns: Option<f64>,
}

fn cmd_run_compiler_lab_nssa(args: &[String]) -> Result<(), String> {
    let mut compiler_lab_bin = PathBuf::new();
    let mut corpus_path = PathBuf::from("tools/noble-compiler-lab-bench/nssa0_corpus.jsonl");
    let mut clang_bin = String::from("clang");
    let mut out_dir = PathBuf::new();
    let mut receipt_out = PathBuf::new();
    let mut bench_samples: u32 = 5;
    let mut jit_bench_samples: u32 = 10;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--compiler-lab-bin" => {
                compiler_lab_bin = PathBuf::from(parse_flag_value(args, &mut i, "--compiler-lab-bin")?);
            }
            "--corpus" => {
                corpus_path = PathBuf::from(parse_flag_value(args, &mut i, "--corpus")?);
            }
            "--clang-bin" => {
                clang_bin = parse_flag_value(args, &mut i, "--clang-bin")?;
            }
            "--out-dir" => {
                out_dir = PathBuf::from(parse_flag_value(args, &mut i, "--out-dir")?);
            }
            "--receipt-out" => {
                receipt_out = PathBuf::from(parse_flag_value(args, &mut i, "--receipt-out")?);
            }
            "--bench-samples" => {
                let raw = parse_flag_value(args, &mut i, "--bench-samples")?;
                bench_samples = raw
                    .parse::<u32>()
                    .map_err(|e| format!("invalid --bench-samples '{raw}': {e}"))?;
            }
            "--jit-bench-samples" => {
                let raw = parse_flag_value(args, &mut i, "--jit-bench-samples")?;
                jit_bench_samples = raw
                    .parse::<u32>()
                    .map_err(|e| format!("invalid --jit-bench-samples '{raw}': {e}"))?;
            }
            other => return Err(format!("unknown flag for run-compiler-lab-nssa: {other}")),
        }
        i += 1;
    }

    if compiler_lab_bin.as_os_str().is_empty()
        || out_dir.as_os_str().is_empty()
        || receipt_out.as_os_str().is_empty()
    {
        return Err(
            "run-compiler-lab-nssa requires --compiler-lab-bin, --out-dir, and --receipt-out"
                .to_owned(),
        );
    }

    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;

    let compiler_lab_blake3 = blake3_file_hex(&compiler_lab_bin)?;
    let compiler_lab_version = capture_tool_version(
        &compiler_lab_bin.to_string_lossy(),
        "--version",
    )?;
    let corpus_blake3 = blake3_file_hex(&corpus_path)?;

    // 1. Run `compiler-lab noble-ssa-diff` with `--regalloc-checker --strict-all-pass --jit-bench-samples`.
    let diff_dir = out_dir.join("noble-ssa-diff");
    clean_dir_if_exists(&diff_dir)?;
    let diff_stdout = run_checked(
        Command::new(&compiler_lab_bin)
            .arg("noble-ssa-diff")
            .arg("--batch-jsonl")
            .arg(&corpus_path)
            .arg("--opt-level")
            .arg("speed")
            .arg("--regalloc-checker")
            .arg("--strict-all-pass")
            .arg("--jit-bench-samples")
            .arg(jit_bench_samples.to_string())
            .arg("--out")
            .arg(&diff_dir),
        "compiler-lab noble-ssa-diff",
    )?;
    let diff_json: Value = serde_json::from_slice(&diff_stdout)
        .map_err(|e| format!("failed to parse compiler-lab noble-ssa-diff JSON: {e}"))?;

    // 2. Negative control: `compiler-lab noble-ssa-score --inject-fault-control`.
    let fault_ssa_path = out_dir.join("fault_probe.nssa");
    let fault_ssa_src = "\
fn fault_probe(%a: i64, %b: i64) -> i64 {
  %t0 = i64.xor %a, %b
  %t1 = i64.mul %t0, 3329
  ret %t1
}
";
    fs::write(&fault_ssa_path, fault_ssa_src)
        .map_err(|e| format!("failed to write {}: {e}", fault_ssa_path.display()))?;
    let fault_dir = out_dir.join("fault-control");
    clean_dir_if_exists(&fault_dir)?;
    let fault_out = Command::new(&compiler_lab_bin)
        .arg("noble-ssa-score")
        .arg("--candidate")
        .arg(&fault_ssa_path)
        .arg("--candidate-id")
        .arg("fault-control-probe")
        .arg("--regalloc-checker")
        .arg("--inject-fault-control")
        .arg("--out")
        .arg(&fault_dir)
        .output()
        .map_err(|e| format!("failed to spawn compiler-lab fault control: {e}"))?;
    let fault_json: Value = serde_json::from_slice(&fault_out.stdout)
        .map_err(|e| format!("failed to parse fault-control JSON: {e}"))?;
    let fault_control_rejected = !fault_out.status.success()
        && fault_json.get("ok").and_then(Value::as_bool) == Some(false)
        && fault_json.get("verdict").and_then(Value::as_str) == Some("NEURAL_FUZZ_DISCREPANCY")
        && fault_json.get("err_code").and_then(Value::as_str) == Some("E_SSA_FUZZ_DISCREPANCY");

    // 3. Honest StoreWorld `.nssa` compatibility probe (documents upstream gap transparently).
    let mut store_world_probes = Vec::new();
    for rel_path in [
        "kernels/crypto/chacha20_block.nssa",
        "tools/noble-smp-spsc-bench/smp_tso_spsc_handoff.nssa",
    ] {
        let p = Path::new(rel_path);
        if !p.exists() {
            continue;
        }
        let probe_out = Command::new(&compiler_lab_bin)
            .arg("noble-ssa-score")
            .arg("--candidate")
            .arg(p)
            .arg("--candidate-id")
            .arg("store-world-probe")
            .output()
            .map_err(|e| format!("failed to run StoreWorld probe on {rel_path}: {e}"))?;
        let parsed: Value = serde_json::from_slice(&probe_out.stdout).unwrap_or_else(|_| {
            json!({
                "verdict": "UNPARSEABLE",
                "err_code": "E_UNKNOWN",
                "detail": String::from_utf8_lossy(&probe_out.stderr).trim().to_owned()
            })
        });
        store_world_probes.push(StoreWorldProbeResult {
            kernel_path: rel_path.to_owned(),
            exit_code: probe_out.status.code(),
            verdict: parsed
                .get("verdict")
                .and_then(Value::as_str)
                .unwrap_or("UNKNOWN")
                .to_owned(),
            err_code: parsed
                .get("err_code")
                .and_then(Value::as_str)
                .unwrap_or("UNKNOWN")
                .to_owned(),
            detail: parsed
                .get("detail")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned(),
            upstream_gap_note: "OnixResearch/compiler-lab src/noble_ssa/core.rs currently supports scalar noble-ssa/0 only (no @pre, buf.u8, const, let mut, if/for, or StoreWorld ops)".to_owned(),
        });
    }

    // 4. Run unified multi-lane `compiler-lab benchmark` (`--lane clif,c --clif-profile ordinary,checked --c-native`).
    let bench_dir = out_dir.join("compiler-lab-benchmark");
    clean_dir_if_exists(&bench_dir)?;
    let _bench_stdout = run_checked(
        Command::new(&compiler_lab_bin)
            .arg("benchmark")
            .arg("--group")
            .arg("compilers")
            .arg("--lane")
            .arg("clif,c")
            .arg("--clif-profile")
            .arg("ordinary,checked")
            .arg("--c-native")
            .arg("--c-compiler")
            .arg(&clang_bin)
            .arg("--sizes")
            .arg("3,24")
            .arg("--seeds")
            .arg("1")
            .arg("--warmup")
            .arg("1")
            .arg("--samples")
            .arg(bench_samples.to_string())
            .arg("--cache")
            .arg("warm")
            .arg("--timeout-ms")
            .arg("120000")
            .arg("--min-free-mib")
            .arg("128")
            .arg("--out")
            .arg(&bench_dir),
        "compiler-lab benchmark --lane clif,c --c-native",
    )?;

    let mut bench_rows = Vec::new();
    let mut all_bench_rows_passed = true;
    let report_path = bench_dir.join("report.json");
    let report_bytes = fs::read(&report_path)
        .map_err(|e| format!("failed to read {}: {e}", report_path.display()))?;
    let report_blake3 = blake3::hash(&report_bytes).to_hex().to_string();
    let bench_report: Value = serde_json::from_slice(&report_bytes)
        .map_err(|e| format!("failed to parse benchmark report.json: {e}"))?;

    if let Some(rows) = bench_report.get("rows").and_then(Value::as_array) {
        for row in rows {
            let outcome = row
                .get("outcome")
                .and_then(Value::as_str)
                .unwrap_or("unknown")
                .to_owned();
            if outcome != "pass" {
                all_bench_rows_passed = false;
            }
            let measured_samples = row
                .get("samples")
                .and_then(Value::as_array)
                .map(|arr| {
                    arr.iter()
                        .filter(|s| s.get("warmup").and_then(Value::as_bool) == Some(false))
                        .count()
                })
                .unwrap_or(0);
            let dists = row.get("distributions");
            bench_rows.push(CompilerLabBenchRowSummary {
                backend: row
                    .get("backend")
                    .and_then(Value::as_str)
                    .unwrap_or("unknown")
                    .to_owned(),
                size: row.get("size").and_then(Value::as_u64).unwrap_or(0),
                seed: row.get("seed").and_then(Value::as_u64).unwrap_or(0),
                cache: row
                    .get("cache")
                    .and_then(Value::as_str)
                    .unwrap_or("unknown")
                    .to_owned(),
                outcome,
                measured_samples,
                compilation_p50_ns: dists
                    .and_then(|d| d.get("compilation"))
                    .and_then(|v| v.get("p50_ns"))
                    .and_then(Value::as_f64),
                execution_p50_ns: dists
                    .and_then(|d| d.get("execution"))
                    .and_then(|v| v.get("p50_ns"))
                    .and_then(Value::as_f64),
                total_p50_ns: dists
                    .and_then(|d| d.get("total"))
                    .and_then(|v| v.get("p50_ns"))
                    .and_then(Value::as_f64),
                total_p99_ns: dists
                    .and_then(|d| d.get("total"))
                    .and_then(|v| v.get("p99_ns"))
                    .and_then(Value::as_f64),
            });
        }
    } else {
        all_bench_rows_passed = false;
    }

    let diff_ok = diff_json.get("ok").and_then(Value::as_bool) == Some(true)
        && diff_json.get("verdict").and_then(Value::as_str) == Some("PASS")
        && diff_json.get("discrepancy_count").and_then(Value::as_u64) == Some(0)
        && diff_json.get("baseline_mismatch_count").and_then(Value::as_u64) == Some(0);

    let passed = diff_ok && fault_control_rejected && all_bench_rows_passed && !bench_rows.is_empty();

    let receipt = json!({
        "schema": "noble-compiler-lab-nssa-receipt/v1",
        "passed": passed,
        "compiler_lab_version": compiler_lab_version,
        "compiler_lab_blake3": compiler_lab_blake3,
        "corpus_blake3": corpus_blake3,
        "jit_bench_samples": jit_bench_samples,
        "noble_ssa_diff": diff_json,
        "fault_control": {
            "rejected_fail_closed": fault_control_rejected,
            "verdict": fault_json.get("verdict"),
            "err_code": fault_json.get("err_code"),
            "discrepancy_count": fault_json.get("discrepancy_count"),
        },
        "store_world_nssa_probes": store_world_probes,
        "compiler_lab_benchmark": {
            "report_blake3": report_blake3,
            "lanes": ["clif", "c"],
            "c_native_enabled": true,
            "all_rows_passed": all_bench_rows_passed,
            "row_count": bench_rows.len(),
            "cache_state": "warm",
            "requested_samples": bench_samples,
            "rows": bench_rows,
        }
    });

    if let Some(parent) = receipt_out.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    }
    let rendered = serde_json::to_string_pretty(&receipt)
        .map_err(|e| format!("failed to serialize Arm A receipt: {e}"))?;
    fs::write(&receipt_out, format!("{rendered}\n"))
        .map_err(|e| format!("failed to write {}: {e}", receipt_out.display()))?;

    if !passed {
        return Err("Arm A compiler-lab noble-ssa + benchmark gate failed".to_owned());
    }
    println!("run_compiler_lab_nssa_bench:pass");
    Ok(())
}

fn cmd_run_zen5_crypto_so(args: &[String]) -> Result<(), String> {
    let mut so_dir = PathBuf::new();
    let mut clang_bin = String::from("clang");
    let mut ref_c = PathBuf::from("tools/noble-compiler-lab-bench/ref_crypto_kernels.c");
    let mut harness_c = PathBuf::from("tools/noble-compiler-lab-bench/zen5_crypto_so_bench.c");
    let mut out_dir = PathBuf::new();
    let mut receipt_out = PathBuf::new();
    let mut samples: u32 = 40;
    let mut warmups: u32 = 5;
    let mut cpu: u32 = 2;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--so-dir" => so_dir = PathBuf::from(parse_flag_value(args, &mut i, "--so-dir")?),
            "--clang-bin" => clang_bin = parse_flag_value(args, &mut i, "--clang-bin")?,
            "--ref-c" => ref_c = PathBuf::from(parse_flag_value(args, &mut i, "--ref-c")?),
            "--harness-c" => harness_c = PathBuf::from(parse_flag_value(args, &mut i, "--harness-c")?),
            "--out-dir" => out_dir = PathBuf::from(parse_flag_value(args, &mut i, "--out-dir")?),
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
            other => return Err(format!("unknown flag for run-zen5-crypto-so: {other}")),
        }
        i += 1;
    }

    if so_dir.as_os_str().is_empty()
        || out_dir.as_os_str().is_empty()
        || receipt_out.as_os_str().is_empty()
    {
        return Err(
            "run-zen5-crypto-so requires --so-dir, --out-dir, and --receipt-out".to_owned(),
        );
    }
    if usize::try_from(samples).unwrap_or(0) < MIN_TIMED_SAMPLES {
        return Err(format!(
            "--samples must be >= {MIN_TIMED_SAMPLES} (got {samples})"
        ));
    }

    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;

    let noble_so = so_dir.join("libnoble_crypto.so");
    let manifest_path = so_dir.join("noble-crypto-manifest.json");
    let manifest_raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read {}: {e}", manifest_path.display()))?;
    let manifest: Value = serde_json::from_str(&manifest_raw)
        .map_err(|e| format!("failed to parse {}: {e}", manifest_path.display()))?;

    let o2_so = out_dir.join("libref_crypto_o2.so");
    let o3_so = out_dir.join("libref_crypto_o3_native.so");
    let harness_bin = out_dir.join("zen5_crypto_so_bench");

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
        "compile libref_crypto_o2.so",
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
        "compile libref_crypto_o3_native.so",
    )?;

    let _ = run_checked(
        Command::new(&clang_bin)
            .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness_c)
            .args(["-ldl", "-lm", "-o"])
            .arg(&harness_bin),
        "compile zen5_crypto_so_bench",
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
        "run zen5_crypto_so_bench",
    )?;

    let mut raw_bench: Value = serde_json::from_slice(&bench_stdout)
        .map_err(|e| format!("failed to parse zen5_crypto_so_bench JSON: {e}"))?;

    let manifest_unverified_rx = manifest
        .get("unverified_rx_bytes")
        .and_then(Value::as_u64)
        .ok_or_else(|| "noble-crypto-manifest.json missing unverified_rx_bytes".to_owned())?;

    if let Some(kernels) = raw_bench.get_mut("kernels").and_then(Value::as_array_mut) {
        for entry in kernels.iter_mut() {
            let sym = entry
                .get("symbol")
                .and_then(Value::as_str)
                .ok_or_else(|| "benchmark kernel entry missing symbol".to_owned())?
                .to_owned();
            let elf_sym = entry
                .get("elf_symbol")
                .and_then(Value::as_str)
                .unwrap_or(&sym)
                .to_owned();
            let ref_sym = entry
                .get("ref_symbol")
                .and_then(Value::as_str)
                .ok_or_else(|| "benchmark kernel entry missing ref_symbol".to_owned())?
                .to_owned();
            let noble_code_bytes = noble_sizes
                .get(&elf_sym)
                .copied()
                .ok_or_else(|| format!("ELF64 .dynsym missing Noble symbol '{elf_sym}'"))?;
            let o2_code_bytes = o2_sizes
                .get(&ref_sym)
                .copied()
                .ok_or_else(|| format!("ELF64 .dynsym missing Clang -O2 symbol '{ref_sym}'"))?;
            let o3_code_bytes = o3_sizes.get(&ref_sym).copied().ok_or_else(|| {
                format!("ELF64 .dynsym missing Clang -O3 -march=native symbol '{ref_sym}'")
            })?;

            if let Some(obj) = entry.as_object_mut() {
                obj.insert("code_bytes".to_owned(), json!(noble_code_bytes));
                obj.insert("clang_o2_code_bytes".to_owned(), json!(o2_code_bytes));
                obj.insert(
                    "clang_o3_native_code_bytes".to_owned(),
                    json!(o3_code_bytes),
                );
                obj.insert(
                    "unverified_rx_bytes".to_owned(),
                    json!(manifest_unverified_rx),
                );
            }
        }
    }

    let clang_version = capture_tool_version(&clang_bin, "--version")?;
    let receipt = json!({
        "schema": "noble-zen5-crypto-so-bench-receipt/v1",
        "passed": raw_bench.get("passed").and_then(Value::as_bool) == Some(true) && manifest_unverified_rx == 0,
        "cpu_model": read_cpu_model_name(),
        "clang_version": clang_version,
        "clang_o2_flags": "-std=c99 -O2 -fPIC -shared -Wall -Wextra -Werror",
        "clang_o3_native_flags": "NIX_ENFORCE_NO_NATIVE=0 -std=c99 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror",
        "git_commit": manifest.get("git_commit"),
        "abi_id": manifest.get("abi_id"),
        "noble_so_blake3": blake3::hash(&noble_bytes).to_hex().to_string(),
        "clang_o2_so_blake3": blake3::hash(&o2_bytes).to_hex().to_string(),
        "clang_o3_native_so_blake3": blake3::hash(&o3_bytes).to_hex().to_string(),
        "noble_text_len_bytes": manifest.get("text_len_bytes"),
        "unverified_rx_bytes": manifest_unverified_rx,
        "benchmark": raw_bench,
    });

    if let Some(parent) = receipt_out.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    }
    let rendered = serde_json::to_string_pretty(&receipt)
        .map_err(|e| format!("failed to serialize Arm B receipt: {e}"))?;
    fs::write(&receipt_out, format!("{rendered}\n"))
        .map_err(|e| format!("failed to write {}: {e}", receipt_out.display()))?;

    if receipt.get("passed").and_then(Value::as_bool) != Some(true) {
        return Err("Arm B Zen 5 crypto .so benchmark gate failed".to_owned());
    }
    println!("run_zen5_crypto_so_bench:pass");
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct GateFlags {
    build_so: bool,
    compiler_lab_nssa_diff: bool,
    compiler_lab_fault_control: bool,
    compiler_lab_benchmark: bool,
    zen5_zero_mismatches: bool,
    zen5_zero_unverified_rx: bool,
    zen5_all_9_kernels_complete: bool,
    zen5_raw_samples_complete: bool,
}

impl GateFlags {
    fn all_passed(&self) -> bool {
        self.build_so
            && self.compiler_lab_nssa_diff
            && self.compiler_lab_fault_control
            && self.compiler_lab_benchmark
            && self.zen5_zero_mismatches
            && self.zen5_zero_unverified_rx
            && self.zen5_all_9_kernels_complete
            && self.zen5_raw_samples_complete
    }
}

/// Pure deterministic benchmark gate evaluator (Functional Core).
fn evaluate_benchmark_gates(
    build_so: &Value,
    compiler_lab: &Value,
    zen5_bench: &Value,
) -> (bool, Value) {
    let build_so_ok = build_so.get("kernel_count").and_then(Value::as_u64) == Some(9)
        && build_so.get("unverified_rx_bytes").and_then(Value::as_u64) == Some(0)
        && build_so.get("trailing_padding_bytes").and_then(Value::as_u64) == Some(0);

    let diff = compiler_lab.get("noble_ssa_diff");
    let diff_total = diff
        .and_then(|d| d.get("total_candidates"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let diff_equiv = diff
        .and_then(|d| d.get("baseline_equivalent_count"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let diff_jit_timings_ok = diff
        .and_then(|d| d.get("per_candidate"))
        .and_then(Value::as_array)
        .is_some_and(|cands| {
            !cands.is_empty()
                && cands.iter().all(|c| {
                    c.get("jit_timing").is_some_and(|jt| {
                        jt.get("samples").and_then(Value::as_u64).unwrap_or(0) >= 5
                            && jt
                                .get("ns_per_iter_median")
                                .and_then(Value::as_f64)
                                .is_some_and(|v| v.is_finite() && v > 0.0)
                    })
                })
        });
    let compiler_lab_nssa_diff_ok = diff.and_then(|d| d.get("ok")).and_then(Value::as_bool)
        == Some(true)
        && diff.and_then(|d| d.get("verdict")).and_then(Value::as_str) == Some("PASS")
        && diff.and_then(|d| d.get("discrepancy_count")).and_then(Value::as_u64) == Some(0)
        && diff.and_then(|d| d.get("baseline_mismatch_count")).and_then(Value::as_u64) == Some(0)
        && diff_total >= 4
        && diff_equiv == diff_total
        && diff_jit_timings_ok;

    let compiler_lab_fault_control_ok = compiler_lab
        .get("fault_control")
        .and_then(|f| f.get("rejected_fail_closed"))
        .and_then(Value::as_bool)
        == Some(true);

    let bench_obj = compiler_lab.get("compiler_lab_benchmark");
    let compiler_lab_benchmark_ok = bench_obj
        .and_then(|b| b.get("all_rows_passed"))
        .and_then(Value::as_bool)
        == Some(true)
        && bench_obj
            .and_then(|b| b.get("row_count"))
            .and_then(Value::as_u64)
            .unwrap_or(0)
            >= 4
        && bench_obj
            .and_then(|b| b.get("rows"))
            .and_then(Value::as_array)
            .is_some_and(|rows| {
                !rows.is_empty()
                    && rows.iter().any(|r| {
                        r.get("backend")
                            .and_then(Value::as_str)
                            .is_some_and(|b| b.contains("O3-native"))
                    })
                    && rows.iter().all(|r| {
                        r.get("outcome").and_then(Value::as_str) == Some("pass")
                            && r.get("measured_samples").and_then(Value::as_u64).unwrap_or(0) >= 2
                            && r.get("total_p50_ns")
                                .and_then(Value::as_f64)
                                .is_some_and(|v| v.is_finite() && v > 0.0)
                    })
            });

    let bench_inner = zen5_bench.get("benchmark");
    let zen5_zero_mismatches = zen5_bench.get("passed").and_then(Value::as_bool) == Some(true)
        && bench_inner
            .and_then(|b| b.get("passed"))
            .and_then(Value::as_bool)
            == Some(true)
        && bench_inner
            .and_then(|b| b.get("equivalence_mismatches"))
            .and_then(Value::as_u64)
            == Some(0)
        && bench_inner
            .and_then(|b| b.get("equivalence_vectors_checked"))
            .and_then(Value::as_u64)
            .unwrap_or(0)
            >= 72;

    let zen5_zero_unverified_rx =
        zen5_bench.get("unverified_rx_bytes").and_then(Value::as_u64) == Some(0);

    let mut seen_kernels: BTreeMap<String, Value> = BTreeMap::new();
    let mut raw_samples_ok = true;

    if let Some(kernels) = bench_inner
        .and_then(|b| b.get("kernels"))
        .and_then(Value::as_array)
    {
        for k in kernels {
            let Some(sym) = k.get("symbol").and_then(Value::as_str) else {
                raw_samples_ok = false;
                continue;
            };
            let code_bytes = k.get("code_bytes").and_then(Value::as_u64).unwrap_or(0);
            let stack_bytes = k
                .get("stack_bound_bytes")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let k_unverified = k
                .get("unverified_rx_bytes")
                .and_then(Value::as_u64)
                .unwrap_or(1);
            let k_mm = k
                .get("equivalence_mismatches")
                .and_then(Value::as_u64)
                .unwrap_or(1);

            let impl_samples_valid = |key: &str| -> bool {
                k.get(key)
                    .and_then(|v| v.get("raw_samples_ns_per_op"))
                    .and_then(Value::as_array)
                    .is_some_and(|arr| {
                        arr.len() >= MIN_TIMED_SAMPLES
                            && arr
                                .iter()
                                .all(|x| x.as_f64().is_some_and(|f| f.is_finite() && f > 0.0))
                    })
            };

            if code_bytes == 0
                || stack_bytes == 0
                || k_unverified != 0
                || k_mm != 0
                || !impl_samples_valid("noble")
                || !impl_samples_valid("clang_o2")
                || !impl_samples_valid("clang_o3_native")
            {
                raw_samples_ok = false;
            }

            seen_kernels.insert(
                sym.to_owned(),
                json!({
                    "symbol": sym,
                    "code_bytes": code_bytes,
                    "clang_o2_code_bytes": k.get("clang_o2_code_bytes"),
                    "clang_o3_native_code_bytes": k.get("clang_o3_native_code_bytes"),
                    "stack_bound_bytes": stack_bytes,
                    "unverified_rx_bytes": k_unverified,
                    "noble_median_ns": k.get("noble").and_then(|v| v.get("median_ns")),
                    "noble_p95_ns": k.get("noble").and_then(|v| v.get("p95_ns")),
                    "noble_p99_ns": k.get("noble").and_then(|v| v.get("p99_ns")),
                    "noble_throughput_mib_per_s": k.get("noble").and_then(|v| v.get("throughput_mib_per_s")),
                    "clang_o2_median_ns": k.get("clang_o2").and_then(|v| v.get("median_ns")),
                    "clang_o3_native_median_ns": k.get("clang_o3_native").and_then(|v| v.get("median_ns")),
                    "ratio_vs_clang_o2": k.get("ratio_vs_clang_o2"),
                    "ratio_vs_clang_o3_native": k.get("ratio_vs_clang_o3_native"),
                }),
            );
        }
    } else {
        raw_samples_ok = false;
    }

    let zen5_all_9_kernels_complete = REQUIRED_CRYPTO_KERNELS
        .iter()
        .all(|sym| seen_kernels.contains_key(*sym));

    let gates = GateFlags {
        build_so: build_so_ok,
        compiler_lab_nssa_diff: compiler_lab_nssa_diff_ok,
        compiler_lab_fault_control: compiler_lab_fault_control_ok,
        compiler_lab_benchmark: compiler_lab_benchmark_ok,
        zen5_zero_mismatches,
        zen5_zero_unverified_rx,
        zen5_all_9_kernels_complete,
        zen5_raw_samples_complete: raw_samples_ok && zen5_all_9_kernels_complete,
    };

    let all_passed = gates.all_passed();
    let kernel_summaries: Vec<Value> = REQUIRED_CRYPTO_KERNELS
        .iter()
        .filter_map(|sym| seen_kernels.get(*sym).cloned())
        .collect();

    let verdict = json!({
        "schema": "noble-compiler-lab-bench-verdict/v1",
        "trust_role": "lattice-dag-benchmark-verdict",
        "all_gates_passed": all_passed,
        "git_commit": build_so.get("git_commit"),
        "abi_id": build_so.get("abi_id"),
        "so_blake3": build_so.get("so_blake3"),
        "unverified_rx_bytes": build_so.get("unverified_rx_bytes"),
        "cpu_model": zen5_bench.get("cpu_model"),
        "clang_version": zen5_bench.get("clang_version"),
        "compiler_lab_version": compiler_lab.get("compiler_lab_version"),
        "compiler_lab_blake3": compiler_lab.get("compiler_lab_blake3"),
        "arm_a_nssa_summary": {
            "total_candidates": diff_total,
            "baseline_equivalent_count": diff_equiv,
            "discrepancy_count": diff.and_then(|d| d.get("discrepancy_count")),
            "improved_cost_count": diff.and_then(|d| d.get("improved_cost_count")),
            "mean_cost_reduction_ratio": diff.and_then(|d| d.get("mean_cost_reduction_ratio")),
            "best_cost_reduction_ratio": diff.and_then(|d| d.get("best_cost_reduction_ratio")),
            "compiler_lab_bench_rows": bench_obj.and_then(|b| b.get("row_count")),
        },
        "arm_b_zen5_crypto_summary": kernel_summaries,
        "gates": gates,
    });

    (all_passed, verdict)
}

fn cmd_summarize_and_gate(args: &[String]) -> Result<(), String> {
    let mut build_so_path = PathBuf::new();
    let mut compiler_lab_path = PathBuf::new();
    let mut zen5_bench_path = PathBuf::new();
    let mut out_json = PathBuf::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--build-so-json" => {
                build_so_path = PathBuf::from(parse_flag_value(args, &mut i, "--build-so-json")?);
            }
            "--compiler-lab-json" => {
                compiler_lab_path =
                    PathBuf::from(parse_flag_value(args, &mut i, "--compiler-lab-json")?);
            }
            "--zen5-bench-json" => {
                zen5_bench_path =
                    PathBuf::from(parse_flag_value(args, &mut i, "--zen5-bench-json")?);
            }
            "--out-json" => {
                out_json = PathBuf::from(parse_flag_value(args, &mut i, "--out-json")?);
            }
            other => return Err(format!("unknown flag for summarize-and-gate: {other}")),
        }
        i += 1;
    }

    if build_so_path.as_os_str().is_empty()
        || compiler_lab_path.as_os_str().is_empty()
        || zen5_bench_path.as_os_str().is_empty()
        || out_json.as_os_str().is_empty()
    {
        return Err(
            "summarize-and-gate requires --build-so-json, --compiler-lab-json, --zen5-bench-json, and --out-json"
                .to_owned(),
        );
    }

    let read_json = |p: &Path| -> Result<Value, String> {
        let raw = fs::read_to_string(p)
            .map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        serde_json::from_str(&raw).map_err(|e| format!("failed to parse {}: {e}", p.display()))
    };

    let build_so = read_json(&build_so_path)?;
    let compiler_lab = read_json(&compiler_lab_path)?;
    let zen5_bench = read_json(&zen5_bench_path)?;

    let (all_passed, verdict) = evaluate_benchmark_gates(&build_so, &compiler_lab, &zen5_bench);

    if let Some(parent) = out_json.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    }
    let rendered = serde_json::to_string_pretty(&verdict)
        .map_err(|e| format!("failed to serialize benchmark verdict: {e}"))?;
    fs::write(&out_json, format!("{rendered}\n"))
        .map_err(|e| format!("failed to write {}: {e}", out_json.display()))?;

    if all_passed {
        println!("noble-compiler-lab-bench:all-passed");
    } else {
        println!("noble-compiler-lab-bench:denied");
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let res = match args.get(1).map(String::as_str) {
        Some("run-compiler-lab-nssa") => cmd_run_compiler_lab_nssa(&args[2..]),
        Some("run-zen5-crypto-so") => cmd_run_zen5_crypto_so(&args[2..]),
        Some("summarize-and-gate") => cmd_summarize_and_gate(&args[2..]),
        _ => Err(
            "Usage: noble-compiler-lab-bench <run-compiler-lab-nssa|run-zen5-crypto-so|summarize-and-gate> [args...]"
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

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_valid_inputs() -> (Value, Value, Value) {
        let build_so = json!({
            "git_commit": "44ea2d7d",
            "abi_id": "abi",
            "so_blake3": "hash",
            "kernel_count": 9,
            "unverified_rx_bytes": 0,
            "trailing_padding_bytes": 0,
        });
        let compiler_lab = json!({
            "compiler_lab_version": "compiler-lab 0.1.1",
            "compiler_lab_blake3": "clb3",
            "noble_ssa_diff": {
                "ok": true,
                "verdict": "PASS",
                "total_candidates": 7,
                "baseline_equivalent_count": 7,
                "baseline_mismatch_count": 0,
                "discrepancy_count": 0,
                "improved_cost_count": 7,
                "mean_cost_reduction_ratio": 1.25,
                "best_cost_reduction_ratio": 1.50,
                "per_candidate": [
                    {
                        "id": "mlkem1024_barrett_reduce",
                        "jit_timing": {
                            "samples": 10,
                            "iters_per_sample": 1000,
                            "ns_per_iter_median": 2.5
                        }
                    }
                ]
            },
            "fault_control": {
                "rejected_fail_closed": true,
            },
            "compiler_lab_benchmark": {
                "all_rows_passed": true,
                "row_count": 4,
                "rows": [
                    {"backend": "clif-speed", "outcome": "pass", "measured_samples": 5, "total_p50_ns": 500000.0},
                    {"backend": "c-O0", "outcome": "pass", "measured_samples": 5, "total_p50_ns": 600000.0},
                    {"backend": "c-O2", "outcome": "pass", "measured_samples": 5, "total_p50_ns": 700000.0},
                    {"backend": "c-O3-native", "outcome": "pass", "measured_samples": 5, "total_p50_ns": 800000.0}
                ]
            }
        });
        let samples: Vec<f64> = (0..30).map(|i| 10.0 + f64::from(i) * 0.1).collect();
        let kernels: Vec<Value> = REQUIRED_CRYPTO_KERNELS
            .iter()
            .map(|sym| {
                json!({
                    "symbol": sym,
                    "code_bytes": 512,
                    "clang_o2_code_bytes": 256,
                    "clang_o3_native_code_bytes": 320,
                    "stack_bound_bytes": 256,
                    "unverified_rx_bytes": 0,
                    "equivalence_mismatches": 0,
                    "ratio_vs_clang_o2": 2.0,
                    "ratio_vs_clang_o3_native": 2.5,
                    "noble": {"median_ns": 20.0, "p95_ns": 21.0, "p99_ns": 22.0, "throughput_mib_per_s": 500.0, "raw_samples_ns_per_op": samples},
                    "clang_o2": {"median_ns": 10.0, "raw_samples_ns_per_op": samples},
                    "clang_o3_native": {"median_ns": 8.0, "raw_samples_ns_per_op": samples},
                })
            })
            .collect();
        let zen5_bench = json!({
            "passed": true,
            "cpu_model": "AMD Zen 5",
            "clang_version": "clang 21.1.8",
            "unverified_rx_bytes": 0,
            "benchmark": {
                "passed": true,
                "equivalence_vectors_checked": 72,
                "equivalence_mismatches": 0,
                "kernels": kernels,
            }
        });
        (build_so, compiler_lab, zen5_bench)
    }

    #[test]
    fn gate_evaluator_accepts_complete_passing_inputs() {
        let (b, c, z) = synthetic_valid_inputs();
        let (passed, verdict) = evaluate_benchmark_gates(&b, &c, &z);
        assert!(passed, "expected pass, got {verdict}");
        assert_eq!(verdict["all_gates_passed"], Value::Bool(true));
    }

    #[test]
    fn gate_evaluator_rejects_unverified_rx_bytes() {
        let (mut b, c, mut z) = synthetic_valid_inputs();
        b["unverified_rx_bytes"] = json!(16);
        z["unverified_rx_bytes"] = json!(16);
        let (passed, verdict) = evaluate_benchmark_gates(&b, &c, &z);
        assert!(!passed);
        assert_eq!(verdict["gates"]["build_so"], Value::Bool(false));
        assert_eq!(verdict["gates"]["zen5_zero_unverified_rx"], Value::Bool(false));
    }

    #[test]
    fn gate_evaluator_rejects_equivalence_mismatch_and_insufficient_samples() {
        let (b, c, mut z) = synthetic_valid_inputs();
        z["benchmark"]["equivalence_mismatches"] = json!(1);
        z["benchmark"]["kernels"][0]["noble"]["raw_samples_ns_per_op"] = json!([10.0, 11.0]);
        let (passed, verdict) = evaluate_benchmark_gates(&b, &c, &z);
        assert!(!passed);
        assert_eq!(verdict["gates"]["zen5_zero_mismatches"], Value::Bool(false));
        assert_eq!(
            verdict["gates"]["zen5_raw_samples_complete"],
            Value::Bool(false)
        );
    }

    #[test]
    fn gate_evaluator_rejects_compiler_lab_discrepancy_or_fault_control_bypass() {
        let (b, mut c, z) = synthetic_valid_inputs();
        c["noble_ssa_diff"]["discrepancy_count"] = json!(1);
        c["fault_control"]["rejected_fail_closed"] = json!(false);
        let (passed, verdict) = evaluate_benchmark_gates(&b, &c, &z);
        assert!(!passed);
        assert_eq!(
            verdict["gates"]["compiler_lab_nssa_diff"],
            Value::Bool(false)
        );
        assert_eq!(
            verdict["gates"]["compiler_lab_fault_control"],
            Value::Bool(false)
        );
    }

    #[test]
    fn gate_evaluator_rejects_missing_cached_zeta_ntt_row() {
        let (b, c, mut z) = synthetic_valid_inputs();
        if let Some(arr) = z["benchmark"]["kernels"].as_array_mut() {
            arr.retain(|k| k["symbol"] != "noble_mlkem1024_ntt_cached");
        }
        let (passed, verdict) = evaluate_benchmark_gates(&b, &c, &z);
        assert!(!passed);
        assert_eq!(
            verdict["gates"]["zen5_all_9_kernels_complete"],
            Value::Bool(false)
        );
    }

    #[test]
    fn elf64_extractor_rejects_truncated_and_non_elf_inputs() {
        assert!(extract_elf64_dynsym_sizes(b"short").is_err());
        let mut bogus = vec![0u8; 64];
        bogus[0..4].copy_from_slice(b"NOPE");
        assert!(extract_elf64_dynsym_sizes(&bogus).is_err());
    }
}
