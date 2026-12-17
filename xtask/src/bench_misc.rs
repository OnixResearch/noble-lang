#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

use crate::util;

const DEFAULT_CLANG_BIN: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
const PINNED_BUN_BIN: &str =
    "/nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin";
const PINNED_LEAN_BIN: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";
const PINNED_CARGO_DIRS: [&str; 2] = [
    "/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin",
    "/nix/store/zs89x63sd9q0rvrlb9f4bwg4v0ka7jfw-rust-default-1.96.0-nightly-2026-03-21/bin",
];

#[derive(Debug, Clone, PartialEq, Eq)]
struct SmpSpscBenchArgs {
    help: bool,
    transfers: u64,
    prod_cpu: u64,
    cons_cpu: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LevenshteinBindTarget {
    Blocks,
    Myers,
    RegMyers,
}

impl LevenshteinBindTarget {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "blocks" => Ok(Self::Blocks),
            "myers" => Ok(Self::Myers),
            "regmyers" => Ok(Self::RegMyers),
            other => Err(format!(
                "unknown levenshtein-bind target `{other}` (expected blocks|myers|regmyers)"
            )),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct LevenshteinBindArgs {
    help: bool,
    target: LevenshteinBindTarget,
    out_dir: PathBuf,
}

fn smp_spsc_bench_usage() -> &'static str {
    "\
Usage: cargo xtask smp-spsc-bench [TRANSFERS [PROD_CPU [CONS_CPU]]]

Extract Lean-proved x86_64 SMP TSO SPSC handoff bytes from
verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean, compile
tools/noble-smp-spsc-bench/smp_tso_spsc_bench.c, and run the benchmark.

Defaults:
  TRANSFERS  2000000
  PROD_CPU   0
  CONS_CPU   2

Options:
  -h, --help  Show this help message and exit
"
}

fn autoresearch_usage() -> &'static str {
    "\
Usage: cargo xtask autoresearch

Measure live, ungameable metrics directly from on-disk Lean proofs, Rust TCB
sources, and live AMD Zen 5 machine-code execution:
  - METRIC poly1305_median_ns=<measured>
  - METRIC noble_pcc_prod_loc=<measured>
  - METRIC total_optb_rust_tcb_prod_loc=<measured>
  - METRIC crypto_so_total_text_bytes=<measured>
  - METRIC canonical_lean_proof_files=<measured>

Environment overrides:
  NOBLE_RSI_PIN_CPU           CPU core for Zen 5 Poly1305 bench (default: 2)
  NOBLE_AUTORESEARCH_SAMPLES  Sample count (default: 61)
  NOBLE_AUTORESEARCH_ITERS    Iterations per sample (default: 2000)

Options:
  -h, --help  Show this help message and exit
"
}

fn autoresearch_checks_usage() -> &'static str {
    "\
Usage: cargo xtask autoresearch-checks

Run all 5 mandatory fail-closed correctness and TCB anti-cheating gates:
  1. TCB hygiene & production-LOC ratchet (cargo xtask check-tcb-hygiene)
  2. TCB rule ledger & bedrock lock (noble-ci-gates check-tcb-rule-ledger, 31/31)
  3. cargo-octet static policy gate (0 errors)
  4. Standalone zero-compiler-dep verifier tests (noble-witness-check)
  5. 4-layer spec dossier & M1 subsumption verification (noble-spec-dossier)

Options:
  -h, --help  Show this help message and exit
"
}

fn levenshtein_bind_usage() -> &'static str {
    "\
Usage: cargo xtask levenshtein-bind <blocks|myers|regmyers> <OUT_DIR>

Bind exact, previously timed Levenshtein/search artifacts against their pinned
source, Lean model image, raw binary, executable PT_LOAD ELF slice, and (for
regmyers) committed location reports, verifying 4 or 5 1-bit tamper refusals.

Targets:
  blocks    Verify blocks.nssa / blocks.bin / blocks.so / <OUT_DIR>.lean/model.bin (4 refusals)
  myers     Verify levenshtein.nssa / myers.bin / myers.so / <OUT_DIR>.lean/model.bin (4 refusals)
  regmyers  Verify RegMyers, SupMyers, and LitFind + location reports (5 refusals each)

Options:
  -h, --help  Show this help message and exit
"
}

fn parse_smp_spsc_bench_args(args: &[String]) -> Result<SmpSpscBenchArgs, String> {
    if args.iter().any(|a| a == "-h" || a == "--help") {
        return Ok(SmpSpscBenchArgs {
            help: true,
            transfers: 2_000_000,
            prod_cpu: 0,
            cons_cpu: 2,
        });
    }
    for a in args {
        if a.starts_with('-') {
            return Err(format!("unknown option `{a}` (try --help)"));
        }
    }
    if args.len() > 3 {
        return Err(format!(
            "expected at most 3 positional arguments [transfers] [prod_cpu] [cons_cpu], got {}",
            args.len()
        ));
    }
    let transfers = match args.first() {
        Some(v) => v
            .parse::<u64>()
            .map_err(|_| format!("invalid TRANSFERS `{v}` (expected unsigned integer)"))?,
        None => 2_000_000,
    };
    let prod_cpu = match args.get(1) {
        Some(v) => v
            .parse::<u64>()
            .map_err(|_| format!("invalid PROD_CPU `{v}` (expected unsigned integer)"))?,
        None => 0,
    };
    let cons_cpu = match args.get(2) {
        Some(v) => v
            .parse::<u64>()
            .map_err(|_| format!("invalid CONS_CPU `{v}` (expected unsigned integer)"))?,
        None => 2,
    };
    Ok(SmpSpscBenchArgs {
        help: false,
        transfers,
        prod_cpu,
        cons_cpu,
    })
}

fn parse_no_arg_cmd(args: &[String]) -> Result<bool, String> {
    match args {
        [] => Ok(false),
        [flag] if flag == "-h" || flag == "--help" => Ok(true),
        [other, ..] => Err(format!("unknown argument `{other}` (try --help)")),
    }
}

fn parse_levenshtein_bind_args(args: &[String]) -> Result<LevenshteinBindArgs, String> {
    if args.iter().any(|a| a == "-h" || a == "--help") {
        return Ok(LevenshteinBindArgs {
            help: true,
            target: LevenshteinBindTarget::Blocks,
            out_dir: PathBuf::new(),
        });
    }
    if args.len() != 2 {
        return Err(format!(
            "expected `<blocks|myers|regmyers> <out_dir>`, got {} arg(s)\n\n{}",
            args.len(),
            levenshtein_bind_usage()
        ));
    }
    let target = LevenshteinBindTarget::parse(&args[0])?;
    let out_dir = PathBuf::from(&args[1]);
    if args[1].is_empty() {
        return Err("<out_dir> must not be empty".to_string());
    }
    Ok(LevenshteinBindArgs {
        help: false,
        target,
        out_dir,
    })
}

fn is_executable(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn resolve_rust_bin(repo_root: &Path, name: &str, env_key: &str) -> Result<PathBuf, String> {
    if let Ok(v) = env::var(env_key) {
        if !v.is_empty() {
            let p = PathBuf::from(&v);
            if is_executable(&p) {
                return Ok(p);
            }
            if let Some(found) = util::find_in_path(&v) {
                return Ok(found);
            }
        }
    }
    let mut candidates = vec![
        repo_root.join("target/release").join(name),
        repo_root.join("target/debug").join(name),
    ];
    if let Ok(td) = env::var("CARGO_TARGET_DIR") {
        if !td.is_empty() {
            candidates.push(PathBuf::from(&td).join("release").join(name));
            candidates.push(PathBuf::from(&td).join("debug").join(name));
        }
    }
    if let Ok(home) = env::var("HOME") {
        if !home.is_empty() {
            candidates.push(PathBuf::from(home).join(".cargo-target/release").join(name));
        }
    }
    for cand in candidates {
        if is_executable(&cand) {
            return Ok(cand);
        }
    }
    if let Some(found) = util::find_in_path(name) {
        return Ok(found);
    }
    Err(format!(
        "required Rust binary '{name}' not found (build with `cargo build --release`)"
    ))
}

fn resolve_clang_bin() -> Result<PathBuf, String> {
    if let Ok(v) = env::var("NOBLE_CLANG_BIN") {
        if !v.is_empty() {
            let p = PathBuf::from(&v);
            if is_executable(&p) {
                return Ok(p);
            }
        }
    }
    let pinned = PathBuf::from(DEFAULT_CLANG_BIN);
    if is_executable(&pinned) {
        return Ok(pinned);
    }
    if let Some(p) = util::find_in_path("cc") {
        return Ok(p);
    }
    let fallback = PathBuf::from("/run/current-system/sw/bin/clang");
    if is_executable(&fallback) {
        return Ok(fallback);
    }
    Err("required binary 'clang'/'cc' not found in PATH or pinned Nix store".to_string())
}

pub fn run_smp_spsc_bench(args: &[String]) -> Result<(), String> {
    let opts = parse_smp_spsc_bench_args(args)?;
    if opts.help {
        print!("{}", smp_spsc_bench_usage());
        return Ok(());
    }

    let repo_root = util::repo_root()?;
    let bench_dir = repo_root.join("tools/noble-smp-spsc-bench");
    let lean_proof = repo_root.join("verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean");
    if !lean_proof.is_file() {
        return Err(format!("missing Lean proof: {}", lean_proof.display()));
    }

    let nwt_bin = resolve_rust_bin(
        &repo_root,
        "noble-workflow-tools",
        "NOBLE_WORKFLOW_TOOLS_BIN",
    )?;
    let cc_bin = if let Ok(cc) = env::var("CC") {
        if !cc.is_empty() {
            util::find_in_path(&cc).unwrap_or_else(|| PathBuf::from(cc))
        } else {
            resolve_clang_bin()?
        }
    } else {
        resolve_clang_bin()?
    };

    let tmp_dir = util::TempDirGuard::new("noble-smp-spsc-bench")?;
    let header_path = tmp_dir.path().join("smp_spsc_bytes.h");
    let bin_path = tmp_dir.path().join("smp_tso_spsc_bench");
    let bench_src = bench_dir.join("smp_tso_spsc_bench.c");

    util::run_status(
        &nwt_bin.to_string_lossy(),
        &[
            "extract-bytes",
            "smp-spsc",
            &lean_proof.to_string_lossy(),
            &header_path.to_string_lossy(),
        ],
        Some(&repo_root),
        &BTreeMap::new(),
    )?;

    let include_flag = format!("-I{}", tmp_dir.path().display());
    util::run_status(
        &cc_bin.to_string_lossy(),
        &[
            "-std=c99",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pthread",
            &include_flag,
            &bench_src.to_string_lossy(),
            "-o",
            &bin_path.to_string_lossy(),
        ],
        Some(&repo_root),
        &BTreeMap::new(),
    )?;

    let transfers_s = opts.transfers.to_string();
    let prod_s = opts.prod_cpu.to_string();
    let cons_s = opts.cons_cpu.to_string();
    util::run_status(
        &bin_path.to_string_lossy(),
        &[&transfers_s, &prod_s, &cons_s],
        Some(&repo_root),
        &BTreeMap::new(),
    )
}

fn format_autoresearch_metrics(
    bench: &Value,
    tcb: &Value,
    chunks: &Value,
    canonical_lean_files: usize,
) -> Result<String, String> {
    let passed = bench.get("passed").and_then(Value::as_bool) == Some(true);
    let pareto = bench.get("pareto").and_then(Value::as_object);
    if !passed || pareto.is_none() {
        return Err("Poly1305 Zen 5 benchmark failed Pareto check".to_string());
    }
    let p = pareto.ok_or_else(|| "missing bench.pareto object".to_string())?;

    let kernels = chunks
        .get("kernels")
        .and_then(Value::as_array)
        .ok_or_else(|| "crypto-so inspect-chunks JSON missing `kernels` array".to_string())?;
    let mut crypto_so_text_bytes: u64 = 0;
    for k in kernels {
        let b = k
            .get("bytes")
            .and_then(Value::as_u64)
            .ok_or_else(|| "kernel entry missing integer `bytes`".to_string())?;
        crypto_so_text_bytes = crypto_so_text_bytes
            .checked_add(b)
            .ok_or_else(|| "overflow summing crypto_so_text_bytes".to_string())?;
    }

    let optb = tcb
        .get("option_b_receipt_dependencies")
        .ok_or_else(|| "tcb-footprint JSON missing `option_b_receipt_dependencies`".to_string())?;
    let noble_pcc_prod_loc = optb
        .get("rust_crates")
        .and_then(|v| v.get("noble_pcc"))
        .and_then(|v| v.get("prod_loc"))
        .and_then(Value::as_u64)
        .ok_or_else(|| "tcb-footprint JSON missing `noble_pcc.prod_loc`".to_string())?;
    let total_optb_rust_tcb_prod_loc = optb
        .get("totals")
        .and_then(|v| v.get("option_b_live_rust_tcb_prod_loc"))
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            "tcb-footprint JSON missing `totals.option_b_live_rust_tcb_prod_loc`".to_string()
        })?;

    let pinned_cpu = bench
        .get("bench")
        .and_then(|v| v.get("pinned_cpu"))
        .ok_or_else(|| "bench JSON missing `bench.pinned_cpu`".to_string())?;
    let base_med = p
        .get("baseline_median_ns")
        .ok_or_else(|| "bench.pareto missing `baseline_median_ns`".to_string())?;
    let base_p10 = p
        .get("baseline_p10_ns")
        .ok_or_else(|| "bench.pareto missing `baseline_p10_ns`".to_string())?;
    let base_sz = p
        .get("baseline_size_bytes")
        .ok_or_else(|| "bench.pareto missing `baseline_size_bytes`".to_string())?;
    let base_stk = p
        .get("baseline_stack_bytes")
        .ok_or_else(|| "bench.pareto missing `baseline_stack_bytes`".to_string())?;
    let cand_med = p
        .get("candidate_median_ns")
        .ok_or_else(|| "bench.pareto missing `candidate_median_ns`".to_string())?;
    let cand_p10 = p
        .get("candidate_p10_ns")
        .ok_or_else(|| "bench.pareto missing `candidate_p10_ns`".to_string())?;
    let cand_sz = p
        .get("candidate_size_bytes")
        .ok_or_else(|| "bench.pareto missing `candidate_size_bytes`".to_string())?;
    let cand_stk = p
        .get("candidate_stack_bytes")
        .ok_or_else(|| "bench.pareto missing `candidate_stack_bytes`".to_string())?;
    let speedup_x = p
        .get("speedup_x")
        .and_then(Value::as_f64)
        .ok_or_else(|| "bench.pareto missing float `speedup_x`".to_string())?;

    Ok(format!(
        "# Noble Autoresearch Live Measurements (Zen 5 CPU {pinned_cpu}, 1024B Poly1305)\n\
         #   Wave 15 baseline: {base_med} ns median / {base_p10} ns p10 ({base_sz} B, {base_stk} B stack)\n\
         #   Wave 16 fast:     {cand_med} ns median / {cand_p10} ns p10 ({cand_sz} B, {cand_stk} B stack, {speedup_x:.2}x speedup)\n\
         METRIC poly1305_median_ns={cand_med}\n\
         METRIC noble_pcc_prod_loc={noble_pcc_prod_loc}\n\
         METRIC total_optb_rust_tcb_prod_loc={total_optb_rust_tcb_prod_loc}\n\
         METRIC crypto_so_total_text_bytes={crypto_so_text_bytes}\n\
         METRIC canonical_lean_proof_files={canonical_lean_files}\n"
    ))
}

pub fn run_autoresearch(args: &[String]) -> Result<(), String> {
    if parse_no_arg_cmd(args)? {
        print!("{}", autoresearch_usage());
        return Ok(());
    }

    let repo_root = util::repo_root()?;
    let ci_gates_bin = resolve_rust_bin(&repo_root, "noble-ci-gates", "NOBLE_CI_GATES_BIN")?;
    let tools_bin = resolve_rust_bin(&repo_root, "noble-tools", "NOBLE_TOOLS_BIN")?;
    let wf_tools_bin = resolve_rust_bin(
        &repo_root,
        "noble-workflow-tools",
        "NOBLE_WORKFLOW_TOOLS_BIN",
    )?;
    let clang_bin = resolve_clang_bin()?;

    let pin_cpu = env::var("NOBLE_RSI_PIN_CPU")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "2".to_string());
    let bench_samples = env::var("NOBLE_AUTORESEARCH_SAMPLES")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "61".to_string());
    let bench_iters = env::var("NOBLE_AUTORESEARCH_ITERS")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "2000".to_string());

    let tmp_dir = util::TempDirGuard::new("noble-autoresearch")?;
    let rsi_dir = tmp_dir.path().join("rsi");

    let mut bench_env = BTreeMap::new();
    bench_env.insert("LC_ALL".to_string(), "C".to_string());
    bench_env.insert(
        "NOBLE_CLANG_BIN".to_string(),
        clang_bin.to_string_lossy().into_owned(),
    );

    let bench_status = Command::new(&wf_tools_bin)
        .args([
            "rsi-factory",
            "stage3-zen5-bench",
            "--out-dir",
            &rsi_dir.to_string_lossy(),
            "--baseline",
            "wave15_poly1305_mac",
            "--candidate",
            "wave16_poly1305_fast",
            "--msg-len",
            "1024",
            "--samples",
            &bench_samples,
            "--iters",
            &bench_iters,
            "--pin-cpu",
            &pin_cpu,
        ])
        .current_dir(&repo_root)
        .envs(&bench_env)
        .stdout(Stdio::null())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|e| format!("failed spawning {}: {e}", wf_tools_bin.display()))?;
    if !bench_status.success() {
        return Err(format!(
            "noble-workflow-tools rsi-factory stage3-zen5-bench failed ({bench_status})"
        ));
    }

    let bench_json_path = rsi_dir.join("stage3-zen5-bench.json");
    let bench_raw = fs::read_to_string(&bench_json_path)
        .map_err(|e| format!("failed reading {}: {e}", bench_json_path.display()))?;
    let bench: Value = serde_json::from_str(&bench_raw)
        .map_err(|e| format!("invalid stage3-zen5-bench.json: {e}"))?;

    let mut c_locale_env = BTreeMap::new();
    c_locale_env.insert("LC_ALL".to_string(), "C".to_string());

    let tcb_out = util::run_capture(
        &ci_gates_bin.to_string_lossy(),
        &["tcb-footprint-report", "--json"],
        Some(&repo_root),
        &c_locale_env,
    )?;
    if !tcb_out.status.success() {
        return Err(format!(
            "noble-ci-gates tcb-footprint-report failed: {}",
            String::from_utf8_lossy(&tcb_out.stderr)
        ));
    }
    let tcb: Value = serde_json::from_slice(&tcb_out.stdout)
        .map_err(|e| format!("invalid tcb-footprint-report JSON: {e}"))?;

    let chunks_out = util::run_capture(
        &tools_bin.to_string_lossy(),
        &["crypto-so", "inspect-chunks"],
        Some(&repo_root),
        &c_locale_env,
    )?;
    if !chunks_out.status.success() {
        return Err(format!(
            "noble-tools crypto-so inspect-chunks failed: {}",
            String::from_utf8_lossy(&chunks_out.stderr)
        ));
    }
    let chunks: Value = serde_json::from_slice(&chunks_out.stdout)
        .map_err(|e| format!("invalid crypto-so inspect-chunks JSON: {e}"))?;

    let proofs_dir = repo_root.join("verification/gpu-lower/proofs");
    let mut canonical_lean_files = 0usize;
    for entry in fs::read_dir(&proofs_dir)
        .map_err(|e| format!("failed reading {}: {e}", proofs_dir.display()))?
    {
        let entry = entry.map_err(|e| format!("read_dir entry error: {e}"))?;
        if entry
            .file_name()
            .to_str()
            .is_some_and(|n| n.ends_with(".lean"))
        {
            canonical_lean_files += 1;
        }
    }

    let rendered = format_autoresearch_metrics(&bench, &tcb, &chunks, canonical_lean_files)?;
    print!("{rendered}");
    Ok(())
}

fn build_augmented_path_for_checks() -> OsString {
    let mut prepend: Vec<PathBuf> = Vec::new();
    if util::find_in_path("bun").is_none() && Path::new(PINNED_BUN_BIN).is_dir() {
        prepend.push(PathBuf::from(PINNED_BUN_BIN));
    }
    if util::find_in_path("lean").is_none() && Path::new(PINNED_LEAN_BIN).is_dir() {
        prepend.push(PathBuf::from(PINNED_LEAN_BIN));
    }
    if util::find_in_path("cargo").is_none() {
        let mut cargo_dirs: Vec<PathBuf> = PINNED_CARGO_DIRS.iter().map(PathBuf::from).collect();
        if let Ok(home) = env::var("HOME") {
            if !home.is_empty() {
                cargo_dirs.push(
                    PathBuf::from(home)
                        .join(".rustup/toolchains/nightly-2026-03-21-x86_64-unknown-linux-gnu/bin"),
                );
            }
        }
        for dir in cargo_dirs {
            if is_executable(&dir.join("cargo")) {
                prepend.push(dir);
                break;
            }
        }
    }

    let mut parts: Vec<PathBuf> = prepend;
    if let Some(existing) = env::var_os("PATH") {
        parts.extend(env::split_paths(&existing));
    }
    env::join_paths(parts).unwrap_or_else(|_| env::var_os("PATH").unwrap_or_default())
}

fn verify_tcb_rule_ledger_json(raw: &str) -> Result<(), String> {
    let r: Value = serde_json::from_str(raw)
        .map_err(|e| format!("TCB rule ledger output is not valid JSON: {e}"))?;
    let ok = r.get("status").and_then(Value::as_str) == Some("passed")
        && r.get("rules_verified").and_then(Value::as_u64) == Some(31)
        && r.get("tcb_lock_verified").and_then(Value::as_bool) == Some(true);
    if !ok {
        return Err("TCB rule ledger did not achieve 31/31 passed".to_string());
    }
    Ok(())
}

fn verify_cargo_octet_zero_errors(output: &str) -> Result<(), String> {
    let matched = output.lines().any(|line| {
        if let Some(rest) = line.strip_prefix("Errors:") {
            let trimmed = rest.trim_start_matches(|c: char| c.is_ascii_whitespace());
            trimmed.len() < rest.len() && trimmed == "0"
        } else {
            false
        }
    });
    if !matched {
        return Err("cargo-octet check did not report Errors: 0".to_string());
    }
    Ok(())
}

pub fn run_autoresearch_checks(args: &[String]) -> Result<(), String> {
    if parse_no_arg_cmd(args)? {
        print!("{}", autoresearch_checks_usage());
        return Ok(());
    }

    let repo_root = util::repo_root()?;
    let target_dir = env::var("CARGO_TARGET_DIR")
        .ok()
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root.join("target"));
    let augmented_path = build_augmented_path_for_checks();
    let path_str = augmented_path.to_string_lossy().into_owned();

    let mut sub_env = BTreeMap::new();
    sub_env.insert("LC_ALL".to_string(), "C".to_string());
    sub_env.insert("PATH".to_string(), path_str);
    sub_env.insert(
        "CARGO_TARGET_DIR".to_string(),
        target_dir.to_string_lossy().into_owned(),
    );

    println!("=== [1/5] TCB Hygiene & Production-LOC Ratchet ===");
    crate::hygiene::run_check_tcb_hygiene(&[])?;

    println!("=== [2/5] TCB Rule Ledger & Bedrock Lock (31/31) ===");
    let ledger_out = util::run_capture(
        "cargo",
        &[
            "run",
            "--offline",
            "--locked",
            "-p",
            "noble-ci-gates",
            "--bin",
            "noble-ci-gates",
            "--",
            "check-tcb-rule-ledger",
        ],
        Some(&repo_root),
        &sub_env,
    )?;
    let ledger_stdout = String::from_utf8_lossy(&ledger_out.stdout).into_owned();
    print!("{ledger_stdout}");
    if !ledger_out.status.success() {
        return Err(format!(
            "check-tcb-rule-ledger exited with {}: {}",
            ledger_out.status,
            String::from_utf8_lossy(&ledger_out.stderr)
        ));
    }
    verify_tcb_rule_ledger_json(&ledger_stdout)?;

    println!("=== [3/5] cargo-octet Static Policy Gate (0 Errors) ===");
    let octet_out = util::run_capture("cargo-octet", &["check"], Some(&repo_root), &sub_env)?;
    let octet_combined = format!(
        "{}{}",
        String::from_utf8_lossy(&octet_out.stdout),
        String::from_utf8_lossy(&octet_out.stderr)
    );
    print!("{octet_combined}");
    if !octet_out.status.success() {
        return Err(format!("cargo-octet check exited with {}", octet_out.status));
    }
    verify_cargo_octet_zero_errors(&octet_combined)?;

    println!("=== [4/5] Standalone Zero-Compiler-Dep Verifier Tests (noble-witness-check) ===");
    util::run_status(
        "cargo",
        &["test", "--offline", "--locked", "-p", "noble-witness-check"],
        Some(&repo_root),
        &sub_env,
    )?;

    println!("=== [5/5] 4-Layer Spec Dossier & M1 Subsumption Verification ===");
    util::run_status(
        "cargo",
        &[
            "run",
            "--offline",
            "--locked",
            "-p",
            "noble-spec-dossier",
            "--",
            "verify-all",
            "--allow-legacy-v1",
            "--json",
        ],
        Some(&repo_root),
        &sub_env,
    )?;

    println!("=== AUTORESEARCH_CHECKS_ALL_PASSED (5/5) ===");
    Ok(())
}

// ---------------------------------------------------------------------------
// Levenshtein / Search Artifact Binders (blocks, myers, regmyers)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BindMismatch {
    Source,
    LeanImage,
    RawBytes,
    Elf,
    ExecutablePtLoad,
    Locations,
}

impl BindMismatch {
    fn label(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::LeanImage => "Lean image",
            Self::RawBytes => "raw bytes",
            Self::Elf => "ELF",
            Self::ExecutablePtLoad => "executable PT_LOAD",
            Self::Locations => "locations",
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct ArtifactPin<'a> {
    name: &'a str,
    stem: &'a str,
    image: &'a str,
    size: usize,
    probe: usize,
    source_rel: &'a str,
    report_rel: Option<&'a str>,
    source_sha256: &'a str,
    text_sha256: &'a str,
    elf_sha256: &'a str,
}

const BLOCKS_PIN: ArtifactPin<'static> = ArtifactPin {
    name: "Blocks",
    stem: "blocks",
    image: "model.bin",
    size: 3660,
    probe: 0x19a,
    source_rel: "verification/levenshtein/blocks.nssa",
    report_rel: None,
    source_sha256: "cbfdabc0180b2845e2f427b4433af70e0a7c81eaaeea5a80c43e085b166b6572",
    text_sha256: "a169460aae4a6206161ed05d1d5b96f6035a2d490b6e9e4f0b734a7c69578449",
    elf_sha256: "cabc81b9c6d3a74fc808ca7df66c4ce1d76f466f2f65aa25b561e943923c4742",
};

const MYERS_PIN: ArtifactPin<'static> = ArtifactPin {
    name: "Myers",
    stem: "myers",
    image: "model.bin",
    size: 1917,
    probe: 0x19a,
    source_rel: "kernels/search/levenshtein.nssa",
    report_rel: None,
    source_sha256: "10673dc33274998aae22de591b41a198353bd71b378d480bee8f2de23e19e321",
    text_sha256: "66eadb6fad09ae4a37014955e360bd6bc0fa0aab03405ba1d02c84dfb3304010",
    elf_sha256: "adb321738040820f39c5c9b7893dac5fabe9f981bc17eba1477fb63a05e86b40",
};

const REGMYERS_PINS: [ArtifactPin<'static>; 3] = [
    ArtifactPin {
        name: "RegMyers",
        stem: "regmyers",
        image: "model.bin",
        size: 2195,
        probe: 0x696,
        source_rel: "kernels/search/levenshtein.nssa",
        report_rel: Some("verification/levenshtein/regmyers.locations.json"),
        source_sha256: "10673dc33274998aae22de591b41a198353bd71b378d480bee8f2de23e19e321",
        text_sha256: "8403213f46a271e46b0d94f573e459aa29e7dc0b67e9df011524f3f9028e461c",
        elf_sha256: "62ee863fb3b4fcb731883bb1a1abcfff36539921a725d17f98bdd6d76b61643e",
    },
    ArtifactPin {
        name: "SupMyers",
        stem: "supmyers",
        image: "supmyers.bin",
        size: 1917,
        probe: 0x696,
        source_rel: "kernels/search/levenshtein.nssa",
        report_rel: Some("verification/levenshtein/supmyers.locations.json"),
        source_sha256: "10673dc33274998aae22de591b41a198353bd71b378d480bee8f2de23e19e321",
        text_sha256: "66eadb6fad09ae4a37014955e360bd6bc0fa0aab03405ba1d02c84dfb3304010",
        elf_sha256: "adb321738040820f39c5c9b7893dac5fabe9f981bc17eba1477fb63a05e86b40",
    },
    ArtifactPin {
        name: "LitFind",
        stem: "litfind",
        image: "litfind.bin",
        size: 1026,
        probe: 0x200,
        source_rel: "kernels/search/literal_find.nssa",
        report_rel: Some("verification/search/literal_find.locations.json"),
        source_sha256: "c12f10eb72b457c83c07de2d01d77743eefc5cfc6eb47d6f8ccdf30e2c6a21b7",
        text_sha256: "89e0087a17e1a09e3a969e75de70e7268ada0b9c9dc692d76c811d8e98bed44e",
        elf_sha256: "877cce7a006f42c57686a4d7f0d5fa57fa7496f3344f94bc0cdc0e9597add5a5",
    },
];

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let slice = bytes.get(off..off.checked_add(2)?)?;
    Some(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

#[derive(Debug, PartialEq, Eq)]
struct ExecPtLoad<'a> {
    flags: u32,
    vaddr: u64,
    filesz: u64,
    memsz: u64,
    bytes: &'a [u8],
}

fn extract_exec_pt_loads(elf: &[u8]) -> Result<Vec<ExecPtLoad<'_>>, BindMismatch> {
    let table_u64 = read_u64_le(elf, 32).ok_or(BindMismatch::ExecutablePtLoad)?;
    let stride_u16 = read_u16_le(elf, 54).ok_or(BindMismatch::ExecutablePtLoad)?;
    let count_u16 = read_u16_le(elf, 56).ok_or(BindMismatch::ExecutablePtLoad)?;
    let table = usize::try_from(table_u64).map_err(|_| BindMismatch::ExecutablePtLoad)?;
    let stride = usize::from(stride_u16);
    let count = usize::from(count_u16);

    let mut loads = Vec::new();
    for i in 0..count {
        let base = i
            .checked_mul(stride)
            .and_then(|d| table.checked_add(d))
            .ok_or(BindMismatch::ExecutablePtLoad)?;
        let kind = read_u32_le(elf, base).ok_or(BindMismatch::ExecutablePtLoad)?;
        let flags = base
            .checked_add(4)
            .and_then(|o| read_u32_le(elf, o))
            .ok_or(BindMismatch::ExecutablePtLoad)?;
        let off_u64 = base
            .checked_add(8)
            .and_then(|o| read_u64_le(elf, o))
            .ok_or(BindMismatch::ExecutablePtLoad)?;
        let vaddr = base
            .checked_add(16)
            .and_then(|o| read_u64_le(elf, o))
            .ok_or(BindMismatch::ExecutablePtLoad)?;
        let filesz = base
            .checked_add(32)
            .and_then(|o| read_u64_le(elf, o))
            .ok_or(BindMismatch::ExecutablePtLoad)?;
        let memsz = base
            .checked_add(40)
            .and_then(|o| read_u64_le(elf, o))
            .ok_or(BindMismatch::ExecutablePtLoad)?;
        if kind == 1 && (flags & 1) != 0 {
            let off = usize::try_from(off_u64).map_err(|_| BindMismatch::ExecutablePtLoad)?;
            let sz = usize::try_from(filesz).map_err(|_| BindMismatch::ExecutablePtLoad)?;
            let end = off.checked_add(sz).ok_or(BindMismatch::ExecutablePtLoad)?;
            let bytes = elf.get(off..end).ok_or(BindMismatch::ExecutablePtLoad)?;
            loads.push(ExecPtLoad {
                flags,
                vaddr,
                filesz,
                memsz,
                bytes,
            });
        }
    }
    Ok(loads)
}

fn bind_artifact(
    pins: &ArtifactPin<'_>,
    source: &[u8],
    raw: &[u8],
    elf: &[u8],
    model: &[u8],
    locations_pair: Option<(&[u8], &[u8])>,
) -> Result<(), BindMismatch> {
    if util::sha256_hex(source) != pins.source_sha256 {
        return Err(BindMismatch::Source);
    }
    if util::sha256_hex(model) != pins.text_sha256 || model.len() != pins.size {
        return Err(BindMismatch::LeanImage);
    }
    if raw != model {
        return Err(BindMismatch::RawBytes);
    }
    // The entire ELF pin includes all headers, dynamic symbol name, value,
    // size and dynamic tables. Never generalize this slice check to other ELFs.
    if util::sha256_hex(elf) != pins.elf_sha256 {
        return Err(BindMismatch::Elf);
    }
    let loads = extract_exec_pt_loads(elf)?;
    let expected_len = model.len() as u64;
    if loads
        != [ExecPtLoad {
            flags: 5,
            vaddr: 4096,
            filesz: expected_len,
            memsz: expected_len,
            bytes: model,
        }]
    {
        return Err(BindMismatch::ExecutablePtLoad);
    }
    if let Some((locations, committed)) = locations_pair {
        if locations != committed {
            return Err(BindMismatch::Locations);
        }
    }
    Ok(())
}

fn verify_pin_and_refusals(
    pins: &ArtifactPin<'_>,
    source: &[u8],
    raw: &[u8],
    elf: &[u8],
    model: &[u8],
    locations_pair: Option<(&[u8], &[u8])>,
) -> Result<String, String> {
    bind_artifact(pins, source, raw, elf, model, locations_pair)
        .map_err(|m| format!("{}: binding failed ({})", pins.name, m.label()))?;

    let probe = pins.probe;
    let check_refusal = |expected: BindMismatch, res: Result<(), BindMismatch>| -> Result<(), String> {
        match res {
            Err(actual) if actual == expected => Ok(()),
            Err(actual) => Err(format!(
                "{}: expected refusal `{}` but got `{}`",
                pins.name,
                expected.label(),
                actual.label()
            )),
            Ok(()) => Err(format!(
                "{}: accepted changed {}",
                pins.name,
                expected.label()
            )),
        }
    };

    let flip = |data: &[u8], idx: usize, label: &str| -> Result<Vec<u8>, String> {
        let mut mutated = data.to_vec();
        let slot = mutated.get_mut(idx).ok_or_else(|| {
            format!(
                "{}: {label} too short ({} B) for probe offset 0x{idx:x}",
                pins.name,
                data.len()
            )
        })?;
        *slot ^= 1;
        Ok(mutated)
    };

    let mut_source = flip(source, probe, "source")?;
    check_refusal(
        BindMismatch::Source,
        bind_artifact(pins, &mut_source, raw, elf, model, locations_pair),
    )?;

    let mut_raw = flip(raw, probe, "raw bytes")?;
    check_refusal(
        BindMismatch::RawBytes,
        bind_artifact(pins, source, &mut_raw, elf, model, locations_pair),
    )?;

    let mut_elf = flip(elf, 0x1000 + probe, "ELF")?;
    check_refusal(
        BindMismatch::Elf,
        bind_artifact(pins, source, raw, &mut_elf, model, locations_pair),
    )?;

    let mut_model = flip(model, probe, "Lean image")?;
    check_refusal(
        BindMismatch::LeanImage,
        bind_artifact(pins, source, raw, elf, &mut_model, locations_pair),
    )?;

    if let Some((locations, committed)) = locations_pair {
        let mut_loc = flip(locations, probe, "locations")?;
        check_refusal(
            BindMismatch::Locations,
            bind_artifact(pins, source, raw, elf, model, Some((&mut_loc, committed))),
        )?;
        Ok(format!(
            "{}: {} bytes, exact executable PT_LOAD and location report, 5 refusals; sha256={}",
            pins.name, pins.size, pins.text_sha256
        ))
    } else {
        Ok(format!(
            "{}: {} bytes, exact executable PT_LOAD, 4 refusals; sha256={}",
            pins.name, pins.size, pins.text_sha256
        ))
    }
}

fn sibling_lean_dir(dir: &Path) -> Result<PathBuf, String> {
    let name = dir
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("cannot determine directory name for {}", dir.display()))?;
    let lean_name = format!("{name}.lean");
    match dir.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => Ok(parent.join(lean_name)),
        _ => Ok(PathBuf::from(lean_name)),
    }
}

fn read_required_bytes(path: &Path) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("failed reading {}: {e}", path.display()))
}

fn check_pin_on_disk(
    repo_root: &Path,
    out_dir: &Path,
    pins: &ArtifactPin<'_>,
) -> Result<String, String> {
    let lean_dir = sibling_lean_dir(out_dir)?;
    let source = read_required_bytes(&repo_root.join(pins.source_rel))?;
    let raw = read_required_bytes(&out_dir.join(format!("{}.bin", pins.stem)))?;
    let elf = read_required_bytes(&out_dir.join(format!("{}.so", pins.stem)))?;
    let model = read_required_bytes(&lean_dir.join(pins.image))?;

    match pins.report_rel {
        Some(report_rel) => {
            let committed = read_required_bytes(&repo_root.join(report_rel))?;
            let locations =
                read_required_bytes(&out_dir.join(format!("{}.locations.json", pins.stem)))?;
            verify_pin_and_refusals(
                pins,
                &source,
                &raw,
                &elf,
                &model,
                Some((&locations, &committed)),
            )
        }
        None => verify_pin_and_refusals(pins, &source, &raw, &elf, &model, None),
    }
}

pub fn run_levenshtein_bind(args: &[String]) -> Result<(), String> {
    let opts = parse_levenshtein_bind_args(args)?;
    if opts.help {
        print!("{}", levenshtein_bind_usage());
        return Ok(());
    }

    let repo_root = util::repo_root()?;
    match opts.target {
        LevenshteinBindTarget::Blocks => {
            let line = check_pin_on_disk(&repo_root, &opts.out_dir, &BLOCKS_PIN)?;
            println!("{line}");
        }
        LevenshteinBindTarget::Myers => {
            let line = check_pin_on_disk(&repo_root, &opts.out_dir, &MYERS_PIN)?;
            println!("{line}");
        }
        LevenshteinBindTarget::RegMyers => {
            for pin in &REGMYERS_PINS {
                let line = check_pin_on_disk(&repo_root, &opts.out_dir, pin)?;
                println!("{line}");
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn vec_s(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    fn build_synthetic_elf(model: &[u8], flags: u32, va: u64) -> Vec<u8> {
        let off = 0x1000usize;
        let mut elf = vec![0u8; off + model.len()];
        // e_phoff = 64
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        // e_phentsize = 56, e_phnum = 1
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf[56..58].copy_from_slice(&1u16.to_le_bytes());
        // PT_LOAD = 1
        elf[64..68].copy_from_slice(&1u32.to_le_bytes());
        elf[68..72].copy_from_slice(&flags.to_le_bytes());
        elf[72..80].copy_from_slice(&(off as u64).to_le_bytes());
        elf[80..88].copy_from_slice(&va.to_le_bytes());
        elf[88..96].copy_from_slice(&va.to_le_bytes());
        elf[96..104].copy_from_slice(&(model.len() as u64).to_le_bytes());
        elf[104..112].copy_from_slice(&(model.len() as u64).to_le_bytes());
        elf[112..120].copy_from_slice(&4096u64.to_le_bytes());
        elf[off..off + model.len()].copy_from_slice(model);
        elf
    }

    #[test]
    fn parse_bench_misc_cli_args() {
        let smp_def = parse_smp_spsc_bench_args(&[]).expect("defaults");
        assert_eq!(smp_def.transfers, 2_000_000);
        assert_eq!(smp_def.prod_cpu, 0);
        assert_eq!(smp_def.cons_cpu, 2);

        let smp_custom = parse_smp_spsc_bench_args(&vec_s(&["50000", "1", "3"])).expect("custom");
        assert_eq!(smp_custom.transfers, 50_000);
        assert_eq!(smp_custom.prod_cpu, 1);
        assert_eq!(smp_custom.cons_cpu, 3);
        assert!(parse_smp_spsc_bench_args(&vec_s(&["bad"])).is_err());
        assert!(parse_smp_spsc_bench_args(&vec_s(&["--unknown"])).is_err());

        assert!(parse_no_arg_cmd(&vec_s(&["--help"])).expect("help"));
        assert!(!parse_no_arg_cmd(&[]).expect("empty"));
        assert!(parse_no_arg_cmd(&vec_s(&["--bad"])).is_err());

        let lb = parse_levenshtein_bind_args(&vec_s(&["regmyers", "/tmp/out"])).expect("lb");
        assert_eq!(lb.target, LevenshteinBindTarget::RegMyers);
        assert_eq!(lb.out_dir, PathBuf::from("/tmp/out"));
        assert!(parse_levenshtein_bind_args(&vec_s(&["unknown", "/tmp/out"])).is_err());
        assert!(parse_levenshtein_bind_args(&vec_s(&["blocks"])).is_err());
    }

    #[test]
    fn autoresearch_metrics_and_check_parsers() {
        let bench = json!({
            "passed": true,
            "bench": { "pinned_cpu": 2 },
            "pareto": {
                "baseline_median_ns": 120,
                "baseline_p10_ns": 115,
                "baseline_size_bytes": 400,
                "baseline_stack_bytes": 32,
                "candidate_median_ns": 80,
                "candidate_p10_ns": 78,
                "candidate_size_bytes": 360,
                "candidate_stack_bytes": 16,
                "speedup_x": 1.5
            }
        });
        let tcb = json!({
            "option_b_receipt_dependencies": {
                "rust_crates": { "noble_pcc": { "prod_loc": 17659 } },
                "totals": { "option_b_live_rust_tcb_prod_loc": 24000 }
            }
        });
        let chunks = json!({
            "kernels": [
                { "name": "a", "bytes": 1000 },
                { "name": "b", "bytes": 2345 }
            ]
        });
        let out = format_autoresearch_metrics(&bench, &tcb, &chunks, 42).expect("metrics");
        assert!(out.contains("METRIC poly1305_median_ns=80"));
        assert!(out.contains("METRIC noble_pcc_prod_loc=17659"));
        assert!(out.contains("METRIC total_optb_rust_tcb_prod_loc=24000"));
        assert!(out.contains("METRIC crypto_so_total_text_bytes=3345"));
        assert!(out.contains("METRIC canonical_lean_proof_files=42"));
        assert!(out.contains("1.50x speedup"));

        verify_tcb_rule_ledger_json(
            r#"{"status":"passed","rules_verified":31,"tcb_lock_verified":true}"#,
        )
        .expect("ledger ok");
        assert!(verify_tcb_rule_ledger_json(
            r#"{"status":"passed","rules_verified":30,"tcb_lock_verified":true}"#
        )
        .is_err());

        verify_cargo_octet_zero_errors("Warnings: 2\nErrors:   0\n").expect("octet 0");
        assert!(verify_cargo_octet_zero_errors("Errors: 1\n").is_err());
        assert!(verify_cargo_octet_zero_errors("Errors: 01\n").is_err());
    }

    #[test]
    fn sibling_lean_dir_handles_trailing_slash_and_relative() {
        assert_eq!(
            sibling_lean_dir(Path::new("/tmp/foo/out")).expect("abs"),
            PathBuf::from("/tmp/foo/out.lean")
        );
        assert_eq!(
            sibling_lean_dir(Path::new("/tmp/foo/out/")).expect("trailing slash"),
            PathBuf::from("/tmp/foo/out.lean")
        );
        assert_eq!(
            sibling_lean_dir(Path::new("out")).expect("rel"),
            PathBuf::from("out.lean")
        );
    }

    #[test]
    fn levenshtein_bind_synthetic_elf_and_all_five_refusals() {
        let source = vec![0x41u8; 0x300];
        let model = vec![0x90u8; 0x300];
        let raw = model.clone();
        let elf = build_synthetic_elf(&model, 5, 4096);
        let locations = vec![0x7bu8; 0x300];

        let src_h = util::sha256_hex(&source);
        let txt_h = util::sha256_hex(&model);
        let elf_h = util::sha256_hex(&elf);

        let pin = ArtifactPin {
            name: "Synth",
            stem: "synth",
            image: "model.bin",
            size: model.len(),
            probe: 0x19a,
            source_rel: "unused",
            report_rel: Some("unused"),
            source_sha256: &src_h,
            text_sha256: &txt_h,
            elf_sha256: &elf_h,
        };

        let msg4 = verify_pin_and_refusals(&pin, &source, &raw, &elf, &model, None).expect("4 refusals");
        assert!(msg4.contains("4 refusals"));

        let msg5 = verify_pin_and_refusals(
            &pin,
            &source,
            &raw,
            &elf,
            &model,
            Some((&locations, &locations)),
        )
        .expect("5 refusals");
        assert!(msg5.contains("5 refusals"));

        // Wrong PT_LOAD virtual address must fail closed with ExecutablePtLoad
        let bad_va_elf = build_synthetic_elf(&model, 5, 8192);
        let bad_va_h = util::sha256_hex(&bad_va_elf);
        let bad_va_pin = ArtifactPin {
            name: pin.name,
            stem: pin.stem,
            image: pin.image,
            size: pin.size,
            probe: pin.probe,
            source_rel: pin.source_rel,
            report_rel: pin.report_rel,
            source_sha256: pin.source_sha256,
            text_sha256: pin.text_sha256,
            elf_sha256: &bad_va_h,
        };
        assert_eq!(
            bind_artifact(&bad_va_pin, &source, &raw, &bad_va_elf, &model, None),
            Err(BindMismatch::ExecutablePtLoad)
        );
    }

    #[test]
    fn committed_levenshtein_sources_match_pinned_sha256() {
        let root = util::repo_root().expect("repo root");
        for pin in std::iter::once(&BLOCKS_PIN)
            .chain(std::iter::once(&MYERS_PIN))
            .chain(REGMYERS_PINS.iter())
        {
            let got = util::sha256_file_hex(&root.join(pin.source_rel)).expect("hash source");
            assert_eq!(
                got, pin.source_sha256,
                "source pin mismatch for {} ({})",
                pin.name, pin.source_rel
            );
        }
    }

    #[test]
    fn extract_exec_pt_loads_rejects_malformed_elf() {
        // Truncated header
        assert_eq!(extract_exec_pt_loads(&[0u8; 16]), Err(BindMismatch::ExecutablePtLoad));

        // Overflowing e_phoff
        let mut overflow_elf = vec![0u8; 64];
        overflow_elf[32..40].copy_from_slice(&u64::MAX.to_le_bytes());
        overflow_elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        overflow_elf[56..58].copy_from_slice(&1u16.to_le_bytes());
        assert_eq!(
            extract_exec_pt_loads(&overflow_elf),
            Err(BindMismatch::ExecutablePtLoad)
        );
    }
}
