#![forbid(unsafe_code)]
//! Pure-Rust Lean 4 verification checks replacing:
//! - `scripts/verify-mean-bean-4th-kernel.sh` (`run_verify_mean_bean`)
//! - `scripts/lean-diagnostic-module-check.sh` (`run_lean_diagnostic_module_check`)
//! - `scripts/step3-check-cross-ab.py` (`run_step3_check_cross_ab`)

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::util;

const MEAN_BEAN_SCHEMA: &str = "noble-mean-bean-4th-kernel/v1";
const PERMITTED_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

const PINNED_SPEC_ID: &str = "1056f4185607c2153b1678696c593b5b1ef1a6e1b7e1f6933cf38296500df57f";
const PINNED_CONTRACT_ID: &str = "02dfe41056c9411574be9513f6b04d2828e260b7de3959e789f0531e442e461a";
const PINNED_ABI_ID: &str = "ba0e0ba3fb888d87f8fda49e87f4ddd02cf0522bdc310ea332f553ce03885b99";
const PINNED_DOSSIER_BLAKE3: &str =
    "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6";
const PINNED_APPROVAL_BLAKE3: &str =
    "6a36014a76e731c328929cf02eecca562e2d2d06c05bff2f787404acb79009f7";

// ============================================================================
// 1. 4th Independent Kernel (`mean-bean`) Fail-Closed Wrapper
// ============================================================================

fn mean_bean_usage() -> &'static str {
    "\
Usage: cargo xtask verify-mean-bean-4th-kernel --ndjson <path> [--bean-bin <path>]
                                               [--expected-sha256 <64-hex>]
                                               [--timeout-secs <N>] [--max-vmem-kb <N>]
                                               [--kernel-name <ocaml-bean|ocaml-mean>]

Env fallback: NOBLE_BEAN_BIN, then NOBLE_MEAN_BIN.
Emits a single JSON object (schema noble-mean-bean-4th-kernel/v1) on stdout.
Exits 0 ONLY when passed=true; fails closed non-zero on any error/rejection/decline.
"
}

fn parse_positive_u64(raw: &str) -> Option<u64> {
    let bytes = raw.as_bytes();
    if bytes.is_empty() || bytes[0] == b'0' || !bytes.iter().all(u8::is_ascii_digit) {
        return None;
    }
    raw.parse::<u64>().ok().filter(|&v| v > 0)
}

fn is_hex_64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn truncate_chars(s: &str, max_chars: usize) -> String {
    s.chars().take(max_chars).collect()
}

fn build_mean_bean_json(
    kernel: &str,
    passed: bool,
    exit_code: i32,
    verdict: &str,
    binary_sha256: &str,
    elapsed_ms: u64,
    ndjson_blake3: &str,
    reason: &str,
) -> serde_json::Value {
    serde_json::json!({
        "schema": MEAN_BEAN_SCHEMA,
        "kernel": kernel,
        "passed": passed,
        "exit_code": exit_code,
        "verdict": verdict,
        "binary_sha256": binary_sha256,
        "elapsed_ms": elapsed_ms,
        "ndjson_blake3": ndjson_blake3,
        "reason": reason,
    })
}

fn validate_ndjson_bytes(bytes: &[u8]) -> Result<(), String> {
    if bytes.is_empty() {
        return Err("NDJSON export file is empty".to_string());
    }
    let text = std::str::from_utf8(bytes).map_err(|e| format!("NDJSON is not valid UTF-8: {e}"))?;
    let mut count = 0usize;
    for (idx, raw) in text.lines().enumerate() {
        let lineno = idx + 1;
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val: serde_json::Value = serde_json::from_str(trimmed)
            .map_err(|e| format!("malformed NDJSON at line {lineno}: {e}"))?;
        if !val.is_object() {
            return Err(format!("NDJSON line {lineno} is not a JSON object"));
        }
        count += 1;
    }
    if count == 0 {
        return Err("NDJSON contains zero non-empty records".to_string());
    }
    Ok(())
}

enum MeanBeanOutcome {
    Help,
    Result {
        wrapper_exit: i32,
        json: serde_json::Value,
    },
}

struct MeanBeanCtx {
    start: Instant,
    kernel: String,
    sha256: String,
    ndjson_blake3: String,
}

impl MeanBeanCtx {
    fn elapsed_ms(&self) -> u64 {
        u64::try_from(self.start.elapsed().as_millis()).unwrap_or(u64::MAX)
    }

    fn outcome(
        &self,
        wrapper_exit: i32,
        passed: bool,
        kernel_rc: i32,
        verdict: &str,
        reason: &str,
    ) -> MeanBeanOutcome {
        MeanBeanOutcome::Result {
            wrapper_exit,
            json: build_mean_bean_json(
                &self.kernel,
                passed,
                kernel_rc,
                verdict,
                &self.sha256,
                self.elapsed_ms(),
                &self.ndjson_blake3,
                reason,
            ),
        }
    }

    fn fail(&self, verdict: &str, reason: &str) -> MeanBeanOutcome {
        self.outcome(1, false, 1, verdict, reason)
    }

    fn require_tool(&self, name: &str) -> Result<PathBuf, MeanBeanOutcome> {
        util::find_in_path(name).ok_or_else(|| {
            self.fail(
                "missing_dependency",
                &format!("required {name} binary not found in PATH"),
            )
        })
    }
}

fn verify_mean_bean_inner(
    args: &[String],
    env_bean_bin: Option<String>,
    env_mean_bin: Option<String>,
) -> MeanBeanOutcome {
    match verify_mean_bean_checked(args, env_bean_bin, env_mean_bin) {
        Ok(outcome) | Err(outcome) => outcome,
    }
}

fn verify_mean_bean_checked(
    args: &[String],
    env_bean_bin: Option<String>,
    env_mean_bin: Option<String>,
) -> Result<MeanBeanOutcome, MeanBeanOutcome> {
    let mut ctx = MeanBeanCtx {
        start: Instant::now(),
        kernel: "ocaml-bean".to_string(),
        sha256: String::new(),
        ndjson_blake3: String::new(),
    };

    let mut ndjson_path = String::new();
    let mut bean_bin = env_bean_bin
        .filter(|s| !s.is_empty())
        .or_else(|| env_mean_bin.filter(|s| !s.is_empty()))
        .unwrap_or_default();
    let mut expected_sha256 = String::new();
    let mut timeout_secs_raw = "120".to_string();
    let mut max_vmem_kb_raw = "4194304".to_string();
    let mut kernel_name = String::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            flag @ ("--ndjson" | "--bean-bin" | "--expected-sha256" | "--timeout-secs"
            | "--max-vmem-kb" | "--kernel-name") => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| {
                        ctx.fail("usage_error", &format!("missing argument for {flag}"))
                    })?
                    .clone();
                match flag {
                    "--ndjson" => ndjson_path = val,
                    "--bean-bin" => bean_bin = val,
                    "--expected-sha256" => expected_sha256 = val,
                    "--timeout-secs" => timeout_secs_raw = val,
                    "--max-vmem-kb" => max_vmem_kb_raw = val,
                    "--kernel-name" => kernel_name = val,
                    _ => unreachable!(),
                }
                i += 2;
            }
            "-h" | "--help" => {
                return Ok(MeanBeanOutcome::Help);
            }
            other => {
                return Err(ctx.fail("usage_error", &format!("unrecognized argument: {other}")));
            }
        }
    }

    // Resolve kernel label cleanly
    if !kernel_name.is_empty() {
        ctx.kernel = kernel_name;
    } else if !bean_bin.is_empty() {
        let base_name = Path::new(&bean_bin)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        ctx.kernel = match base_name {
            "mean" | "mean.exe" => "ocaml-mean".to_string(),
            _ => "ocaml-bean".to_string(),
        };
    }

    // Reject leading '-' paths to prevent option injection on external tools
    if ndjson_path.starts_with('-') {
        return Err(ctx.fail("usage_error", "refusing leading '-' in --ndjson path"));
    }
    if bean_bin.starts_with('-') {
        return Err(ctx.fail("usage_error", "refusing leading '-' in --bean-bin path"));
    }

    // Validate positive integer resource caps
    let timeout_secs = parse_positive_u64(&timeout_secs_raw).ok_or_else(|| {
        ctx.fail(
            "usage_error",
            "invalid --timeout-secs (must be positive integer)",
        )
    })?;
    let max_vmem_kb = parse_positive_u64(&max_vmem_kb_raw).ok_or_else(|| {
        ctx.fail(
            "usage_error",
            "invalid --max-vmem-kb (must be positive integer)",
        )
    })?;
    let max_vmem_bytes = max_vmem_kb.checked_mul(1024).ok_or_else(|| {
        ctx.fail(
            "usage_error",
            "invalid --max-vmem-kb (byte conversion overflow)",
        )
    })?;

    // Validate NDJSON path and compute BLAKE3 before checking binary so digest is reported
    if ndjson_path.is_empty() {
        return Err(ctx.fail("usage_error", "missing required --ndjson <path>"));
    }
    let ndjson_p = Path::new(&ndjson_path);
    if !ndjson_p.is_file() {
        return Err(ctx.fail("missing_ndjson", "NDJSON export file missing or unreadable"));
    }
    let ndjson_bytes = fs::read(ndjson_p)
        .map_err(|_| ctx.fail("missing_ndjson", "NDJSON export file missing or unreadable"))?;
    if ndjson_bytes.is_empty() {
        return Err(ctx.fail("malformed_ndjson", "NDJSON export file is empty"));
    }
    ctx.ndjson_blake3 = util::blake3_hex(&ndjson_bytes);

    // Validate binary presence, executability, and optional SHA-256 pin
    if bean_bin.is_empty() {
        return Err(ctx.fail(
            "missing_binary",
            "missing --bean-bin (and neither NOBLE_BEAN_BIN nor NOBLE_MEAN_BIN is set)",
        ));
    }
    let bean_p = Path::new(&bean_bin);
    if !util::is_executable_file(bean_p) {
        return Err(ctx.fail(
            "missing_binary",
            "bean/mean binary missing or not executable",
        ));
    }
    ctx.sha256 = util::sha256_file_hex(bean_p)
        .map_err(|e| ctx.fail("missing_binary", &truncate_chars(&e, 256)))?;

    if !expected_sha256.is_empty() {
        if !is_hex_64(&expected_sha256) {
            return Err(ctx.fail(
                "invalid_sha256_pin",
                "--expected-sha256 must be exactly 64 hex characters",
            ));
        }
        let expected_lower = expected_sha256.to_ascii_lowercase();
        if ctx.sha256 != expected_lower {
            let msg = format!(
                "binary SHA-256 mismatch (actual={}, expected={expected_lower})",
                ctx.sha256
            );
            return Err(ctx.fail("sha256_mismatch", &msg));
        }
    }

    // Fail-closed syntactic NDJSON preflight: every non-empty line MUST be a JSON object
    validate_ndjson_bytes(&ndjson_bytes)
        .map_err(|err| ctx.fail("malformed_ndjson", &truncate_chars(&err, 256)))?;

    let timeout_bin = ctx.require_tool("timeout")?;
    let prlimit_bin = ctx.require_tool("prlimit")?;
    let env_bin = ctx.require_tool("env")?;

    // Execute OCaml bean/mean under strict virtual memory cap, clean env (-i), and wall-clock timeout
    let out = Command::new(&timeout_bin)
        .args(["--kill-after=5", &timeout_secs.to_string()])
        .arg(&prlimit_bin)
        .arg(format!("--as={max_vmem_bytes}"))
        .arg("--")
        .arg(&env_bin)
        .args(["-i", "--"])
        .arg(&bean_bin)
        .arg(&ndjson_path)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| {
            let msg = format!("failed to execute kernel wrapper: {e}");
            ctx.fail("checker_error", &truncate_chars(&msg, 320))
        })?;

    let rc = match out.status.code() {
        Some(c) => c,
        None => {
            #[cfg(unix)]
            {
                use std::os::unix::process::ExitStatusExt;
                out.status.signal().map(|s| 128 + s).unwrap_or(137)
            }
            #[cfg(not(unix))]
            {
                137
            }
        }
    };

    let err_raw = String::from_utf8_lossy(&out.stderr);
    let err_flat: String = err_raw
        .chars()
        .map(|c| if c == '\n' { ' ' } else { c })
        .collect();
    let err_summary = truncate_chars(&err_flat, 320);

    Ok(match rc {
        0 => ctx.outcome(0, true, 0, "accepted", ""),
        1 => ctx.outcome(1, false, 1, "rejected", &err_summary),
        2 => ctx.outcome(2, false, 2, "declined", &err_summary),
        124 | 137 => ctx.outcome(
            1,
            false,
            rc,
            "timeout_or_limit",
            &format!(
                "exceeded timeout ({timeout_secs}s) or memory cap ({max_vmem_kb} KiB): {err_summary}"
            ),
        ),
        other => ctx.outcome(1, false, other, "checker_error", &err_summary),
    })
}

pub fn run_verify_mean_bean(args: &[String]) -> Result<(), String> {
    let env_bean = env::var("NOBLE_BEAN_BIN").ok();
    let env_mean = env::var("NOBLE_MEAN_BIN").ok();
    match verify_mean_bean_inner(args, env_bean, env_mean) {
        MeanBeanOutcome::Help => {
            eprint!("{}", mean_bean_usage());
            std::process::exit(2);
        }
        MeanBeanOutcome::Result { wrapper_exit, json } => {
            let line = serde_json::to_string(&json)
                .map_err(|e| format!("failed to serialize mean-bean verdict JSON: {e}"))?;
            println!("{line}");
            if wrapper_exit == 0 {
                Ok(())
            } else {
                std::process::exit(wrapper_exit);
            }
        }
    }
}

// ============================================================================
// 2. Lean Diagnostic Module Check
// ============================================================================

fn lean_diag_usage() -> &'static str {
    "Usage: cargo xtask lean-diagnostic-module-check --lean-bin <lean> --olean-dir <dir> --module <Module> [--expect-theorems <n>]"
}

pub(crate) fn extract_top_level_theorems(src: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in src.lines() {
        let mut cursor = line.trim_start();
        loop {
            if let Some(after_at) = cursor.strip_prefix("@[") {
                if let Some(close) = after_at.find(']') {
                    cursor = after_at[close + 1..].trim_start();
                    continue;
                }
            }
            break;
        }
        if let Some(after_priv) = cursor.strip_prefix("private") {
            if after_priv.starts_with(char::is_whitespace) {
                continue;
            }
        }
        loop {
            if let Some(after_prot) = cursor.strip_prefix("protected") {
                if after_prot.starts_with(char::is_whitespace) {
                    cursor = after_prot.trim_start();
                    continue;
                }
            }
            break;
        }
        for kw in ["theorem", "lemma"] {
            if let Some(after_kw) = cursor.strip_prefix(kw) {
                if after_kw.starts_with(char::is_whitespace) {
                    match crate::verify_pqc::parse_lean_name_token(after_kw.trim_start()) {
                        Ok(Some((tok, _))) => out.push(tok),
                        _ => out.push("__UNPARSED_LEAN_THEOREM__".to_string()),
                    }
                    break;
                }
            }
        }
    }
    out
}

pub(crate) fn audit_diagnostic_axioms(
    module: &str,
    theorems: &[String],
    audit_raw: &str,
) -> Result<(), String> {
    let audit: String = audit_raw
        .chars()
        .map(|c| if c == '\n' { ' ' } else { c })
        .collect();
    let allowed: BTreeSet<&str> = PERMITTED_AXIOMS.iter().copied().collect();

    for t in theorems {
        let dep_marker = format!("'{module}.{t}' depends on axioms:");
        let none_marker = format!("'{module}.{t}' does not depend on any axioms");
        if !audit.contains(&dep_marker) && !audit.contains(&none_marker) {
            return Err(format!("no axiom report for {module}.{t}\n{audit}"));
        }
    }

    let mut cursor = audit.as_str();
    while let Some(pos) = cursor.find("depends on axioms: [") {
        let after = &cursor[pos + "depends on axioms: [".len()..];
        let Some(end) = after.find(']') else {
            return Err(format!(
                "unterminated axiom list in diagnostic audit output for {module}"
            ));
        };
        let list = &after[..end];
        for raw_ax in list.split(',') {
            let ax = raw_ax.trim();
            if !ax.is_empty() && !allowed.contains(ax) {
                return Err(format!("{module} uses unpermitted axiom `{ax}`"));
            }
        }
        cursor = &after[end + 1..];
    }

    Ok(())
}

pub fn run_lean_diagnostic_module_check(args: &[String]) -> Result<(), String> {
    let mut lean_bin: Option<PathBuf> = None;
    let mut olean_dir: Option<PathBuf> = None;
    let mut module: Option<String> = None;
    let mut expect: Option<usize> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            flag @ ("--lean-bin" | "--olean-dir" | "--module" | "--expect-theorems") => {
                let v = util::next_flag_value(args, &mut i, || {
                    format!("missing argument for {flag}\n{}", lean_diag_usage())
                })?;
                match flag {
                    "--lean-bin" => lean_bin = Some(PathBuf::from(v)),
                    "--olean-dir" => olean_dir = Some(PathBuf::from(v)),
                    "--module" => module = Some(v.clone()),
                    "--expect-theorems" => {
                        let parsed = v
                            .parse::<usize>()
                            .map_err(|_| format!("invalid --expect-theorems `{v}`"))?;
                        expect = Some(parsed);
                    }
                    _ => unreachable!(),
                }
            }
            "-h" | "--help" => {
                println!("{}", lean_diag_usage());
                return Ok(());
            }
            other => {
                return Err(format!("unknown argument: {other}\n{}", lean_diag_usage()));
            }
        }
    }

    let (Some(lean_bin), Some(olean_dir), Some(module)) = (lean_bin, olean_dir, module) else {
        return Err(lean_diag_usage().to_string());
    };

    let repo_root = util::repo_root()?;
    let proofs_dir = repo_root.join("verification/gpu-lower/proofs");
    let src_path = proofs_dir.join(format!("{module}.lean"));
    util::ensure(src_path.is_file(), || {
        format!("missing {}", src_path.display())
    })?;

    let work = util::TempDirGuard::new("noble-lean-diag")?;
    let out_olean = work.path().join(format!("{module}.olean"));

    println!("[lean-diagnostic] compiling {module}");
    let compile_out = Command::new(&lean_bin)
        .arg("-R")
        .arg(&proofs_dir)
        .arg("-o")
        .arg(&out_olean)
        .arg(&src_path)
        .env("LEAN_PATH", olean_dir.as_os_str())
        .output()
        .map_err(|e| format!("failed to spawn {}: {e}", lean_bin.display()))?;
    util::ensure(compile_out.status.success(), || {
        format!(
            "lean compilation failed for {module}:\n{}{}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        )
    })?;

    let src_text = fs::read_to_string(&src_path)
        .map_err(|e| format!("failed to read {}: {e}", src_path.display()))?;
    let theorems = extract_top_level_theorems(&src_text);
    if theorems.is_empty() {
        return Err(format!("{module} declares no top-level theorem"));
    }
    if let Some(expected_count) = expect {
        if theorems.len() != expected_count {
            return Err(format!(
                "{module} declares {} theorems, expected {expected_count}",
                theorems.len()
            ));
        }
    }

    let mut audit_src = format!("import {module}\n");
    for t in &theorems {
        audit_src.push_str(&format!("#print axioms {module}.{t}\n"));
    }
    let audit_lean = work.path().join("Audit.lean");
    fs::write(&audit_lean, &audit_src)
        .map_err(|e| format!("failed to write {}: {e}", audit_lean.display()))?;

    let combined_lean_path = format!("{}:{}", olean_dir.display(), work.path().display());
    let audit_out = Command::new(&lean_bin)
        .arg(&audit_lean)
        .env("LEAN_PATH", &combined_lean_path)
        .output()
        .map_err(|e| format!("failed to run lean axiom audit for {module}: {e}"))?;
    let audit_combined = format!(
        "{}{}",
        String::from_utf8_lossy(&audit_out.stdout),
        String::from_utf8_lossy(&audit_out.stderr)
    );
    if !audit_out.status.success() {
        return Err(format!(
            "lean axiom audit failed for {module}:\n{audit_combined}"
        ));
    }
    audit_diagnostic_axioms(&module, &theorems, &audit_combined)?;

    println!(
        "[lean-diagnostic] {module}: {} theorems, axioms ⊆ {{propext, Classical.choice, Quot.sound}}",
        theorems.len()
    );
    Ok(())
}

// ============================================================================
// 3. Step 3 Cross-A/B Invariant & Negative-Control Verifier
// ============================================================================

fn step3_usage() -> &'static str {
    "\
Usage: cargo xtask step3-check-cross-ab [--out-root <DIR>] [--pcc-bin <PATH>]
                                        [--olean-dir <DIR>] [--ssa-a <PATH>] [--ssa-b <PATH>]
                                        [--elf-a <PATH>] [--elf-b <PATH>]
                                        [--admit-a <PATH>] [--admit-b <PATH>]
                                        [--skip-crossed-source-replay]"
}

/// Pure validator for Candidate A vs Blind Cross-Family Impl B admission receipts.
pub(crate) fn validate_cross_ab_receipts(
    a: &serde_json::Value,
    b: &serde_json::Value,
) -> Result<(), String> {
    if a.get("admitted").and_then(serde_json::Value::as_bool) != Some(true)
        || a.get("live_replayed").and_then(serde_json::Value::as_bool) != Some(true)
    {
        return Err("Candidate A not live-admitted".to_string());
    }
    if b.get("admitted").and_then(serde_json::Value::as_bool) != Some(true)
        || b.get("live_replayed").and_then(serde_json::Value::as_bool) != Some(true)
    {
        return Err("Candidate B not live-admitted".to_string());
    }

    let ea = a
        .get("entries")
        .and_then(serde_json::Value::as_array)
        .and_then(|arr| arr.first())
        .ok_or_else(|| "Candidate A receipt missing entries[0]".to_string())?;
    let eb = b
        .get("entries")
        .and_then(serde_json::Value::as_array)
        .and_then(|arr| arr.first())
        .ok_or_else(|| "Candidate B receipt missing entries[0]".to_string())?;

    let check_pinned = |field: &str, va: Option<&str>, vb: Option<&str>, pinned: &str| {
        if va != Some(pinned) || vb != Some(pinned) {
            return Err(format!(
                "pinned {field} mismatch: A={va:?}, B={vb:?}, expected={pinned}"
            ));
        }
        Ok(())
    };

    check_pinned(
        "spec_id",
        ea.get("spec_id").and_then(serde_json::Value::as_str),
        eb.get("spec_id").and_then(serde_json::Value::as_str),
        PINNED_SPEC_ID,
    )?;
    check_pinned(
        "contract_id",
        ea.get("contract_id").and_then(serde_json::Value::as_str),
        eb.get("contract_id").and_then(serde_json::Value::as_str),
        PINNED_CONTRACT_ID,
    )?;
    check_pinned(
        "abi_id",
        ea.get("abi_id").and_then(serde_json::Value::as_str),
        eb.get("abi_id").and_then(serde_json::Value::as_str),
        PINNED_ABI_ID,
    )?;
    check_pinned(
        "dossier_blake3",
        a.get("dossier_blake3").and_then(serde_json::Value::as_str),
        b.get("dossier_blake3").and_then(serde_json::Value::as_str),
        PINNED_DOSSIER_BLAKE3,
    )?;
    check_pinned(
        "dossier_approval_blake3",
        a.get("dossier_approval_blake3")
            .and_then(serde_json::Value::as_str),
        b.get("dossier_approval_blake3")
            .and_then(serde_json::Value::as_str),
        PINNED_APPROVAL_BLAKE3,
    )?;

    let check_distinct = |field: &str,
                          va: Option<&serde_json::Value>,
                          vb: Option<&serde_json::Value>| {
        match (va, vb) {
            (Some(x), Some(y)) if !x.is_null() && !y.is_null() && x != y => Ok(()),
            _ => Err(format!(
                "expected distinct non-null `{field}` between Candidate A ({va:?}) and B ({vb:?})"
            )),
        }
    };

    check_distinct("image_blake3", a.get("image_blake3"), b.get("image_blake3"))?;
    check_distinct(
        "admitted_os_image_digest",
        a.get("admitted_os_image_digest"),
        b.get("admitted_os_image_digest"),
    )?;
    check_distinct("entries[0].len", ea.get("len"), eb.get("len"))?;
    check_distinct(
        "entries[0].range_blake3",
        ea.get("range_blake3"),
        eb.get("range_blake3"),
    )?;
    check_distinct(
        "entries[0].canonical_ssa_blake3",
        ea.get("canonical_ssa_blake3"),
        eb.get("canonical_ssa_blake3"),
    )?;

    Ok(())
}

pub(crate) fn validate_crossed_source_rejection(
    label: &str,
    exit_success: bool,
    output_text: &str,
) -> Result<(), String> {
    if exit_success {
        return Err(format!("{label} unexpectedly succeeded"));
    }
    let doc: serde_json::Value = serde_json::from_str(output_text.trim())
        .map_err(|e| format!("{label} did not emit valid JSON ({e}): {output_text}"))?;
    if doc.get("admitted").and_then(serde_json::Value::as_bool) != Some(false) {
        return Err(format!("{label} unexpectedly admitted: {doc}"));
    }
    let code = doc.get("error_code").and_then(serde_json::Value::as_str);
    if code != Some("E_PCC_SW_BYTES_MISMATCH") {
        return Err(format!(
            "{label} expected E_PCC_SW_BYTES_MISMATCH, got {code:?}"
        ));
    }
    Ok(())
}

pub(crate) fn validate_crossed_receipt_rejection(
    label: &str,
    exit_success: bool,
    doc: &serde_json::Value,
) -> Result<String, String> {
    if exit_success {
        return Err(format!("{label} unexpectedly succeeded"));
    }
    if doc.get("passed").and_then(serde_json::Value::as_bool) != Some(false) {
        return Err(format!("{label} expected passed=false, got {doc}"));
    }
    if doc
        .get("external_receipt_digest_matched")
        .and_then(serde_json::Value::as_bool)
        != Some(false)
    {
        return Err(format!(
            "{label} expected external_receipt_digest_matched=false, got {doc}"
        ));
    }
    if doc
        .get("release_admitted")
        .and_then(serde_json::Value::as_bool)
        != Some(false)
    {
        return Err(format!(
            "{label} expected release_admitted=false, got {doc}"
        ));
    }
    let err_str = doc
        .get("admission_receipt_error")
        .and_then(serde_json::Value::as_str)
        .unwrap_or("None")
        .to_string();
    Ok(err_str)
}

pub fn run_step3_check_cross_ab(args: &[String]) -> Result<(), String> {
    let mut out_root = env::var("NOBLE_STEP3_OUT_DIR")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "artifacts/step3".to_string());
    let mut pcc_bin = env::var("NOBLE_PCC_BIN")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "target/release/noble-pcc".to_string());
    let mut olean_dir = env::var("NOBLE_OLEAN_DIR").unwrap_or_default();
    let mut ssa_a = "kernels/os/os_nvme_queue_v2.nssa".to_string();
    let mut ssa_b = "kernels/os/os_nvme_queue_v2_ai_b.nssa".to_string();
    let mut elf_a_opt: Option<String> = None;
    let mut elf_b_opt: Option<String> = None;
    let mut admit_a_opt: Option<String> = None;
    let mut admit_b_opt: Option<String> = None;
    let mut skip_crossed_source_replay = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-root" => {
                out_root = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --out-root".to_string())?
                    .clone();
                i += 2;
            }
            "--pcc-bin" => {
                pcc_bin = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --pcc-bin".to_string())?
                    .clone();
                i += 2;
            }
            "--olean-dir" => {
                olean_dir = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --olean-dir".to_string())?
                    .clone();
                i += 2;
            }
            "--ssa-a" => {
                ssa_a = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --ssa-a".to_string())?
                    .clone();
                i += 2;
            }
            "--ssa-b" => {
                ssa_b = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --ssa-b".to_string())?
                    .clone();
                i += 2;
            }
            "--elf-a" => {
                elf_a_opt = Some(
                    args.get(i + 1)
                        .ok_or_else(|| "missing value for --elf-a".to_string())?
                        .clone(),
                );
                i += 2;
            }
            "--elf-b" => {
                elf_b_opt = Some(
                    args.get(i + 1)
                        .ok_or_else(|| "missing value for --elf-b".to_string())?
                        .clone(),
                );
                i += 2;
            }
            "--admit-a" => {
                admit_a_opt = Some(
                    args.get(i + 1)
                        .ok_or_else(|| "missing value for --admit-a".to_string())?
                        .clone(),
                );
                i += 2;
            }
            "--admit-b" => {
                admit_b_opt = Some(
                    args.get(i + 1)
                        .ok_or_else(|| "missing value for --admit-b".to_string())?
                        .clone(),
                );
                i += 2;
            }
            "--skip-crossed-source-replay" => {
                skip_crossed_source_replay = true;
                i += 1;
            }
            "-h" | "--help" => {
                println!("{}", step3_usage());
                return Ok(());
            }
            other => {
                return Err(format!("unknown argument: {other}\n{}", step3_usage()));
            }
        }
    }

    let out_root_p = PathBuf::from(&out_root);
    let elf_a = elf_a_opt
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| out_root_p.join("candidate-a/r5-hw-composed.elf"));
    let elf_b = elf_b_opt
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| out_root_p.join("candidate-b/r5-hw-composed.elf"));
    let admit_a_path = admit_a_opt
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| out_root_p.join("candidate-a/admission-receipt.json"));
    let admit_b_path = admit_b_opt
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| out_root_p.join("candidate-b/admission-receipt.json"));

    let a_raw = fs::read_to_string(&admit_a_path)
        .map_err(|e| format!("failed to read {}: {e}", admit_a_path.display()))?;
    let b_raw = fs::read_to_string(&admit_b_path)
        .map_err(|e| format!("failed to read {}: {e}", admit_b_path.display()))?;
    let a: serde_json::Value = serde_json::from_str(&a_raw)
        .map_err(|e| format!("invalid JSON in {}: {e}", admit_a_path.display()))?;
    let b: serde_json::Value = serde_json::from_str(&b_raw)
        .map_err(|e| format!("invalid JSON in {}: {e}", admit_b_path.display()))?;

    validate_cross_ab_receipts(&a, &b)?;

    if !skip_crossed_source_replay {
        for (label, elf, ssa) in [
            ("imgA_with_ssaB", &elf_a, &ssa_b),
            ("imgB_with_ssaA", &elf_b, &ssa_a),
        ] {
            let mut cmd = Command::new(&pcc_bin);
            cmd.args([
                "verify-release-profile",
                "--profile",
                "r5-hw-authorized-nvme-submit",
                "--elf",
            ])
            .arg(elf)
            .args(["--candidate-nvme-ssa", ssa, "--require-live-replay"]);
            if !olean_dir.is_empty() {
                cmd.args(["--olean-dir", &olean_dir]);
            }
            let out = cmd
                .output()
                .map_err(|e| format!("failed to run {pcc_bin} for {label}: {e}"))?;
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            let payload = if !stdout.trim().is_empty() {
                stdout.as_ref()
            } else {
                stderr.as_ref()
            };
            validate_crossed_source_rejection(label, out.status.success(), payload)?;
            println!("CROSSED_SOURCE_ELF_REJECTED {label}: error_code=E_PCC_SW_BYTES_MISMATCH");
        }
    }

    let xtask_exe = env::current_exe()
        .map_err(|e| format!("failed to locate current xtask executable: {e}"))?;
    let tmp = util::TempDirGuard::new("noble-step3-cross-rcpt")?;
    for (label, elf, ssa, rec) in [
        ("imgA_with_receiptB", &elf_a, &ssa_a, &admit_b_path),
        ("imgB_with_receiptA", &elf_b, &ssa_b, &admit_a_path),
    ] {
        let out_json = tmp.path().join(format!("{label}.json"));
        let out = Command::new(&xtask_exe)
            .args([
                "test-r5-composed-nvme-kvm",
                "--profile",
                "r5-hw-authorized-nvme-submit",
                "--candidate-nvme-ssa",
                ssa,
                "--elf",
            ])
            .arg(elf)
            .arg("--admitted-receipt")
            .arg(rec)
            .arg("--out-json")
            .arg(&out_json)
            .output()
            .map_err(|e| format!("failed to run test-r5-composed-nvme-kvm for {label}: {e}"))?;
        let raw = fs::read_to_string(&out_json)
            .map_err(|e| format!("failed to read {}: {e}", out_json.display()))?;
        let doc: serde_json::Value = serde_json::from_str(&raw)
            .map_err(|e| format!("invalid JSON in {}: {e}", out_json.display()))?;
        let err_str = validate_crossed_receipt_rejection(label, out.status.success(), &doc)?;
        println!("CROSSED_RECEIPT_REJECTED {label}: error={err_str}");
    }

    println!("STEP3_LATTICE_DAG_CROSS_AB_PASS=1");
    Ok(())
}
