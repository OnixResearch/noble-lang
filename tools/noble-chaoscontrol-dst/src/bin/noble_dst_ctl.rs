#![forbid(unsafe_code)]
//! Host-side campaign controller & verifier CLI for Noble ChaosControl DST.
//!
//! Invoked directly by `workflows/noble-chaoscontrol-dst.ncl` (Lattice DAG nodes):
//! - `build-initrd`: packages static musl `noble-dst-guest` as gzipped cpio initrd
//!   and creates a deterministic zeroed raw VirtIO-Blk disk image.
//! - `run-explore`: executes clean deterministic ChaosControl KVM exploration and
//!   emits a structured receipt (`0` safety failures, `> 0` assertions hit).
//! - `run-neg-control`: executes ChaosControl KVM exploration with a deliberate
//!   `noble_dst_bug=<variant>` planted bug, verifies bug discovery + deterministic
//!   `chaoscontrol-explore reproduce` confirmation!
//! - `verify-replay`: runs two independent deterministic explorations with identical
//!   seed/inputs into separate output dirs and verifies identical assertion & coverage digests!
//! - `evaluate-verdict`: fails closed unless every gate passed, printing `all_passed`
//!   or `denied` for Lattice's native `Condition` node.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_chaoscontrol_dst::cafs_disk::PlantedBug;
use serde_json::{json, Value};

static ATOMIC_JSON_SEQ: AtomicU64 = AtomicU64::new(1);

fn blake3_file(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("read `{}` for blake3: {e}", path.display()))?;
    Ok(blake3::hash(&bytes).to_hex().to_string())
}

fn write_json_atomic(path: &Path, value: &Value) -> Result<(), String> {
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => {
            fs::create_dir_all(p)
                .map_err(|e| format!("create dir `{}`: {e}", p.display()))?;
            p
        }
        _ => Path::new("."),
    };
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("invalid target path `{}` (missing file name)", path.display()))?;
    let bytes =
        serde_json::to_vec_pretty(value).map_err(|e| format!("serialize JSON: {e}"))?;
    let pid = std::process::id();
    let seq = ATOMIC_JSON_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = parent.join(format!(".{file_name}.tmp.{pid}.{seq}"));

    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)
        .map_err(|e| format!("create temp file `{}`: {e}", tmp_path.display()))?;
    if let Err(e) = file.write_all(&bytes).and_then(|()| file.sync_all()) {
        drop(file);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("write temp file `{}`: {e}", tmp_path.display()));
    }
    drop(file);
    if let Err(e) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "atomic rename `{}` -> `{}`: {e}",
            tmp_path.display(),
            path.display()
        ));
    }
    Ok(())
}

fn parse_flags(args: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut map = BTreeMap::new();
    let mut i = 0;
    while i < args.len() {
        let key = &args[i];
        if !key.starts_with("--") {
            return Err(format!("unexpected positional argument `{key}`"));
        }
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for flag `{key}`"))?;
        map.insert(key.clone(), val.clone());
        i += 2;
    }
    Ok(map)
}

fn req_flag<'a>(flags: &'a BTreeMap<String, String>, name: &str) -> Result<&'a str, String> {
    flags
        .get(name)
        .map(String::as_str)
        .ok_or_else(|| format!("missing required flag `{name}`"))
}

fn opt_u64(flags: &BTreeMap<String, String>, name: &str, default: u64) -> Result<u64, String> {
    match flags.get(name) {
        Some(v) => v
            .parse::<u64>()
            .map_err(|e| format!("invalid u64 for `{name}` (`{v}`): {e}")),
        None => Ok(default),
    }
}

/// Build gzipped `newc` cpio initrd containing `/init` and standard pseudo-fs mountpoints,
/// plus a deterministic zeroed raw VirtIO-Blk disk image.
fn cmd_build_initrd(flags: &BTreeMap<String, String>) -> Result<(), String> {
    let guest_bin = PathBuf::from(req_flag(flags, "--guest-bin")?);
    let initrd_out = PathBuf::from(req_flag(flags, "--out")?);
    let disk_out = PathBuf::from(req_flag(flags, "--disk-out")?);
    let receipt_out = PathBuf::from(req_flag(flags, "--receipt-out")?);
    let disk_mib = opt_u64(flags, "--disk-mib", 16)?;

    if !guest_bin.is_file() {
        return Err(format!(
            "guest binary `{}` does not exist",
            guest_bin.display()
        ));
    }

    let stage_root = initrd_out
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .join(".initrd-stage");
    if stage_root.exists() {
        fs::remove_dir_all(&stage_root)
            .map_err(|e| format!("clean stage dir `{}`: {e}", stage_root.display()))?;
    }
    for sub in ["dev", "proc", "sys", "sys/kernel/debug", "data"] {
        fs::create_dir_all(stage_root.join(sub))
            .map_err(|e| format!("mkdir `{sub}` in stage: {e}"))?;
    }

    let init_dst = stage_root.join("init");
    fs::copy(&guest_bin, &init_dst).map_err(|e| format!("copy guest bin to /init: {e}"))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&init_dst, fs::Permissions::from_mode(0o755))
            .map_err(|e| format!("chmod +x /init: {e}"))?;
    }

    if let Some(parent) = initrd_out.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("mkdir `{}`: {e}", parent.display()))?;
        }
    }

    // Build deterministic sorted file list for cpio --create -H newc -> gzip -9n.
    let entries = [
        ".",
        "./data",
        "./dev",
        "./init",
        "./proc",
        "./sys",
        "./sys/kernel",
        "./sys/kernel/debug",
    ];
    let mut cpio_child = Command::new("cpio")
        .current_dir(&stage_root)
        .args(["--quiet", "-o", "-H", "newc", "--reproducible"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn cpio: {e}"))?;

    if let Some(mut stdin) = cpio_child.stdin.take() {
        for entry in entries {
            writeln!(stdin, "{entry}").map_err(|e| format!("write cpio list: {e}"))?;
        }
    }
    let cpio_out = cpio_child
        .wait_with_output()
        .map_err(|e| format!("wait cpio: {e}"))?;
    if !cpio_out.status.success() {
        return Err(format!(
            "cpio failed: {}",
            String::from_utf8_lossy(&cpio_out.stderr)
        ));
    }

    let out_file = File::create(&initrd_out)
        .map_err(|e| format!("create `{}`: {e}", initrd_out.display()))?;
    let mut gzip_child = Command::new("gzip")
        .args(["-9", "-n", "-c"])
        .stdin(Stdio::piped())
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn gzip: {e}"))?;
    if let Some(mut stdin) = gzip_child.stdin.take() {
        stdin
            .write_all(&cpio_out.stdout)
            .map_err(|e| format!("write gzip stdin: {e}"))?;
    }
    let gzip_out = gzip_child
        .wait_with_output()
        .map_err(|e| format!("wait gzip: {e}"))?;
    if !gzip_out.status.success() {
        return Err(format!(
            "gzip failed: {}",
            String::from_utf8_lossy(&gzip_out.stderr)
        ));
    }
    let initrd_len = fs::metadata(&initrd_out)
        .map_err(|e| format!("stat `{}`: {e}", initrd_out.display()))?
        .len();
    fs::remove_dir_all(&stage_root).map_err(|e| format!("cleanup stage dir: {e}"))?;

    // Create deterministic zeroed raw VirtIO-Blk disk image.
    if let Some(parent) = disk_out.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("mkdir `{}`: {e}", parent.display()))?;
        }
    }
    let disk_bytes = disk_mib
        .checked_mul(1024 * 1024)
        .ok_or_else(|| "disk_mib overflow".to_string())?;
    let disk_file = File::create(&disk_out)
        .map_err(|e| format!("create disk `{}`: {e}", disk_out.display()))?;
    disk_file
        .set_len(disk_bytes)
        .and_then(|()| disk_file.sync_all())
        .map_err(|e| format!("size/sync disk `{}`: {e}", disk_out.display()))?;

    let receipt = json!({
        "schema": "noble-chaoscontrol-initrd/v1",
        "guest_bin_blake3": blake3_file(&guest_bin)?,
        "initrd_blake3": blake3_file(&initrd_out)?,
        "initrd_bytes": initrd_len,
        "disk_blake3": blake3_file(&disk_out)?,
        "disk_bytes": disk_bytes,
    });
    write_json_atomic(&receipt_out, &receipt)?;
    println!("build_initrd:pass");
    Ok(())
}

struct ExploreMetrics {
    exit_code: i32,
    assertions_json_blake3: String,
    checkpoint_json_blake3: String,
    total_assertions: u64,
    passed_assertions: u64,
    failed_assertions: u64,
    unreached_assertions: u64,
    bugs_count: u64,
    rounds_completed: u64,
    total_branches: u64,
    total_edges: u64,
    canonical_digest: String,
}

fn parse_explore_outputs(out_dir: &Path, exit_code: i32) -> Result<ExploreMetrics, String> {
    let assertions_path = out_dir.join("assertions.json");
    let checkpoint_path = out_dir.join("checkpoint.json");

    let assertions_raw = fs::read_to_string(&assertions_path)
        .map_err(|e| format!("read `{}`: {e}", assertions_path.display()))?;
    let assertions_val: Value = serde_json::from_str(&assertions_raw)
        .map_err(|e| format!("parse `{}`: {e}", assertions_path.display()))?;

    let checkpoint_raw = fs::read_to_string(&checkpoint_path)
        .map_err(|e| format!("read `{}`: {e}", checkpoint_path.display()))?;
    let checkpoint_val: Value = serde_json::from_str(&checkpoint_raw)
        .map_err(|e| format!("parse `{}`: {e}", checkpoint_path.display()))?;

    // Inspect assertions.json across both top-level summary fields and entry array.
    let entries = assertions_val
        .get("assertions")
        .or_else(|| assertions_val.get("entries"))
        .and_then(Value::as_array);

    let (total_assertions, passed_assertions, failed_assertions, unreached_assertions) =
        if let Some(arr) = entries {
            let mut total = 0u64;
            let mut passed = 0u64;
            let mut failed = 0u64;
            let mut unreached = 0u64;
            for item in arr {
                total += 1;
                let verdict = item
                    .get("verdict")
                    .or_else(|| item.get("status"))
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let hit_count = item
                    .get("hit_count")
                    .or_else(|| item.get("hits"))
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                let false_count = item
                    .get("false_count")
                    .or_else(|| item.get("failures"))
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                let is_fail = matches!(verdict, "failed" | "fail" | "Failed" | "FAIL")
                    || (false_count > 0
                        && item.get("kind").and_then(Value::as_str) == Some("always"));
                if is_fail {
                    failed += 1;
                } else if hit_count == 0
                    && matches!(verdict, "unreached" | "not_hit" | "Unreached" | "")
                {
                    unreached += 1;
                } else {
                    passed += 1;
                }
            }
            (total, passed, failed, unreached)
        } else {
            let total = assertions_val
                .get("total")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let passed = assertions_val
                .get("passed")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let failed = assertions_val
                .get("failed")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let unreached = assertions_val
                .get("unreached")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            (total, passed, failed, unreached)
        };

    let bugs_count = checkpoint_val
        .get("bugs")
        .and_then(Value::as_array)
        .map(|a| a.len() as u64)
        .unwrap_or(0);
    let rounds_completed = checkpoint_val
        .get("rounds_completed")
        .or_else(|| checkpoint_val.get("round"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let total_branches = checkpoint_val
        .get("total_branches")
        .or_else(|| checkpoint_val.get("branches_run"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let total_edges = checkpoint_val
        .get("total_edges")
        .or_else(|| checkpoint_val.get("coverage_edges"))
        .and_then(Value::as_u64)
        .or_else(|| {
            checkpoint_val
                .get("global_coverage")
                .and_then(|c| c.get("bitmap"))
                .and_then(Value::as_array)
                .map(|b| b.iter().filter(|x| x.as_u64().unwrap_or(0) > 0).count() as u64)
        })
        .unwrap_or(0);

    // Deterministic canonical digest combining assertions.json + global coverage + bug count
    // (excluding any wall-clock timestamps if present in checkpoint metadata).
    let canonical_obj = json!({
        "exit_code": exit_code,
        "assertions": assertions_val,
        "bugs_count": bugs_count,
        "rounds_completed": rounds_completed,
        "total_branches": total_branches,
        "total_edges": total_edges,
        "global_coverage": checkpoint_val.get("global_coverage").cloned().unwrap_or(Value::Null),
    });
    let canonical_bytes = serde_json::to_vec(&canonical_obj)
        .map_err(|e| format!("serialize canonical digest: {e}"))?;
    let canonical_digest = blake3::hash(&canonical_bytes).to_hex().to_string();

    Ok(ExploreMetrics {
        exit_code,
        assertions_json_blake3: blake3_file(&assertions_path)?,
        checkpoint_json_blake3: blake3_file(&checkpoint_path)?,
        total_assertions,
        passed_assertions,
        failed_assertions,
        unreached_assertions,
        bugs_count,
        rounds_completed,
        total_branches,
        total_edges,
        canonical_digest,
    })
}

fn invoke_explore_run(
    explore_bin: &str,
    kernel: &str,
    initrd: &str,
    disk: &str,
    out_dir: &Path,
    seed: u64,
    rounds: u64,
    branches: u64,
    ticks: u64,
    bootstrap_budget: u64,
    memory_mb: u64,
    mode: &str,
    extra_cmdline: Option<&str>,
) -> Result<(i32, String, String), String> {
    if out_dir.exists() {
        fs::remove_dir_all(out_dir)
            .map_err(|e| format!("clean out dir `{}`: {e}", out_dir.display()))?;
    }
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("create out dir `{}`: {e}", out_dir.display()))?;

    let mut cmd = Command::new(explore_bin);
    cmd.args([
        "run",
        "--kernel",
        kernel,
        "--initrd",
        initrd,
        "--disk-image",
        disk,
        "--vms",
        "1",
        "--seed",
        &seed.to_string(),
        "--rounds",
        &rounds.to_string(),
        "--branches",
        &branches.to_string(),
        "--ticks",
        &ticks.to_string(),
        "--bootstrap-budget",
        &bootstrap_budget.to_string(),
        "--memory-mb",
        &memory_mb.to_string(),
        "--mode",
        mode,
        "--output",
    ])
    .arg(out_dir);

    if let Some(extra) = extra_cmdline {
        cmd.args(["--extra-cmdline", extra]);
    }

    let output = cmd
        .output()
        .map_err(|e| format!("spawn `{explore_bin}`: {e}"))?;
    let code = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    fs::write(out_dir.join("explore-stdout.log"), &stdout)
        .map_err(|e| format!("write stdout log: {e}"))?;
    fs::write(out_dir.join("explore-stderr.log"), &stderr)
        .map_err(|e| format!("write stderr log: {e}"))?;
    Ok((code, stdout, stderr))
}

fn cmd_run_explore(flags: &BTreeMap<String, String>) -> Result<(), String> {
    let explore_bin = req_flag(flags, "--explore-bin")?;
    let kernel = req_flag(flags, "--kernel")?;
    let initrd = req_flag(flags, "--initrd")?;
    let disk = req_flag(flags, "--disk")?;
    let out_dir = PathBuf::from(req_flag(flags, "--out-dir")?);
    let receipt_out = PathBuf::from(req_flag(flags, "--receipt-out")?);
    let seed = opt_u64(flags, "--seed", 42)?;
    let rounds = opt_u64(flags, "--rounds", 6)?;
    let branches = opt_u64(flags, "--branches", 4)?;
    let ticks = opt_u64(flags, "--ticks", 800)?;
    let bootstrap_budget = opt_u64(flags, "--bootstrap-budget", 20000)?;
    let memory_mb = opt_u64(flags, "--memory-mb", 128)?;
    let mode = flags.get("--mode").map(String::as_str).unwrap_or("hybrid");

    let (code, _stdout, stderr) = invoke_explore_run(
        explore_bin,
        kernel,
        initrd,
        disk,
        &out_dir,
        seed,
        rounds,
        branches,
        ticks,
        bootstrap_budget,
        memory_mb,
        mode,
        Some("clocksource=jiffies notsc"),
    )?;

    if code != 0 {
        return Err(format!(
            "clean ChaosControl exploration failed with exit_code={code}; stderr tail: {}",
            stderr.lines().rev().take(15).collect::<Vec<_>>().join(" | ")
        ));
    }

    let metrics = parse_explore_outputs(&out_dir, code)?;
    let passed = metrics.exit_code == 0
        && metrics.bugs_count == 0
        && metrics.failed_assertions == 0
        && metrics.passed_assertions > 0;

    let receipt = json!({
        "schema": "noble-chaoscontrol-explore-receipt/v1",
        "passed": passed,
        "exit_code": metrics.exit_code,
        "seed": seed,
        "rounds": rounds,
        "branches": branches,
        "ticks": ticks,
        "mode": mode,
        "kernel_blake3": blake3_file(Path::new(kernel))?,
        "initrd_blake3": blake3_file(Path::new(initrd))?,
        "disk_blake3": blake3_file(Path::new(disk))?,
        "bugs_count": metrics.bugs_count,
        "total_assertions": metrics.total_assertions,
        "passed_assertions": metrics.passed_assertions,
        "failed_assertions": metrics.failed_assertions,
        "unreached_assertions": metrics.unreached_assertions,
        "rounds_completed": metrics.rounds_completed,
        "total_branches": metrics.total_branches,
        "total_edges": metrics.total_edges,
        "assertions_json_blake3": metrics.assertions_json_blake3,
        "checkpoint_json_blake3": metrics.checkpoint_json_blake3,
        "canonical_digest": metrics.canonical_digest,
    });
    write_json_atomic(&receipt_out, &receipt)?;
    if !passed {
        return Err("clean exploration failed gate checks".to_string());
    }
    println!("run_explore:pass");
    Ok(())
}

fn find_first_bug_file(dir: &Path) -> Result<Option<PathBuf>, String> {
    let mut found: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("read dir `{}`: {e}", dir.display()))?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| {
            path.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("bug_") && n.ends_with(".json"))
        })
        .collect();
    found.sort();
    Ok(found.into_iter().next())
}

fn cmd_run_neg_control(flags: &BTreeMap<String, String>) -> Result<(), String> {
    let explore_bin = req_flag(flags, "--explore-bin")?;
    let kernel = req_flag(flags, "--kernel")?;
    let initrd = req_flag(flags, "--initrd")?;
    let disk = req_flag(flags, "--disk")?;
    let out_dir = PathBuf::from(req_flag(flags, "--out-dir")?);
    let receipt_out = PathBuf::from(req_flag(flags, "--receipt-out")?);
    let bug_str = req_flag(flags, "--bug")?;
    let bug = PlantedBug::parse(bug_str)
        .ok_or_else(|| format!("unknown planted bug variant `{bug_str}`"))?;
    if bug == PlantedBug::None {
        return Err("neg-control requires a non-empty planted bug variant".to_string());
    }
    let seed = opt_u64(flags, "--seed", 42)?;
    let rounds = opt_u64(flags, "--rounds", 3)?;
    let branches = opt_u64(flags, "--branches", 2)?;
    let ticks = opt_u64(flags, "--ticks", 600)?;
    let bootstrap_budget = opt_u64(flags, "--bootstrap-budget", 20000)?;
    let memory_mb = opt_u64(flags, "--memory-mb", 128)?;
    let mode = flags.get("--mode").map(String::as_str).unwrap_or("hybrid");

    let extra_cmdline = format!("noble_dst_bug={} clocksource=jiffies notsc", bug.as_str());
    let (code, _stdout, stderr) = invoke_explore_run(
        explore_bin,
        kernel,
        initrd,
        disk,
        &out_dir,
        seed,
        rounds,
        branches,
        ticks,
        bootstrap_budget,
        memory_mb,
        mode,
        Some(&extra_cmdline),
    )?;

    // ChaosControl exits 1 when safety bugs are discovered.
    if code != 1 {
        return Err(format!(
            "planted-bug negative control `{}` expected exit_code=1 (bug found), got {code}; stderr: {}",
            bug.as_str(),
            stderr.lines().rev().take(10).collect::<Vec<_>>().join(" | ")
        ));
    }

    let metrics = parse_explore_outputs(&out_dir, code)?;
    let mut bug_file = find_first_bug_file(&out_dir)?;
    if bug_file.is_none() {
        let export_dir = out_dir.join("exported-bugs");
        fs::create_dir_all(&export_dir).map_err(|e| format!("mkdir export_dir: {e}"))?;
        let exp = Command::new(explore_bin)
            .args(["export-bugs", "--checkpoint"])
            .arg(out_dir.join("checkpoint.json"))
            .arg("--output")
            .arg(&export_dir)
            .args(["--max-bugs", "1"])
            .output()
            .map_err(|e| format!("spawn export-bugs: {e}"))?;
        if !exp.status.success() {
            return Err(format!(
                "export-bugs failed: {}",
                String::from_utf8_lossy(&exp.stderr)
            ));
        }
        bug_file = find_first_bug_file(&export_dir)?;
    }

    let bug_path =
        bug_file.ok_or_else(|| "planted-bug run exited 1 but no bug_*.json found".to_string())?;
    let verdict_path = out_dir.join("reproduce-verdict.json");

    let repro = Command::new(explore_bin)
        .args([
            "reproduce",
            "--kernel",
            kernel,
            "--initrd",
            initrd,
            "--disk-image",
            disk,
            "--vms",
            "1",
            "--bootstrap-budget",
            &bootstrap_budget.to_string(),
            "--memory-mb",
            &memory_mb.to_string(),
            "--extra-cmdline",
            &extra_cmdline,
            "--bug",
        ])
        .arg(&bug_path)
        .arg("--verdict-output")
        .arg(&verdict_path)
        .output()
        .map_err(|e| format!("spawn reproduce: {e}"))?;
    let repro_exit = repro.status.code().unwrap_or(-1);
    fs::write(out_dir.join("reproduce-stdout.log"), &repro.stdout)
        .map_err(|e| format!("write reproduce stdout: {e}"))?;
    fs::write(out_dir.join("reproduce-stderr.log"), &repro.stderr)
        .map_err(|e| format!("write reproduce stderr: {e}"))?;

    let verdict_val: Value = if verdict_path.is_file() {
        let raw = fs::read_to_string(&verdict_path)
            .map_err(|e| format!("read verdict `{}`: {e}", verdict_path.display()))?;
        serde_json::from_str(&raw).map_err(|e| format!("parse verdict: {e}"))?
    } else {
        Value::Null
    };

    let reproduced_ok = repro_exit == 0 && verdict_path.is_file();
    let passed = code == 1 && metrics.bugs_count > 0 && reproduced_ok;

    let receipt = json!({
        "schema": "noble-chaoscontrol-neg-control-receipt/v1",
        "passed": passed,
        "planted_bug": bug.as_str(),
        "explore_exit_code": code,
        "bugs_caught": metrics.bugs_count,
        "bug_artifact_blake3": blake3_file(&bug_path)?,
        "reproduce_exit_code": repro_exit,
        "reproduced_deterministically": reproduced_ok,
        "reproduce_verdict": verdict_val,
    });
    write_json_atomic(&receipt_out, &receipt)?;
    if !passed {
        return Err(format!(
            "planted-bug negative control `{}` did not pass full catch+reproduce gate",
            bug.as_str()
        ));
    }
    println!("run_neg_control:pass");
    Ok(())
}

fn cmd_verify_replay(flags: &BTreeMap<String, String>) -> Result<(), String> {
    let explore_bin = req_flag(flags, "--explore-bin")?;
    let kernel = req_flag(flags, "--kernel")?;
    let initrd = req_flag(flags, "--initrd")?;
    let disk = req_flag(flags, "--disk")?;
    let out_dir = PathBuf::from(req_flag(flags, "--out-dir")?);
    let receipt_out = PathBuf::from(req_flag(flags, "--receipt-out")?);
    let seed = opt_u64(flags, "--seed", 1337)?;
    let rounds = opt_u64(flags, "--rounds", 3)?;
    let branches = opt_u64(flags, "--branches", 2)?;
    let ticks = opt_u64(flags, "--ticks", 500)?;
    let bootstrap_budget = opt_u64(flags, "--bootstrap-budget", 20000)?;
    let memory_mb = opt_u64(flags, "--memory-mb", 128)?;
    let mode = flags.get("--mode").map(String::as_str).unwrap_or("hybrid");

    let run_a_dir = out_dir.join("run-a");
    let run_b_dir = out_dir.join("run-b");

    let (code_a, _, stderr_a) = invoke_explore_run(
        explore_bin,
        kernel,
        initrd,
        disk,
        &run_a_dir,
        seed,
        rounds,
        branches,
        ticks,
        bootstrap_budget,
        memory_mb,
        mode,
        Some("clocksource=jiffies notsc"),
    )?;
    if code_a != 0 {
        return Err(format!(
            "replay run A failed with exit_code={code_a}: {}",
            stderr_a.lines().rev().take(10).collect::<Vec<_>>().join(" | ")
        ));
    }

    let (code_b, _, stderr_b) = invoke_explore_run(
        explore_bin,
        kernel,
        initrd,
        disk,
        &run_b_dir,
        seed,
        rounds,
        branches,
        ticks,
        bootstrap_budget,
        memory_mb,
        mode,
        Some("clocksource=jiffies notsc"),
    )?;
    if code_b != 0 {
        return Err(format!(
            "replay run B failed with exit_code={code_b}: {}",
            stderr_b.lines().rev().take(10).collect::<Vec<_>>().join(" | ")
        ));
    }

    let m_a = parse_explore_outputs(&run_a_dir, code_a)?;
    let m_b = parse_explore_outputs(&run_b_dir, code_b)?;

    let identical = m_a.canonical_digest == m_b.canonical_digest
        && m_a.assertions_json_blake3 == m_b.assertions_json_blake3
        && m_a.total_edges == m_b.total_edges
        && m_a.passed_assertions == m_b.passed_assertions
        && m_a.bugs_count == 0
        && m_b.bugs_count == 0;

    let receipt = json!({
        "schema": "noble-chaoscontrol-replay-receipt/v1",
        "passed": identical,
        "seed": seed,
        "rounds": rounds,
        "branches": branches,
        "ticks": ticks,
        "mode": mode,
        "run_a_canonical_digest": m_a.canonical_digest,
        "run_b_canonical_digest": m_b.canonical_digest,
        "run_a_assertions_blake3": m_a.assertions_json_blake3,
        "run_b_assertions_blake3": m_b.assertions_json_blake3,
        "run_a_edges": m_a.total_edges,
        "run_b_edges": m_b.total_edges,
        "identical_deterministic_replay": identical,
    });
    write_json_atomic(&receipt_out, &receipt)?;
    if !identical {
        return Err(format!(
            "deterministic replay diverged: A={} vs B={}",
            m_a.canonical_digest, m_b.canonical_digest
        ));
    }
    println!("verify_replay:pass");
    Ok(())
}

fn read_json_file(path: &str) -> Result<Value, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{path}`: {e}"))?;
    serde_json::from_str(&raw).map_err(|e| format!("parse `{path}`: {e}"))
}

fn cmd_evaluate_verdict(flags: &BTreeMap<String, String>) -> Result<(), String> {
    let explore_val = read_json_file(req_flag(flags, "--explore-json")?)?;
    let neg_val = read_json_file(req_flag(flags, "--neg-json")?)?;
    let replay_val = read_json_file(req_flag(flags, "--replay-json")?)?;
    let out_json = PathBuf::from(req_flag(flags, "--out-json")?);

    let explore_ok = explore_val.get("passed").and_then(Value::as_bool) == Some(true)
        && explore_val.get("bugs_count").and_then(Value::as_u64) == Some(0)
        && explore_val.get("failed_assertions").and_then(Value::as_u64) == Some(0)
        && explore_val
            .get("passed_assertions")
            .and_then(Value::as_u64)
            .unwrap_or(0)
            > 0;

    let neg_ok = neg_val.get("passed").and_then(Value::as_bool) == Some(true)
        && neg_val.get("bugs_caught").and_then(Value::as_u64).unwrap_or(0) > 0
        && neg_val
            .get("reproduced_deterministically")
            .and_then(Value::as_bool)
            == Some(true);

    let replay_ok = replay_val.get("passed").and_then(Value::as_bool) == Some(true)
        && replay_val
            .get("identical_deterministic_replay")
            .and_then(Value::as_bool)
            == Some(true);

    let all_passed = explore_ok && neg_ok && replay_ok;
    let verdict = json!({
        "schema": "noble-chaoscontrol-dst-verdict/v1",
        "all_gates_passed": all_passed,
        "gates": {
            "clean_explore": explore_ok,
            "planted_bug_neg_control": neg_ok,
            "deterministic_replay": replay_ok,
        },
        "summary": {
            "clean_passed_assertions": explore_val.get("passed_assertions").cloned().unwrap_or(Value::Null),
            "clean_total_edges": explore_val.get("total_edges").cloned().unwrap_or(Value::Null),
            "neg_planted_bug": neg_val.get("planted_bug").cloned().unwrap_or(Value::Null),
            "neg_bugs_caught": neg_val.get("bugs_caught").cloned().unwrap_or(Value::Null),
            "replay_canonical_digest": replay_val.get("run_a_canonical_digest").cloned().unwrap_or(Value::Null),
        }
    });
    write_json_atomic(&out_json, &verdict)?;
    if all_passed {
        println!("all_passed");
    } else {
        println!("denied");
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "usage: noble-dst-ctl <build-initrd|run-explore|run-neg-control|verify-replay|evaluate-verdict> [--flag value ...]"
        );
        std::process::exit(2);
    }
    let subcmd = args[1].as_str();
    let flags = match parse_flags(&args[2..]) {
        Ok(f) => f,
        Err(err) => {
            eprintln!("error: {err}");
            std::process::exit(2);
        }
    };
    let res = match subcmd {
        "build-initrd" => cmd_build_initrd(&flags),
        "run-explore" => cmd_run_explore(&flags),
        "run-neg-control" => cmd_run_neg_control(&flags),
        "verify-replay" => cmd_verify_replay(&flags),
        "evaluate-verdict" => cmd_evaluate_verdict(&flags),
        other => Err(format!("unknown subcommand `{other}`")),
    };
    if let Err(err) = res {
        eprintln!("noble-dst-ctl {subcmd} failed: {err}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn unique_test_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        std::env::temp_dir().join(format!(
            "noble-dst-ctl-{tag}-{}-{nanos}",
            std::process::id()
        ))
    }

    #[test]
    fn write_json_atomic_writes_replaces_and_leaves_zero_tmp_files() {
        let dir = unique_test_dir("atomic-json");
        let target = dir.join("receipt.json");

        let v1 = json!({ "version": 1, "passed": true });
        write_json_atomic(&target, &v1).expect("initial atomic write");
        let parsed1: Value =
            serde_json::from_str(&fs::read_to_string(&target).expect("read v1")).expect("parse v1");
        assert_eq!(parsed1, v1);

        let v2 = json!({ "version": 2, "passed": true });
        write_json_atomic(&target, &v2).expect("atomic overwrite");
        let parsed2: Value =
            serde_json::from_str(&fs::read_to_string(&target).expect("read v2")).expect("parse v2");
        assert_eq!(parsed2, v2);

        // Attempt atomic rename onto a directory -> must fail and clean up its temp file.
        let dir_target = dir.join("is_a_dir");
        fs::create_dir_all(&dir_target).expect("create blocking dir");
        let err = write_json_atomic(&dir_target, &v2)
            .expect_err("rename over non-empty/directory path must fail");
        assert!(err.contains("atomic rename"), "unexpected error: {err}");

        let leftover_tmps: Vec<_> = fs::read_dir(&dir)
            .expect("read_dir")
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().contains(".tmp."))
            .collect();
        assert!(
            leftover_tmps.is_empty(),
            "expected zero leftover .tmp.* files, found: {leftover_tmps:?}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
