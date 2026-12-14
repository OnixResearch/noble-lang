#![forbid(unsafe_code)]
//! Direct Rust port of `scripts/pcc-route-coverage.mjs` (`noble-pcc-route-coverage/v1`).
//!
//! Compiles every `kernels/**/*.nssa` with untrusted `noble-lower compile-store-world-regalloc`
//! and asks `noble-pcc-legacy verify-store-world-regalloc-pcc` to certify the bytes with zero
//! per-kernel Lean along `regalloc_leaf` and `regalloc_linked`.
//!
//! Enforces:
//! - Lean 4.35.0 version check
//! - Dependency-ordered base `.olean` closure build with BLAKE3 `source-stamps.json`
//! - 5 GiB resident memory ceiling across the verifier process tree + wall-clock timeout
//! - Exact `require_route_binding` verification + TOCTOU ELF/alloc-map digest re-verification
//! - Permitted axiom subset (`Classical.choice`, `Quot.sound`, `propext`)
//! - Byte-for-byte deterministic JSON matching `verification/pcc-route-coverage.json`

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use serde::Serialize;
use serde_json::Value;

use crate::route_binding::{require_route_binding, CoverageRouteId};
use crate::{
    cli_arg_val, cli_has_flag, create_private_temp_dir, first_line_200, list_nssa_files,
    rel_slash_path, remove_dir_all_checked, resolve_noble_binary,
};

const LEDGER_SCHEMA: &str = "noble-pcc-route-coverage/v1";
const REQUIRED_LEAN_VERSION: &str = "4.35.0";
const PERMITTED_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];
const MEMORY_BUDGET_KIB: u64 = 5 * 1024 * 1024;
const DEFAULT_TIMEOUT_MS: u64 = 900_000;

const RESOURCE_SKIPS_LEAF: [&str; 0] = [];
const RESOURCE_SKIPS_LINKED: [&str; 4] = [
    "kernels/crypto/keccak_f1600.nssa",
    "kernels/crypto/lms_verify.nssa",
    "kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa",
    "kernels/parse/http1_req_parse.nssa",
];

#[derive(Clone, Copy, Debug)]
struct RouteSpec {
    id: CoverageRouteId,
    compile_args: &'static [&'static str],
    closure_root: &'static str,
}

const ROUTES: [RouteSpec; 2] = [
    RouteSpec {
        id: CoverageRouteId::RegallocLeaf,
        compile_args: &[],
        closure_root: "X86_64RegAllocSem",
    },
    RouteSpec {
        id: CoverageRouteId::RegallocLinked,
        compile_args: &["--canonical-linked-pcc"],
        closure_root: "X86_64RegAllocLinkedSem",
    },
];

#[derive(Clone, Debug, Serialize)]
struct ResourceSkipsDoc {
    regalloc_leaf: Vec<&'static str>,
    regalloc_linked: Vec<&'static str>,
}

#[derive(Clone, Debug, Default, Serialize)]
struct RouteSummaryCounts {
    verified: usize,
    rejected: usize,
    skipped: usize,
    not_compiled: usize,
}

#[derive(Clone, Debug, Serialize)]
struct RoutesSummaryDoc {
    regalloc_leaf: RouteSummaryCounts,
    regalloc_linked: RouteSummaryCounts,
}

#[derive(Clone, Debug, Serialize)]
struct CoverageSummaryDoc {
    kernels: usize,
    proven_by_some_route: usize,
    routes: RoutesSummaryDoc,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct LedgerRouteEntry {
    compile: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    text_len: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    baseline_text_len: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verify: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error_code: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct KernelRoutesDoc {
    #[serde(skip_serializing_if = "Option::is_none")]
    regalloc_leaf: Option<LedgerRouteEntry>,
    #[serde(skip_serializing_if = "Option::is_none")]
    regalloc_linked: Option<LedgerRouteEntry>,
}

#[derive(Clone, Debug, Serialize)]
struct CoverageLedgerDoc {
    schema: &'static str,
    trust_model: &'static str,
    lean_version: &'static str,
    resource_skips: ResourceSkipsDoc,
    note: &'static str,
    summary: CoverageSummaryDoc,
    kernels: BTreeMap<String, KernelRoutesDoc>,
}

#[derive(Debug)]
struct RunResult {
    status: Option<i32>,
    stdout: String,
    stderr: String,
    stopped: Option<&'static str>,
}

#[derive(Debug)]
enum RouteOutcome {
    Finished {
        entry: LedgerRouteEntry,
        ms: Option<u128>,
        detail: Option<String>,
    },
    Unfinished {
        reason: String,
    },
}

fn blake3_hex_bytes(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

fn blake3_hex_file(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed reading {}: {e}", path.display()))?;
    Ok(blake3_hex_bytes(&bytes))
}

struct PsTable {
    children: HashMap<u32, Vec<u32>>,
    rss: HashMap<u32, u64>,
}

fn parse_ps_table() -> Result<PsTable, String> {
    let out = Command::new("ps")
        .args(["-eo", "pid=,ppid=,rss="])
        .output()
        .map_err(|_| "`ps` is required to enforce the memory budget".to_string())?;
    if !out.status.success() {
        return Err("`ps` is required to enforce the memory budget".to_string());
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut children: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut rss: HashMap<u32, u64> = HashMap::new();
    for line in stdout.lines() {
        let mut parts = line.split_whitespace();
        let (Some(p), Some(pp), Some(r), None) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        if let (Ok(pid), Ok(ppid), Ok(rss_kib)) =
            (p.parse::<u32>(), pp.parse::<u32>(), r.parse::<u64>())
        {
            rss.insert(pid, rss_kib);
            children.entry(ppid).or_default().push(pid);
        }
    }
    Ok(PsTable { children, rss })
}

fn collect_descendants(root_pid: u32, children: &HashMap<u32, Vec<u32>>) -> Vec<u32> {
    let mut order = Vec::new();
    let mut stack = vec![root_pid];
    while let Some(pid) = stack.pop() {
        order.push(pid);
        if let Some(kids) = children.get(&pid) {
            for &kid in kids {
                stack.push(kid);
            }
        }
    }
    order
}

fn tree_rss_kib(root_pid: u32) -> Result<u64, String> {
    let ps = parse_ps_table()?;
    let pids = collect_descendants(root_pid, &ps.children);
    let mut total: u64 = 0;
    for pid in pids {
        total = total.saturating_add(ps.rss.get(&pid).copied().unwrap_or(0));
    }
    Ok(total)
}

fn kill_process_tree(root_pid: u32) {
    if let Ok(ps) = parse_ps_table() {
        let mut pids = collect_descendants(root_pid, &ps.children);
        pids.reverse();
        for pid in pids {
            let _ = Command::new("kill")
                .args(["-KILL", &pid.to_string()])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }
}

fn cleanup_orphaned_sandbox_dirs(child_pid: u32) {
    let prefix = format!("noble_pcc_regalloc_{child_pid}_");
    let tmp = std::env::temp_dir();
    if let Ok(entries) = fs::read_dir(&tmp) {
        for entry in entries.flatten() {
            if let Some(name) = entry.file_name().to_str() {
                if name.starts_with(&prefix) {
                    let target = entry.path();
                    let _ = Command::new("chmod")
                        .args(["-R", "u+rwx"])
                        .arg(&target)
                        .stdout(Stdio::null())
                        .stderr(Stdio::null())
                        .status();
                    let _ = fs::remove_dir_all(&target);
                }
            }
        }
    }
}

fn run_budgeted(
    bin: &Path,
    args: &[String],
    timeout_ms: u64,
    enforce_mem_budget: bool,
) -> Result<RunResult, String> {
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed spawning {}: {e}", bin.display()))?;
    let pid = child.id();

    let mut stdout_pipe = child
        .stdout
        .take()
        .ok_or_else(|| "missing stdout pipe".to_string())?;
    let mut stderr_pipe = child
        .stderr
        .take()
        .ok_or_else(|| "missing stderr pipe".to_string())?;

    let stdout_thread = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe.read_to_end(&mut buf);
        String::from_utf8_lossy(&buf).into_owned()
    });
    let stderr_thread = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe.read_to_end(&mut buf);
        String::from_utf8_lossy(&buf).into_owned()
    });

    let started = Instant::now();
    let timeout = Duration::from_millis(timeout_ms);
    let mut last_mem_check = Instant::now();
    let mut stopped: Option<&'static str> = None;

    let exit_status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if started.elapsed() >= timeout {
                    stopped = Some("timeout");
                    kill_process_tree(pid);
                    let _ = child.kill();
                    break child.wait().ok();
                }
                if enforce_mem_budget && last_mem_check.elapsed() >= Duration::from_millis(500) {
                    last_mem_check = Instant::now();
                    if tree_rss_kib(pid)? > MEMORY_BUDGET_KIB {
                        stopped = Some("over_budget");
                        kill_process_tree(pid);
                        let _ = child.kill();
                        break child.wait().ok();
                    }
                }
                thread::sleep(Duration::from_millis(25));
            }
            Err(e) => return Err(format!("try_wait failed on {}: {e}", bin.display())),
        }
    };

    if stopped.is_some() {
        cleanup_orphaned_sandbox_dirs(pid);
    }

    let stdout = stdout_thread.join().unwrap_or_default();
    let stderr = stderr_thread.join().unwrap_or_default();

    Ok(RunResult {
        status: exit_status.and_then(|s| s.code()),
        stdout,
        stderr,
        stopped,
    })
}

/// Strip Lean block comments `/- ... -/` and line comments `-- ...` (matching JS regex).
pub fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'-' && bytes[i + 1] == b'/') {
                i += 1;
            }
            if i + 1 < bytes.len() {
                i += 2;
            } else {
                break;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else {
            let ch = src[i..].chars().next().unwrap_or('\0');
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn local_imports(proofs_dir: &Path, module: &str) -> Result<Vec<String>, String> {
    let path = proofs_dir.join(format!("{module}.lean"));
    let src = fs::read_to_string(&path)
        .map_err(|e| format!("failed reading Lean module {}: {e}", path.display()))?;
    let cleaned = strip_lean_comments(&src);
    let mut out = Vec::new();
    for line in cleaned.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("import") {
            let Some(first_ws) = rest.chars().next() else {
                continue;
            };
            if !first_ws.is_whitespace() {
                continue;
            }
            let ident_rest = rest.trim_start();
            let ident: String = ident_rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                .collect();
            if !ident.is_empty() && proofs_dir.join(format!("{ident}.lean")).is_file() {
                out.push(ident);
            }
        }
    }
    Ok(out)
}

pub(crate) fn closure_of(proofs_dir: &Path, root: &str) -> Result<Vec<String>, String> {
    let mut order = Vec::new();
    let mut seen = BTreeSet::new();
    fn visit(
        proofs_dir: &Path,
        mod_name: &str,
        seen: &mut BTreeSet<String>,
        order: &mut Vec<String>,
    ) -> Result<(), String> {
        if !seen.insert(mod_name.to_string()) {
            return Ok(());
        }
        for dep in local_imports(proofs_dir, mod_name)? {
            visit(proofs_dir, &dep, seen, order)?;
        }
        order.push(mod_name.to_string());
        Ok(())
    }
    visit(proofs_dir, root, &mut seen, &mut order)?;
    Ok(order)
}

fn ensure_base_oleans(
    lean_bin: &Path,
    proofs_dir: &Path,
    olean_dir: &Path,
    modules: &[String],
) -> Result<(), String> {
    fs::create_dir_all(olean_dir)
        .map_err(|e| format!("failed creating olean dir {}: {e}", olean_dir.display()))?;
    let stamp_path = olean_dir.join("source-stamps.json");
    let mut stamps: BTreeMap<String, String> = if stamp_path.is_file() {
        fs::read_to_string(&stamp_path)
            .ok()
            .and_then(|s| serde_json::from_str(&s).ok())
            .unwrap_or_default()
    } else {
        BTreeMap::new()
    };

    let mut rebuilt = false;
    for mod_name in modules {
        let src_path = proofs_dir.join(format!("{mod_name}.lean"));
        let src_hash = blake3_hex_file(&src_path)?;
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        if !rebuilt
            && stamps.get(mod_name).map(String::as_str) == Some(src_hash.as_str())
            && olean_path.is_file()
        {
            continue;
        }
        rebuilt = true;
        let started = Instant::now();
        let out = Command::new(lean_bin)
            .arg("-R")
            .arg(proofs_dir)
            .arg("-o")
            .arg(&olean_path)
            .arg(&src_path)
            .env("LEAN_PATH", olean_dir)
            .output()
            .map_err(|e| format!("failed spawning lean for {mod_name}: {e}"))?;
        if !out.status.success() {
            return Err(format!(
                "lean failed building {mod_name}.olean:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        stamps.insert(mod_name.clone(), src_hash);
        let serialized = serde_json::to_string_pretty(&stamps)
            .map_err(|e| format!("failed serializing source-stamps.json: {e}"))?;
        fs::write(&stamp_path, format!("{serialized}\n"))
            .map_err(|e| format!("failed writing {}: {e}", stamp_path.display()))?;
        eprintln!(
            "  [base] {mod_name}.olean built in {:.0}s",
            started.elapsed().as_secs_f64()
        );
    }
    Ok(())
}

fn is_resource_skip(route: CoverageRouteId, rel: &str) -> bool {
    match route {
        CoverageRouteId::RegallocLeaf => RESOURCE_SKIPS_LEAF.contains(&rel),
        CoverageRouteId::RegallocLinked => RESOURCE_SKIPS_LINKED.contains(&rel),
    }
}

struct RouteRunCtx<'a> {
    tmp_dir: &'a Path,
    noble_lower: &'a Path,
    noble_pcc_legacy: &'a Path,
    proofs_dir: &'a Path,
    lean_bin: &'a Path,
    olean_dir: &'a Path,
    timeout_ms: u64,
}

/// Extract a non-empty error code from JSON (`code` falling through to `error_code` when
/// `code` is missing, `null`, non-string, or empty/whitespace).
fn extract_nonempty_error_code(val: &Value) -> Option<String> {
    val.get("code")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .or_else(|| {
            val.get("error_code")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
        })
        .map(ToOwned::to_owned)
}

/// Classify a non-verified verifier run into either a definite rejection verdict
/// (`Some(error_code)`) or `None` (unfinished: timed out, killed by signal / `status: None`,
/// missing or empty `error_code`).
fn classify_rejected_verdict(
    exit_code: Option<i32>,
    stopped: Option<&str>,
    ver_json: Option<&Value>,
    detail: &str,
) -> Option<String> {
    if stopped == Some("timeout") || exit_code.is_none() {
        return None;
    }
    let error_code = ver_json.and_then(extract_nonempty_error_code)?;
    let detail_lower = detail.to_ascii_lowercase();
    if detail.contains("(exit None)") || detail_lower.contains("timed out") {
        return None;
    }
    Some(error_code)
}

fn run_route_for_kernel(
    route: RouteSpec,
    kernel_path: &Path,
    rel: &str,
    pins_csv: &str,
    ctx: &RouteRunCtx<'_>,
) -> Result<RouteOutcome, String> {
    let stem = format!("{}.{}", blake3_hex_bytes(rel.as_bytes()), route.id.as_str());
    let elf_path = ctx.tmp_dir.join(format!("{stem}.so"));
    let map_path = ctx.tmp_dir.join(format!("{stem}.alloc-map.json"));

    let mut comp_args = vec![
        "compile-store-world-regalloc".to_string(),
        "--ssa".to_string(),
        kernel_path.display().to_string(),
    ];
    for &arg in route.compile_args {
        comp_args.push(arg.to_string());
    }
    comp_args.push("--out-elf".to_string());
    comp_args.push(elf_path.display().to_string());
    comp_args.push("--out-alloc-map".to_string());
    comp_args.push(map_path.display().to_string());

    let comp = run_budgeted(ctx.noble_lower, &comp_args, 120_000, false)?;
    let comp_json: Option<Value> = serde_json::from_str(&comp.stdout).ok();
    let comp_ok = comp.status == Some(0)
        && comp_json
            .as_ref()
            .and_then(|v| v.get("status"))
            .and_then(Value::as_str)
            == Some("ok");
    if !comp_ok {
        let code = comp_json
            .as_ref()
            .and_then(extract_nonempty_error_code)
            .unwrap_or_else(|| "E_COMPILE_FAILED".to_string());
        let detail = comp_json
            .as_ref()
            .and_then(|v| v.get("error"))
            .and_then(Value::as_str)
            .map(first_line_200);
        return Ok(RouteOutcome::Finished {
            entry: LedgerRouteEntry {
                compile: code,
                text_len: None,
                baseline_text_len: None,
                verify: None,
                error_code: None,
            },
            ms: None,
            detail,
        });
    }

    let comp_json = comp_json.ok_or_else(|| {
        format!(
            "compile receipt for {} [{}] is not JSON",
            kernel_path.display(),
            route.id.as_str()
        )
    })?;
    let linked = matches!(route.id, CoverageRouteId::RegallocLinked);
    let text_len = if linked {
        comp_json.get("linked_text_len").and_then(Value::as_u64)
    } else {
        comp_json.get("regalloc_text_len").and_then(Value::as_u64)
    };
    let baseline_len = if linked {
        comp_json
            .get("baseline_linked_text_len")
            .and_then(Value::as_u64)
    } else {
        comp_json.get("baseline_text_len").and_then(Value::as_u64)
    };
    let (Some(text_len), Some(baseline_len)) = (text_len, baseline_len) else {
        return Err(format!(
            "compile receipt for {} [{}] has no text length",
            kernel_path.display(),
            route.id.as_str()
        ));
    };
    if text_len == 0 || baseline_len == 0 {
        return Err(format!(
            "compile receipt for {} [{}] has non-positive text length",
            kernel_path.display(),
            route.id.as_str()
        ));
    }

    let elf_digest = blake3_hex_file(&elf_path)?;
    let map_digest = blake3_hex_file(&map_path)?;
    if comp_json.get("elf_blake3").and_then(Value::as_str) != Some(elf_digest.as_str()) {
        return Err(format!(
            "compiled ELF mismatch for {rel} [{}]",
            route.id.as_str()
        ));
    }

    if is_resource_skip(route.id, rel) {
        return Ok(RouteOutcome::Finished {
            entry: LedgerRouteEntry {
                compile: "ok".to_string(),
                text_len: Some(text_len),
                baseline_text_len: Some(baseline_len),
                verify: Some("skipped".to_string()),
                error_code: Some("E_COVERAGE_RESOURCE_BUDGET".to_string()),
            },
            ms: None,
            detail: None,
        });
    }

    let ver_args = vec![
        "verify-store-world-regalloc-pcc".to_string(),
        "--ssa".to_string(),
        kernel_path.display().to_string(),
        "--elf".to_string(),
        elf_path.display().to_string(),
        "--alloc-map".to_string(),
        map_path.display().to_string(),
        "--proof-dir".to_string(),
        ctx.proofs_dir.display().to_string(),
        "--lean-bin".to_string(),
        ctx.lean_bin.display().to_string(),
        "--olean-dir".to_string(),
        ctx.olean_dir.display().to_string(),
        "--timeout-ms".to_string(),
        ctx.timeout_ms.to_string(),
        "--allow-unpinned-lean".to_string(),
        "--allow-unpinned-base-cache".to_string(),
        "--expected-olean-blake3".to_string(),
        pins_csv.to_string(),
    ];

    let started = Instant::now();
    let ver = run_budgeted(ctx.noble_pcc_legacy, &ver_args, ctx.timeout_ms + 60_000, true)?;
    let elapsed_ms = started.elapsed().as_millis();
    let ver_json: Option<Value> = serde_json::from_str(&ver.stdout).ok();

    if ver.stopped == Some("over_budget") {
        return Ok(RouteOutcome::Unfinished {
            reason: format!(
                "exceeded the {MEMORY_BUDGET_KIB} KiB memory ceiling; list it in RESOURCE_SKIPS"
            ),
        });
    }

    let ver_ok = ver.status == Some(0)
        && ver_json
            .as_ref()
            .and_then(|v| v.get("status"))
            .and_then(Value::as_str)
            == Some("verified")
        && ver_json
            .as_ref()
            .and_then(|v| v.get("verified"))
            .and_then(Value::as_bool)
            == Some(true);

    if ver_ok {
        let ver_json = ver_json.ok_or_else(|| "missing verified JSON".to_string())?;
        require_route_binding(route.id, &comp_json, &ver_json, &map_digest)?;
        if blake3_hex_file(&elf_path)? != elf_digest || blake3_hex_file(&map_path)? != map_digest {
            return Err(format!(
                "inputs changed during {} verification for {rel}",
                route.id.as_str()
            ));
        }
        let axioms = ver_json
            .get("axioms")
            .and_then(Value::as_array)
            .ok_or_else(|| "missing axioms array".to_string())?;
        let mut axiom_names = Vec::with_capacity(axioms.len());
        let mut unpermitted = false;
        for ax in axioms {
            let name = ax.as_str().unwrap_or("");
            axiom_names.push(name);
            if !PERMITTED_AXIOMS.contains(&name) {
                unpermitted = true;
            }
        }
        if unpermitted {
            return Ok(RouteOutcome::Finished {
                entry: LedgerRouteEntry {
                    compile: "ok".to_string(),
                    text_len: Some(text_len),
                    baseline_text_len: Some(baseline_len),
                    verify: Some("rejected".to_string()),
                    error_code: Some("E_COVERAGE_UNPERMITTED_AXIOM".to_string()),
                },
                ms: Some(elapsed_ms),
                detail: Some(axiom_names.join(",")),
            });
        }
        return Ok(RouteOutcome::Finished {
            entry: LedgerRouteEntry {
                compile: "ok".to_string(),
                text_len: Some(text_len),
                baseline_text_len: Some(baseline_len),
                verify: Some("verified".to_string()),
                error_code: None,
            },
            ms: Some(elapsed_ms),
            detail: None,
        });
    }

    let detail = ver_json
        .as_ref()
        .and_then(|v| v.get("error"))
        .and_then(Value::as_str)
        .map(first_line_200)
        .unwrap_or_else(|| first_line_200(&ver.stderr));
    let Some(error_code) =
        classify_rejected_verdict(ver.status, ver.stopped, ver_json.as_ref(), &detail)
    else {
        return Ok(RouteOutcome::Unfinished {
            reason: if detail.is_empty() {
                "no receipt".to_string()
            } else {
                detail
            },
        });
    };

    Ok(RouteOutcome::Finished {
        entry: LedgerRouteEntry {
            compile: "ok".to_string(),
            text_len: Some(text_len),
            baseline_text_len: Some(baseline_len),
            verify: Some("rejected".to_string()),
            error_code: Some(error_code),
        },
        ms: Some(elapsed_ms),
        detail: if detail.is_empty() { None } else { Some(detail) },
    })
}

/// Execute `noble-ci-gates route-coverage`.
pub fn run_route_coverage_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    if cli_has_flag(args, "--state") {
        return Err("--state removed: a saved verdict is not a fresh route check".to_string());
    }
    let check = cli_has_flag(args, "--check");
    let only = cli_arg_val(args, "--only");
    let lean_bin = cli_arg_val(args, "--lean-bin").map(PathBuf::from);
    let olean_dir = cli_arg_val(args, "--olean-dir").map(PathBuf::from);
    let timeout_ms = match cli_arg_val(args, "--timeout-ms") {
        Some(raw) => raw
            .parse::<u64>()
            .map_err(|_| format!("invalid --timeout-ms value `{raw}`"))?,
        None => DEFAULT_TIMEOUT_MS,
    };

    let (Some(lean_bin), Some(olean_dir)) = (lean_bin, olean_dir) else {
        return Err("--lean-bin <lean> and --olean-dir <cache dir> are required".to_string());
    };
    if !lean_bin.is_file() {
        return Err(format!("missing binary {}", lean_bin.display()));
    }
    if only.is_some() && check {
        return Err(
            "--only cannot be combined with --check (the ledger covers every kernel)".to_string(),
        );
    }

    let noble_lower = resolve_noble_binary(
        cli_arg_val(args, "--noble-lower").map(PathBuf::from),
        repo_root,
        "noble-lower",
    )?;
    let noble_pcc_legacy = resolve_noble_binary(
        cli_arg_val(args, "--noble-pcc-legacy").map(PathBuf::from),
        repo_root,
        "noble-pcc-legacy",
    )?;

    let lean_ver_out = Command::new(&lean_bin)
        .arg("--version")
        .output()
        .map_err(|e| format!("failed running {} --version: {e}", lean_bin.display()))?;
    let lean_ver = String::from_utf8_lossy(&lean_ver_out.stdout);
    if !lean_ver.contains(&format!("version {REQUIRED_LEAN_VERSION},")) {
        return Err(format!(
            "--lean-bin must be Lean {REQUIRED_LEAN_VERSION}; got: {}",
            first_line_200(&lean_ver)
        ));
    }

    let proofs_dir = repo_root
        .join("verification")
        .join("gpu-lower")
        .join("proofs");
    let kernels_dir = repo_root.join("kernels");
    let ledger_path = repo_root
        .join("verification")
        .join("pcc-route-coverage.json");

    let mut closures: HashMap<&'static str, Vec<String>> = HashMap::new();
    for route in ROUTES {
        closures.insert(route.id.as_str(), closure_of(&proofs_dir, route.closure_root)?);
    }
    let all_modules = closure_of(&proofs_dir, "X86_64RegAllocLinkedSem")?;
    for mods in closures.values() {
        for m in mods {
            if !all_modules.contains(m) {
                return Err(format!("module {m} is outside the linked closure"));
            }
        }
    }

    eprintln!(
        "[pcc-route-coverage] base closure: {} Lean modules",
        all_modules.len()
    );
    ensure_base_oleans(&lean_bin, &proofs_dir, &olean_dir, &all_modules)?;

    let mut pins: HashMap<String, String> = HashMap::new();
    for m in &all_modules {
        let digest = blake3_hex_file(&olean_dir.join(format!("{m}.olean")))?;
        pins.insert(m.clone(), digest);
    }

    let tmp_dir = create_private_temp_dir("pcc-route-coverage")?;

    let all_kernels = list_nssa_files(&kernels_dir)?;
    let selected: Vec<PathBuf> = all_kernels
        .into_iter()
        .filter(|p| match &only {
            Some(sub) => p.to_string_lossy().contains(sub.as_str()),
            None => true,
        })
        .collect();
    if selected.is_empty() {
        remove_dir_all_checked(&tmp_dir)?;
        return Err("no kernels selected".to_string());
    }

    let mut unfinished = Vec::new();
    let mut ledger_kernels: BTreeMap<String, KernelRoutesDoc> = BTreeMap::new();
    let mut leaf_summary = RouteSummaryCounts::default();
    let mut linked_summary = RouteSummaryCounts::default();
    let mut proven_by_some_route = 0usize;

    for kernel_path in &selected {
        let rel = rel_slash_path(repo_root, kernel_path)?;
        let mut leaf_entry: Option<LedgerRouteEntry> = None;
        let mut linked_entry: Option<LedgerRouteEntry> = None;
        let mut proven = false;

        for route in ROUTES {
            let route_mods = closures
                .get(route.id.as_str())
                .ok_or_else(|| "missing route closure".to_string())?;
            let pins_csv = route_mods
                .iter()
                .map(|m| {
                    let h = pins.get(m).map(String::as_str).unwrap_or("");
                    format!("{m}={h}")
                })
                .collect::<Vec<_>>()
                .join(",");

            let run_ctx = RouteRunCtx {
                tmp_dir: &tmp_dir,
                noble_lower: &noble_lower,
                noble_pcc_legacy: &noble_pcc_legacy,
                proofs_dir: &proofs_dir,
                lean_bin: &lean_bin,
                olean_dir: &olean_dir,
                timeout_ms,
            };
            match run_route_for_kernel(route, kernel_path, &rel, &pins_csv, &run_ctx)? {
                RouteOutcome::Unfinished { reason } => {
                    unfinished.push(format!("{rel} [{}]: {reason}", route.id.as_str()));
                    eprintln!("  {rel} [{}] DID NOT FINISH — {reason}", route.id.as_str());
                }
                RouteOutcome::Finished { entry, ms, detail } => {
                    let counts = match route.id {
                        CoverageRouteId::RegallocLeaf => &mut leaf_summary,
                        CoverageRouteId::RegallocLinked => &mut linked_summary,
                    };
                    let bucket = if entry.compile != "ok" {
                        counts.not_compiled += 1;
                        "not_compiled"
                    } else {
                        match entry.verify.as_deref() {
                            Some("verified") => {
                                counts.verified += 1;
                                proven = true;
                                "verified"
                            }
                            Some("skipped") => {
                                counts.skipped += 1;
                                "skipped"
                            }
                            _ => {
                                counts.rejected += 1;
                                "rejected"
                            }
                        }
                    };
                    let tag = if bucket == "verified" {
                        "verified".to_string()
                    } else {
                        entry
                            .error_code
                            .clone()
                            .unwrap_or_else(|| entry.compile.clone())
                    };
                    let ms_str = ms
                        .map(|m| format!(" ({:.1}s)", (m as f64) / 1000.0))
                        .unwrap_or_default();
                    let detail_str = detail
                        .as_deref()
                        .filter(|d| !d.is_empty())
                        .map(|d| format!(" — {d}"))
                        .unwrap_or_default();
                    eprintln!("  {rel} [{}] {tag}{ms_str}{detail_str}", route.id.as_str());

                    match route.id {
                        CoverageRouteId::RegallocLeaf => leaf_entry = Some(entry),
                        CoverageRouteId::RegallocLinked => linked_entry = Some(entry),
                    }
                }
            }
        }
        if proven {
            proven_by_some_route += 1;
        }
        ledger_kernels.insert(
            rel,
            KernelRoutesDoc {
                regalloc_leaf: leaf_entry,
                regalloc_linked: linked_entry,
            },
        );
    }

    remove_dir_all_checked(&tmp_dir)?;

    if !unfinished.is_empty() {
        return Err(format!(
            "{} run(s) did not finish, so no ledger was produced:\n  {}\nA run that hit the memory ceiling belongs in RESOURCE_SKIPS; for a timeout, raise --timeout-ms.",
            unfinished.len(),
            unfinished.join("\n  ")
        ));
    }

    let summary_routes = RoutesSummaryDoc {
        regalloc_leaf: leaf_summary,
        regalloc_linked: linked_summary,
    };
    let summary_json = serde_json::to_string(&summary_routes).unwrap_or_default();

    let ledger = CoverageLedgerDoc {
        schema: LEDGER_SCHEMA,
        trust_model: "unpinned-dev",
        lean_version: REQUIRED_LEAN_VERSION,
        resource_skips: ResourceSkipsDoc {
            regalloc_leaf: RESOURCE_SKIPS_LEAF.to_vec(),
            regalloc_linked: RESOURCE_SKIPS_LINKED.to_vec(),
        },
        note: "Diagnostic coverage of the zero-bespoke-Lean regalloc proof routes; not a release-custody replay.",
        summary: CoverageSummaryDoc {
            kernels: selected.len(),
            proven_by_some_route,
            routes: summary_routes,
        },
        kernels: ledger_kernels,
    };

    let rendered = format!(
        "{}\n",
        serde_json::to_string_pretty(&ledger)
            .map_err(|e| format!("failed serializing ledger: {e}"))?
    );
    eprintln!(
        "[pcc-route-coverage] {proven_by_some_route}/{} kernels proven by some route: {summary_json}",
        selected.len()
    );

    if only.is_some() {
        print!("{rendered}");
    } else if check {
        let committed = fs::read_to_string(&ledger_path).unwrap_or_default();
        if committed != rendered {
            if let Ok(committed_val) = serde_json::from_str::<Value>(&committed) {
                let want_kernels = committed_val.get("kernels").and_then(Value::as_object);
                for (k, routes) in &ledger.kernels {
                    let actual_val = serde_json::to_value(routes).unwrap_or(Value::Null);
                    let want_val = want_kernels
                        .and_then(|m| m.get(k))
                        .cloned()
                        .unwrap_or(Value::Null);
                    if want_val != actual_val {
                        eprintln!("  DRIFT {k}: committed {want_val} != actual {actual_val}");
                    }
                }
            }
            return Err(format!(
                "{} is stale; regenerate with `noble-ci-gates route-coverage` and commit the diff",
                rel_slash_path(repo_root, &ledger_path)?
            ));
        }
        eprintln!("[pcc-route-coverage] committed ledger matches");
    } else {
        fs::write(&ledger_path, &rendered)
            .map_err(|e| format!("failed writing {}: {e}", ledger_path.display()))?;
        eprintln!(
            "[pcc-route-coverage] wrote {}",
            rel_slash_path(repo_root, &ledger_path)?
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_comment_stripper_handles_line_and_block_comments() {
        let src = "/- import Fake1 -/\n-- import Fake2\nimport NobleBaseDefs\n  import X86_64MemSem -- trailing\n";
        let cleaned = strip_lean_comments(src);
        assert!(!cleaned.contains("Fake1"));
        assert!(!cleaned.contains("Fake2"));
        assert!(cleaned.contains("import NobleBaseDefs"));
        assert!(cleaned.contains("import X86_64MemSem"));
    }

    #[test]
    fn error_code_extraction_and_verdict_classification_fail_closed() {
        // `code: null` must fall through cleanly to `error_code`
        let null_code = serde_json::json!({
            "code": null,
            "error_code": "E_PCC_REGALLOC_ALLOC_MAP_INVALID"
        });
        assert_eq!(
            extract_nonempty_error_code(&null_code).as_deref(),
            Some("E_PCC_REGALLOC_ALLOC_MAP_INVALID")
        );

        // Empty or whitespace-only error_code MUST be rejected (never accepted as a verdict)
        let empty_err = serde_json::json!({ "error_code": "   " });
        assert_eq!(extract_nonempty_error_code(&empty_err), None);
        assert_eq!(
            classify_rejected_verdict(Some(1), None, Some(&empty_err), ""),
            None
        );

        // Signal-killed (`exit_code: None`) MUST be treated as unfinished even if JSON has error_code
        assert_eq!(
            classify_rejected_verdict(None, None, Some(&null_code), ""),
            None
        );

        // Definite non-zero exit with non-empty error_code produces the rejection verdict
        assert_eq!(
            classify_rejected_verdict(Some(1), None, Some(&null_code), "bad alloc map").as_deref(),
            Some("E_PCC_REGALLOC_ALLOC_MAP_INVALID")
        );
    }
}
