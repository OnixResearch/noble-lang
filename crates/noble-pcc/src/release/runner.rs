#![forbid(unsafe_code)]
//! Private Option-B Kernel Subprocess & Strict Verdict Helpers (`crates/noble-pcc/src/release/runner.rs`).
//! Strictly private (`mod runner;` in `release/mod.rs` — NEVER `pub`!).

use std::fs;
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::thread;
use std::time::Duration;

use super::custody::{ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS};

/// Maximum captured stdout/stderr bytes for diagnostic subprocesses (16 MiB; fail-closed).
pub(super) const MAX_RELEASE_DIAG_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug)]
pub(super) struct SubprocessOutcome {
    pub(super) success: bool,
    pub(super) exit_code: Option<i32>,
    pub(super) stdout: String,
    pub(super) stderr: String,
}

pub(super) fn spawn_bounded_reader<R: Read + Send + 'static>(
    reader: R,
    max_bytes: usize,
) -> thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>> {
    thread::spawn(move || {
        let mut out = Vec::new();
        reader.take((max_bytes as u64).saturating_add(1)).read_to_end(&mut out)?;
        if out.len() > max_bytes { out.truncate(max_bytes); Ok((out, true)) } else { Ok((out, false)) }
    })
}

pub(super) fn wait_child_bounded(
    child: &mut Child,
    elapsed_ms: &mut u64,
    timeout_limit_ms: u64,
    timeout_code: &'static str,
    wait_err_code: &'static str,
    label: &str,
    on_abort: impl FnOnce(),
) -> Result<ExitStatus, ReleaseDenial> {
    const POLL_MS: u64 = 10;
    loop {
        match child.try_wait() {
            Ok(Some(st)) => return Ok(st),
            Ok(None) => {
                if *elapsed_ms >= timeout_limit_ms {
                    let _ = child.kill().is_err();
                    let _ = child.wait().is_err();
                    on_abort();
                    return Err(ReleaseDenial::new(timeout_code, format!("{label} exceeded timeout of {timeout_limit_ms} ms")));
                }
                thread::sleep(Duration::from_millis(POLL_MS));
                *elapsed_ms = (*elapsed_ms).saturating_add(POLL_MS);
            }
            Err(e) => {
                let _ = child.kill().is_err();
                let _ = child.wait().is_err();
                on_abort();
                return Err(ReleaseDenial::new(wait_err_code, format!("failed waiting on {label}: {e}")));
            }
        }
    }
}

pub(super) fn join_bounded_pipe(
    handle: thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>>,
    io_code: &'static str,
    trunc_code: &'static str,
    label: &str,
    stream: &str,
    max_bytes: usize,
) -> Result<Vec<u8>, ReleaseDenial> {
    let (bytes, truncated) = handle.join()
        .map_err(|_| ReleaseDenial::new(io_code, format!("{stream} reader panicked for `{label}`")))?
        .map_err(|e| ReleaseDenial::new(io_code, format!("failed reading {stream} from `{label}`: {e}")))?;
    if truncated {
        return Err(ReleaseDenial::new(trunc_code, format!("`{label}` {stream} exceeded strict bound of {max_bytes} bytes (fail-closed)")));
    }
    Ok(bytes)
}

pub(super) fn run_pinned_cmd_bounded(
    mut cmd: Command, timeout_ms: u64, label: &str, max_stdout_bytes: usize, max_stderr_bytes: usize,
) -> Result<SubprocessOutcome, ReleaseDenial> {
    let io_err = |msg: String| ReleaseDenial::new("E_RELEASE_SUBPROCESS_IO", msg);
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| io_err(format!("failed spawning pinned `{label}`: {e}")))?;
    let stdout_pipe = child.stdout.take().ok_or_else(|| io_err(format!("missing stdout pipe for `{label}`")))?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| io_err(format!("missing stderr pipe for `{label}`")))?;
    let mut stdout_h = Some(spawn_bounded_reader(stdout_pipe, max_stdout_bytes));
    let mut stderr_h = Some(spawn_bounded_reader(stderr_pipe, max_stderr_bytes));
    let mut elapsed_ms = 0u64;
    let status = wait_child_bounded(
        &mut child, &mut elapsed_ms, timeout_ms.max(1),
        "E_RELEASE_SUBPROCESS_TIMEOUT", "E_RELEASE_SUBPROCESS_IO", &format!("pinned `{label}`"),
        || {
            if let Some(h) = stdout_h.take() { let _ = h.join().is_err(); }
            if let Some(h) = stderr_h.take() { let _ = h.join().is_err(); }
        },
    )?;
    let stdout_bytes = join_bounded_pipe(
        stdout_h.take().ok_or_else(|| io_err("stdout handle consumed".into()))?,
        "E_RELEASE_SUBPROCESS_IO", "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED", label, "stdout", max_stdout_bytes,
    )?;
    let stderr_bytes = join_bounded_pipe(
        stderr_h.take().ok_or_else(|| io_err("stderr handle consumed".into()))?,
        "E_RELEASE_SUBPROCESS_IO", "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED", label, "stderr", max_stderr_bytes,
    )?;
    let stdout = String::from_utf8(stdout_bytes).map_err(|e| io_err(format!("pinned `{label}` non-UTF-8 stdout: {e}")))?;
    Ok(SubprocessOutcome { success: status.success(), exit_code: status.code(), stdout, stderr: String::from_utf8_lossy(&stderr_bytes).into_owned() })
}

#[cfg(unix)]
fn set_mode_release(path: &Path, mode: u32) -> Result<(), ReleaseDenial> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode))
        .map_err(|e| ReleaseDenial::new("E_RELEASE_SNAPSHOT_IO", format!("chmod 0o{mode:o} `{}`: {e}", path.display())))
}
#[cfg(not(unix))]
fn set_mode_release(_path: &Path, _mode: u32) -> Result<(), ReleaseDenial> { Ok(()) }

pub(super) fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    stdout.lines().find_map(|line| {
        let rest = line.trim().strip_prefix("Checked ")?.strip_suffix(" declarations with no errors")?;
        rest.trim().parse::<usize>().ok().filter(|&n| n > 0)
    })
}

pub(super) fn parse_con_ron_verified_count(stdout: &str, stderr: &str) -> Result<usize, ReleaseDenial> {
    let fail = |msg: String| ReleaseDenial::new("E_RELEASE_CON_RON_FAILED", msg);
    if !stderr.is_empty() { return Err(fail(format!("con-ron --verified non-empty stderr: {stderr:?}"))); }
    let lines: Vec<&str> = stdout.lines().collect();
    if lines.len() != 1 { return Err(fail(format!("con-ron --verified expected 1 verdict line, got {}", lines.len()))); }
    let line = lines[0];
    let num_str = line.strip_prefix("con-ron: accepted ").and_then(|r| r.strip_suffix(" declarations (--verified)"))
        .ok_or_else(|| fail(format!("con-ron --verified malformed verdict line: `{line}`")))?;
    if num_str.is_empty() || !num_str.bytes().all(|b| b.is_ascii_digit()) || num_str.starts_with('0') {
        return Err(fail(format!("con-ron --verified invalid verdict count `{num_str}`")));
    }
    let count = num_str.parse::<usize>().map_err(|e| fail(format!("con-ron count parse: {e}")))?;
    if count == 0 { return Err(fail("con-ron --verified accepted 0 declarations".into())); }
    Ok(count)
}

pub(super) fn classify_con_ron_outcome(out: &SubprocessOutcome, mod_name: &str) -> Result<usize, ReleaseDenial> {
    use noble_pcc_elf_core::tcb_parsers::release_checker_core::{classify_con_ron_exit_code, CoreConRonExitKind};
    let (has_code, code) = match out.exit_code { Some(c) => (true, c), None => (false, -1) };
    match classify_con_ron_exit_code(out.success, has_code, code) {
        CoreConRonExitKind::Accepted => parse_con_ron_verified_count(&out.stdout, &out.stderr),
        CoreConRonExitKind::Rejected => Err(ReleaseDenial::new("E_RELEASE_CON_RON_REJECTED", format!("con-ron rejected `{mod_name}` (exit 1): {}\n{}", out.stdout, out.stderr))),
        CoreConRonExitKind::Declined => Err(ReleaseDenial::new("E_RELEASE_CON_RON_DECLINED", format!("con-ron declined `{mod_name}` (exit 2): {}\n{}", out.stdout, out.stderr))),
        CoreConRonExitKind::Failed => Err(ReleaseDenial::new("E_RELEASE_CON_RON_FAILED", format!("con-ron failed `{mod_name}` (exit {:?}): {}\n{}", out.exit_code, out.stdout, out.stderr))),
    }
}

pub(super) fn write_nanoda_8mb_config(cfg_path: &Path, export_path: &Path, err_code: &'static str) -> Result<(), ReleaseDenial> {
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": RELEASE_PERMITTED_AXIOMS,
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    let bytes = serde_json::to_vec_pretty(&cfg).map_err(|e| ReleaseDenial::new(err_code, format!("serialize nanoda config: {e}")))?;
    fs::write(cfg_path, &bytes).map_err(|e| ReleaseDenial::new(err_code, format!("write nanoda config `{}`: {e}", cfg_path.display())))?;
    set_mode_release(cfg_path, 0o400)
}
