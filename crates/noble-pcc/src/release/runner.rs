#![forbid(unsafe_code)]
//! Private Option-B Kernel Subprocess & Strict Verdict Helpers (`crates/noble-pcc/src/release/runner.rs`).
//!
//! Strictly private (`mod runner;` inside `release/mod.rs` — NEVER `pub`!):
//! - Bounded subprocess capture failing closed on timeout or output truncation.
//! - Immutable `0o400` strict 8 MiB `nanoda_bin` JSON configuration writer.
//! - Exact fail-closed verdict parsers for `nanoda_bin` and `con-ron --verified --jobs=1`.
//!
//! All Option A `.olean` compilation and reflective `ExportDag` checking live in
//! `noble-pcc-legacy::release::runner`.

use std::fs;
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::Path;
use std::process::{Command, Stdio};
use std::thread;
use std::time::Duration;

use super::custody::{ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS};

/// Maximum captured stdout/stderr bytes for diagnostic subprocesses (`nanoda_bin`, `con-ron`,
/// `leanchecker-paranoid`) — 16 MiB. Exceeding this cap fails closed!
pub(super) const MAX_RELEASE_DIAG_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug)]
pub(super) struct SubprocessOutcome {
    pub(super) success: bool,
    pub(super) exit_code: Option<i32>,
    pub(super) stdout: String,
    pub(super) stderr: String,
}

fn spawn_bounded_reader<R: Read + Send + 'static>(
    reader: R,
    max_bytes: usize,
) -> thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>> {
    thread::spawn(move || {
        let mut out = Vec::new();
        let mut limited = reader.take((max_bytes as u64).saturating_add(1));
        limited.read_to_end(&mut out)?;
        if out.len() > max_bytes {
            out.truncate(max_bytes);
            Ok((out, true))
        } else {
            Ok((out, false))
        }
    })
}

pub(super) fn run_pinned_cmd_bounded(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
    max_stdout_bytes: usize,
    max_stderr_bytes: usize,
) -> Result<SubprocessOutcome, ReleaseDenial> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = cmd.spawn().map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_IO",
            format!("failed spawning pinned `{label}`: {e}"),
        )
    })?;

    let stdout_pipe = child.stdout.take().ok_or_else(|| {
        ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_IO",
            format!("missing stdout pipe for `{label}`"),
        )
    })?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| {
        ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_IO",
            format!("missing stderr pipe for `{label}`"),
        )
    })?;

    let stdout_handle = spawn_bounded_reader(stdout_pipe, max_stdout_bytes);
    let stderr_handle = spawn_bounded_reader(stderr_pipe, max_stderr_bytes);

    let poll_ms: u64 = 10;
    let timeout_limit_ms = timeout_ms.max(1);
    let mut elapsed_ms: u64 = 0;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if elapsed_ms >= timeout_limit_ms {
                    let _ = child.kill().is_err();
                    let _ = child.wait().is_err();
                    let _ = stdout_handle.join().is_err();
                    let _ = stderr_handle.join().is_err();
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_SUBPROCESS_TIMEOUT",
                        format!("pinned `{label}` exceeded timeout of {timeout_ms} ms"),
                    ));
                }
                thread::sleep(Duration::from_millis(poll_ms));
                elapsed_ms = elapsed_ms.saturating_add(poll_ms);
            }
            Err(e) => {
                let _ = child.kill().is_err();
                let _ = child.wait().is_err();
                let _ = stdout_handle.join().is_err();
                let _ = stderr_handle.join().is_err();
                return Err(ReleaseDenial::new(
                    "E_RELEASE_SUBPROCESS_IO",
                    format!("failed waiting on pinned `{label}`: {e}"),
                ));
            }
        }
    };
    let (stdout_bytes, stdout_truncated) = stdout_handle
        .join()
        .map_err(|_| {
            ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                format!("stdout reader thread panicked for `{label}`"),
            )
        })?
        .map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                format!("failed reading stdout from `{label}`: {e}"),
            )
        })?;
    let (stderr_bytes, stderr_truncated) = stderr_handle
        .join()
        .map_err(|_| {
            ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                format!("stderr reader thread panicked for `{label}`"),
            )
        })?
        .map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                format!("failed reading stderr from `{label}`: {e}"),
            )
        })?;

    if stdout_truncated {
        return Err(ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED",
            format!(
                "pinned `{label}` stdout exceeded strict bound of {max_stdout_bytes} bytes (fail-closed)"
            ),
        ));
    }
    if stderr_truncated {
        return Err(ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED",
            format!(
                "pinned `{label}` stderr exceeded strict bound of {max_stderr_bytes} bytes (fail-closed)"
            ),
        ));
    }

    let stdout = String::from_utf8(stdout_bytes).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_IO",
            format!("pinned `{label}` emitted non-UTF-8 stdout: {e}"),
        )
    })?;
    let stderr = String::from_utf8_lossy(&stderr_bytes).into_owned();

    Ok(SubprocessOutcome {
        success: status.success(),
        exit_code: status.code(),
        stdout,
        stderr,
    })
}

#[cfg(unix)]
fn set_mode_release(path: &Path, mode: u32) -> Result<(), ReleaseDenial> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed setting mode 0o{mode:o} on `{}`: {e}", path.display()),
        )
    })
}

#[cfg(not(unix))]
fn set_mode_release(_path: &Path, _mode: u32) -> Result<(), ReleaseDenial> {
    Ok(())
}

pub(super) fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

/// Strict single-line verdict parser for `con-ron --verified --jobs=1`.
pub(super) fn parse_con_ron_verified_count(
    stdout: &str,
    stderr: &str,
) -> Result<usize, ReleaseDenial> {
    if !stderr.is_empty() {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!("con-ron --verified emitted non-empty stderr bytes: {:?}", stderr),
        ));
    }
    let lines: Vec<&str> = stdout.lines().collect();
    if lines.len() != 1 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!(
                "con-ron --verified expected exact single verdict line, got {} line(s)",
                lines.len()
            ),
        ));
    }
    let line = lines[0];
    const PREFIX: &str = "con-ron: accepted ";
    const SUFFIX: &str = " declarations (--verified)";
    let Some(rest) = line.strip_prefix(PREFIX) else {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!("con-ron --verified malformed verdict line: `{line}`"),
        ));
    };
    let Some(num_str) = rest.strip_suffix(SUFFIX) else {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!("con-ron --verified verdict missing `(--verified)` suffix: `{line}`"),
        ));
    };
    if num_str.is_empty()
        || !num_str.bytes().all(|b| b.is_ascii_digit())
        || num_str.starts_with('0')
    {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!(
                "con-ron --verified verdict count `{num_str}` is not a strict positive decimal integer"
            ),
        ));
    }
    let count = num_str.parse::<usize>().map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!("con-ron --verified verdict count `{num_str}` failed integer parse: {e}"),
        )
    })?;
    if count == 0 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            "con-ron --verified accepted 0 declarations (fail-closed)",
        ));
    }
    Ok(count)
}

/// Fail-closed exit-code + verdict classifier for `con-ron --verified --jobs=1`.
pub(super) fn classify_con_ron_outcome(
    out: &SubprocessOutcome,
    mod_name: &str,
) -> Result<usize, ReleaseDenial> {
    use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
        classify_con_ron_exit_code, CoreConRonExitKind,
    };
    let (has_code, code) = match out.exit_code {
        Some(c) => (true, c),
        None => (false, -1),
    };
    match classify_con_ron_exit_code(out.success, has_code, code) {
        CoreConRonExitKind::Accepted => parse_con_ron_verified_count(&out.stdout, &out.stderr),
        CoreConRonExitKind::Rejected => Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_REJECTED",
            format!("pinned con-ron --verified rejected `{mod_name}` (exit 1): {}\n{}", out.stdout, out.stderr),
        )),
        CoreConRonExitKind::Declined => Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_DECLINED",
            format!("pinned con-ron --verified declined `{mod_name}` (exit 2): {}\n{}", out.stdout, out.stderr),
        )),
        CoreConRonExitKind::Failed => Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!("pinned con-ron --verified failed for `{mod_name}` (exit {:?}): {}\n{}", out.exit_code, out.stdout, out.stderr),
        )),
    }
}

/// Materialize an immutable `0o400` strict 8 MiB `nanoda_bin` JSON configuration file pointing
/// at `export_path`.
pub(super) fn write_nanoda_8mb_config(
    cfg_path: &Path,
    export_path: &Path,
    err_code: &'static str,
) -> Result<(), ReleaseDenial> {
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
    let cfg_bytes = serde_json::to_vec_pretty(&cfg)
        .map_err(|e| ReleaseDenial::new(err_code, format!("failed serializing nanoda config: {e}")))?;
    fs::write(cfg_path, &cfg_bytes).map_err(|e| {
        ReleaseDenial::new(
            err_code,
            format!("failed writing nanoda config `{}`: {e}", cfg_path.display()),
        )
    })?;
    set_mode_release(cfg_path, 0o400)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn con_ron_rejects_whitespace_only_stderr_fail_closed() {
        let valid_stdout = "con-ron: accepted 42 declarations (--verified)\n";
        assert_eq!(
            parse_con_ron_verified_count(valid_stdout, "").expect("empty stderr accepted"),
            42
        );
        for non_empty_ws in ["\n", " ", "\t", " \n"] {
            let err = parse_con_ron_verified_count(valid_stdout, non_empty_ws)
                .expect_err("whitespace-only stderr MUST fail closed");
            assert_eq!(err.code, "E_RELEASE_CON_RON_FAILED");
        }
    }
}
