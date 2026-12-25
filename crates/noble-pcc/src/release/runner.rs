use super::{
    custody::{
        PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
    },
    dn,
    option_b_sandbox::create_private_subdir,
};
use std::{
    fs,
    io::Read,
    path::Path,
    process::{Child, Command, ExitStatus, Stdio},
    thread,
    time::Duration,
};
pub(super) const MAX_RELEASE_DIAG_OUTPUT_BYTES: usize = 16 << 20;
#[derive(Debug)]
pub(super) struct SubprocessOutcome {
    pub(super) success: bool,
    pub(super) exit_code: Option<i32>,
    pub(super) stdout: String,
    pub(super) stderr: String,
}
pub(super) fn spawn_bounded_reader<R: Read + Send + 'static>(
    reader: R,
    max: usize,
) -> thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>> {
    thread::spawn(move || {
        let mut out = Vec::new();
        reader
            .take((max as u64).saturating_add(1))
            .read_to_end(&mut out)?;
        let trunc = out.len() > max;
        if trunc {
            out.truncate(max);
        }
        Ok((out, trunc))
    })
}
pub(super) fn wait_child_bounded(
    child: &mut Child,
    elapsed_ms: &mut u64,
    limit_ms: u64,
    to_code: &'static str,
    wait_code: &'static str,
    lbl: &str,
    on_abort: impl FnOnce(),
) -> Result<ExitStatus, ReleaseDenial> {
    loop {
        let err = match child.try_wait() {
            Ok(Some(st)) => return Ok(st),
            Ok(None) if *elapsed_ms < limit_ms => {
                thread::sleep(Duration::from_millis(10));
                *elapsed_ms = (*elapsed_ms).saturating_add(10);
                continue;
            }
            Ok(None) => dn(to_code, format!("{lbl} exceeded timeout of {limit_ms} ms")),
            Err(e) => dn(wait_code, format!("failed waiting on {lbl}: {e}")),
        };
        let _ = (child.kill(), child.wait());
        on_abort();
        return Err(err);
    }
}
pub(super) fn join_bounded_pipe(
    h: thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>>,
    io: &'static str,
    trunc_c: &'static str,
    lbl: &str,
    stream: &str,
    max: usize,
) -> Result<Vec<u8>, ReleaseDenial> {
    let (bytes, trunc) = h
        .join()
        .map_err(|_| dn(io, format!("{stream} reader panicked for `{lbl}`")))?
        .map_err(|e| dn(io, format!("read {stream} from `{lbl}`: {e}")))?;
    (!trunc)
        .then_some(bytes)
        .ok_or_else(|| dn(trunc_c, format!("`{lbl}` {stream} exceeded {max} bytes")))
}
pub(super) fn run_pinned_cmd_bounded(
    mut cmd: Command,
    timeout_ms: u64,
    lbl: &str,
    max_out: usize,
    max_err: usize,
) -> Result<SubprocessOutcome, ReleaseDenial> {
    let (io_c, tr_c, mut child) = (
        "E_RELEASE_SUBPROCESS_IO",
        "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED",
        cmd.stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| dn("E_RELEASE_SUBPROCESS_IO", format!("spawn `{lbl}`: {e}")))?,
    );
    let (mut oh, mut eh, mut elapsed) = (
        Some(spawn_bounded_reader(
            child.stdout.take().ok_or_else(|| dn(io_c, "stdout"))?,
            max_out,
        )),
        Some(spawn_bounded_reader(
            child.stderr.take().ok_or_else(|| dn(io_c, "stderr"))?,
            max_err,
        )),
        0u64,
    );
    let st = wait_child_bounded(
        &mut child,
        &mut elapsed,
        timeout_ms.max(1),
        "E_RELEASE_SUBPROCESS_TIMEOUT",
        io_c,
        &format!("pinned `{lbl}`"),
        || {
            for h in [oh.take(), eh.take()].into_iter().flatten() {
                let _ = h.join();
            }
        },
    )?;
    let (out_b, err_b) = (
        join_bounded_pipe(
            oh.take().ok_or_else(|| dn(io_c, "stdout"))?,
            io_c,
            tr_c,
            lbl,
            "stdout",
            max_out,
        )?,
        join_bounded_pipe(
            eh.take().ok_or_else(|| dn(io_c, "stderr"))?,
            io_c,
            tr_c,
            lbl,
            "stderr",
            max_err,
        )?,
    );
    Ok(SubprocessOutcome {
        success: st.success(),
        exit_code: st.code(),
        stdout: String::from_utf8(out_b)
            .map_err(|e| dn(io_c, format!("`{lbl}` non-UTF-8 stdout: {e}")))?,
        stderr: String::from_utf8_lossy(&err_b).into_owned(),
    })
}
pub(super) fn run_scrubbed_tool(
    parent: &Path,
    sub: &str,
    mut cmd: Command,
    tc: &PinnedToolchain,
    lean_paths: &[&Path],
    timeout_ms: u64,
    lbl: &str,
) -> Result<SubprocessOutcome, ReleaseDenial> {
    let root = create_private_subdir(parent, sub, 0o700)?;
    let [cwd, home, tmp] = ["cwd", "home", "tmp"].map(|s| create_private_subdir(&root, s, 0o700));
    crate::pcc_elf::apply_scrubbed_lean_env_with_paths(
        &mut cmd,
        tc.lean_bin(),
        &cwd?,
        &home?,
        &tmp?,
        lean_paths,
    );
    run_pinned_cmd_bounded(
        cmd,
        timeout_ms,
        lbl,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )
}
pub(super) fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    stdout.lines().find_map(|l| {
        l.trim()
            .strip_prefix("Checked ")?
            .strip_suffix(" declarations with no errors")?
            .trim()
            .parse::<usize>()
            .ok()
            .filter(|&n| n > 0)
    })
}
pub(super) fn classify_con_ron_outcome(
    out: &SubprocessOutcome,
    mod_name: &str,
) -> Result<usize, ReleaseDenial> {
    use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
        classify_con_ron_exit_code, CoreConRonExitKind as K,
    };
    let (has, code) = out.exit_code.map_or((false, -1), |c| (true, c));
    let deny = match classify_con_ron_exit_code(out.success, has, code) {
        K::Accepted => {
            let ls: Vec<_> = out.stdout.lines().collect();
            return (out.stderr.is_empty() && ls.len() == 1)
                .then(|| {
                    ls[0]
                        .strip_prefix("con-ron: accepted ")
                        .and_then(|r| r.strip_suffix(" declarations (--verified)"))
                })
                .flatten()
                .filter(|n| {
                    !n.is_empty() && !n.starts_with('0') && n.bytes().all(|b| b.is_ascii_digit())
                })
                .and_then(|n| n.parse::<usize>().ok())
                .filter(|&c| c > 0)
                .ok_or_else(|| {
                    dn(
                        "E_RELEASE_CON_RON_FAILED",
                        format!(
                            "con-ron invalid verdict: `{}` / `{}`",
                            out.stdout, out.stderr
                        ),
                    )
                });
        }
        K::Rejected => "E_RELEASE_CON_RON_REJECTED",
        K::Declined => "E_RELEASE_CON_RON_DECLINED",
        K::Failed => "E_RELEASE_CON_RON_FAILED",
    };
    Err(dn(
        deny,
        format!(
            "con-ron failed `{mod_name}` (exit {:?}): {}\n{}",
            out.exit_code, out.stdout, out.stderr
        ),
    ))
}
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
        "pp_to_stdout": true,
    });
    fs::write(
        cfg_path,
        serde_json::to_vec_pretty(&cfg)
            .map_err(|e| dn(err_code, format!("serialize nanoda config: {e}")))?,
    )
    .map_err(|e| {
        dn(
            err_code,
            format!("write nanoda config `{}`: {e}", cfg_path.display()),
        )
    })?;
    crate::pcc_elf::set_mode_checked(cfg_path, 0o400)
        .map_err(|e| dn("E_RELEASE_SNAPSHOT_IO", e.message))
}
