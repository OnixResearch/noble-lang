#![forbid(unsafe_code)]
//! Strictly private Option-B kernel subprocess & verdict helpers (`mod runner;` NEVER `pub`).
use std::{fs, io::Read, path::Path, process::{Child, Command, ExitStatus, Stdio}, thread, time::Duration};
use super::custody::{ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS};

pub(super) const MAX_RELEASE_DIAG_OUTPUT_BYTES: usize = 16 << 20;
#[derive(Debug)] pub(super) struct SubprocessOutcome { pub(super) success: bool, pub(super) exit_code: Option<i32>, pub(super) stdout: String, pub(super) stderr: String }

pub(super) fn spawn_bounded_reader<R: Read + Send + 'static>(reader: R, max: usize) -> thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>> {
    thread::spawn(move || { let mut out = Vec::new(); reader.take((max as u64).saturating_add(1)).read_to_end(&mut out)?; let trunc = out.len() > max; if trunc { out.truncate(max); } Ok((out, trunc)) })
}
pub(super) fn wait_child_bounded(child: &mut Child, elapsed_ms: &mut u64, limit_ms: u64, to_code: &'static str, wait_code: &'static str, lbl: &str, on_abort: impl FnOnce()) -> Result<ExitStatus, ReleaseDenial> {
    loop {
        let abort_err = match child.try_wait() {
            Ok(Some(st)) => return Ok(st),
            Ok(None) if *elapsed_ms < limit_ms => { thread::sleep(Duration::from_millis(10)); *elapsed_ms = (*elapsed_ms).saturating_add(10); continue; }
            Ok(None) => ReleaseDenial::new(to_code, format!("{lbl} exceeded timeout of {limit_ms} ms")),
            Err(e) => ReleaseDenial::new(wait_code, format!("failed waiting on {lbl}: {e}")),
        };
        let _ = child.kill().is_err(); let _ = child.wait().is_err(); on_abort(); return Err(abort_err);
    }
}
pub(super) fn join_bounded_pipe(h: thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>>, io: &'static str, trunc_c: &'static str, lbl: &str, stream: &str, max: usize) -> Result<Vec<u8>, ReleaseDenial> {
    let (bytes, trunc) = h.join().map_err(|_| ReleaseDenial::new(io, format!("{stream} reader panicked for `{lbl}`")))?.map_err(|e| ReleaseDenial::new(io, format!("failed reading {stream} from `{lbl}`: {e}")))?;
    if trunc { return Err(ReleaseDenial::new(trunc_c, format!("`{lbl}` {stream} exceeded {max} bytes"))); } Ok(bytes)
}
pub(super) fn run_pinned_cmd_bounded(mut cmd: Command, timeout_ms: u64, lbl: &str, max_out: usize, max_err: usize) -> Result<SubprocessOutcome, ReleaseDenial> {
    let io = |m: String| ReleaseDenial::new("E_RELEASE_SUBPROCESS_IO", m);
    let mut child = cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| io(format!("spawn pinned `{lbl}`: {e}")))?;
    let (mut oh, mut eh, mut elapsed) = (Some(spawn_bounded_reader(child.stdout.take().ok_or_else(|| io(format!("missing stdout `{lbl}`")))?, max_out)), Some(spawn_bounded_reader(child.stderr.take().ok_or_else(|| io(format!("missing stderr `{lbl}`")))?, max_err)), 0u64);
    let st = wait_child_bounded(&mut child, &mut elapsed, timeout_ms.max(1), "E_RELEASE_SUBPROCESS_TIMEOUT", "E_RELEASE_SUBPROCESS_IO", &format!("pinned `{lbl}`"), || { for h in [oh.take(), eh.take()].into_iter().flatten() { let _ = h.join().is_err(); } })?;
    let out_b = join_bounded_pipe(oh.take().ok_or_else(|| io("stdout consumed".into()))?, "E_RELEASE_SUBPROCESS_IO", "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED", lbl, "stdout", max_out)?;
    let err_b = join_bounded_pipe(eh.take().ok_or_else(|| io("stderr consumed".into()))?, "E_RELEASE_SUBPROCESS_IO", "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED", lbl, "stderr", max_err)?;
    Ok(SubprocessOutcome { success: st.success(), exit_code: st.code(), stdout: String::from_utf8(out_b).map_err(|e| io(format!("pinned `{lbl}` non-UTF-8 stdout: {e}")))?, stderr: String::from_utf8_lossy(&err_b).into_owned() })
}
pub(super) fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    stdout.lines().find_map(|l| l.trim().strip_prefix("Checked ")?.strip_suffix(" declarations with no errors")?.trim().parse::<usize>().ok().filter(|&n| n > 0))
}
pub(super) fn parse_con_ron_verified_count(stdout: &str, stderr: &str) -> Result<usize, ReleaseDenial> {
    let fail = |m: String| ReleaseDenial::new("E_RELEASE_CON_RON_FAILED", m);
    if !stderr.is_empty() { return Err(fail(format!("con-ron --verified non-empty stderr: {stderr:?}"))); }
    let lines: Vec<_> = stdout.lines().collect();
    if lines.len() != 1 { return Err(fail(format!("con-ron --verified expected 1 line, got {}", lines.len()))); }
    let num = lines[0].strip_prefix("con-ron: accepted ").and_then(|r| r.strip_suffix(" declarations (--verified)")).ok_or_else(|| fail(format!("con-ron malformed verdict: `{}`", lines[0])))?;
    if num.is_empty() || !num.bytes().all(|b| b.is_ascii_digit()) || num.starts_with('0') { return Err(fail(format!("con-ron invalid verdict count `{num}`"))); }
    num.parse::<usize>().ok().filter(|&c| c > 0).ok_or_else(|| fail("con-ron accepted 0/overflow declarations".into()))
}
pub(super) fn classify_con_ron_outcome(out: &SubprocessOutcome, mod_name: &str) -> Result<usize, ReleaseDenial> {
    use noble_pcc_elf_core::tcb_parsers::release_checker_core::{classify_con_ron_exit_code, CoreConRonExitKind};
    let (has, code) = out.exit_code.map_or((false, -1), |c| (true, c));
    match classify_con_ron_exit_code(out.success, has, code) {
        CoreConRonExitKind::Accepted => parse_con_ron_verified_count(&out.stdout, &out.stderr),
        CoreConRonExitKind::Rejected => Err(ReleaseDenial::new("E_RELEASE_CON_RON_REJECTED", format!("con-ron rejected `{mod_name}` (exit 1): {}\n{}", out.stdout, out.stderr))),
        CoreConRonExitKind::Declined => Err(ReleaseDenial::new("E_RELEASE_CON_RON_DECLINED", format!("con-ron declined `{mod_name}` (exit 2): {}\n{}", out.stdout, out.stderr))),
        CoreConRonExitKind::Failed => Err(ReleaseDenial::new("E_RELEASE_CON_RON_FAILED", format!("con-ron failed `{mod_name}` (exit {:?}): {}\n{}", out.exit_code, out.stdout, out.stderr))),
    }
}
pub(super) fn write_nanoda_8mb_config(cfg_path: &Path, export_path: &Path, err_code: &'static str) -> Result<(), ReleaseDenial> {
    let cfg = serde_json::json!({"export_file_path": export_path.display().to_string(), "use_stdin": false, "num_threads": 1, "stack_size_bytes": RELEASE_NANODA_STACK_BYTES, "permitted_axioms": RELEASE_PERMITTED_AXIOMS, "unpermitted_axiom_hard_error": true, "unsafe_permit_all_axioms": false, "nat_extension": true, "string_extension": true, "print_success_message": true, "pp_to_stdout": true});
    let bytes = serde_json::to_vec_pretty(&cfg).map_err(|e| ReleaseDenial::new(err_code, format!("serialize nanoda config: {e}")))?;
    fs::write(cfg_path, &bytes).map_err(|e| ReleaseDenial::new(err_code, format!("write nanoda config `{}`: {e}", cfg_path.display())))?;
    crate::pcc_elf::set_mode_checked(cfg_path, 0o400).map_err(|e| ReleaseDenial::new("E_RELEASE_SNAPSHOT_IO", e.message))
}
