use super::{
    custody::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS},
    dn,
    option_b_sandbox::create_private_subdir,
    RRes,
};
use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
    classify_con_ron_exit_code, CoreConRonExitKind as K,
};
use std::{
    fs,
    io::Read,
    path::Path,
    process::{Child, Command, ExitStatus, Stdio},
    thread::{self, JoinHandle},
    time::Duration,
};
type S = String;
type SS = &'static str;
type U = usize;
type PipeJh = JoinHandle<Result<(Vec<u8>, bool), std::io::Error>>;
pub(super) const MAX_RELEASE_DIAG_OUTPUT_BYTES: U = 16 << 20;
const E_IO: SS = "E_RELEASE_SUBPROCESS_IO";
const E_TR: SS = "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED";
const E_CF: SS = "E_RELEASE_CON_RON_FAILED";
#[derive(Debug)]
pub(super) struct SubprocessOutcome {
    pub(super) success: bool,
    pub(super) exit_code: Option<i32>,
    pub(super) stdout: S,
    pub(super) stderr: S,
}
pub(super) fn spawn_bounded_reader<R: Read + Send + 'static>(r: R, max: U) -> PipeJh {
    thread::spawn(move || {
        let mut o = vec![];
        r.take((max as u64).saturating_add(1)).read_to_end(&mut o)?;
        let tr = o.len() > max;
        if tr {
            o.truncate(max);
        }
        Ok((o, tr))
    })
}
pub(super) fn wait_child_bounded(
    ch: &mut Child,
    el: &mut u64,
    lim: u64,
    to_c: SS,
    w_c: SS,
    lbl: &str,
    abort: impl FnOnce(),
) -> RRes<ExitStatus> {
    loop {
        let err = match ch.try_wait() {
            Ok(Some(st)) => return Ok(st),
            Ok(None) if *el < lim => {
                thread::sleep(Duration::from_millis(10));
                *el = (*el).saturating_add(10);
                continue;
            }
            Ok(None) => dn(to_c, format!("{lbl} timeout {lim}ms")),
            Err(e) => dn(w_c, format!("{lbl}: {e}")),
        };
        let _ = (ch.kill(), ch.wait());
        abort();
        return Err(err);
    }
}
pub(super) fn join_bounded_pipe(
    h: PipeJh,
    io: SS,
    tr_c: SS,
    lbl: &str,
    s: &str,
    max: U,
) -> RRes<Vec<u8>> {
    let (b, tr) = h
        .join()
        .map_err(|_| dn(io, s))?
        .map_err(|e| dn(io, format!("{lbl}: {e}")))?;
    (!tr)
        .then_some(b)
        .ok_or_else(|| dn(tr_c, format!("{lbl} {s} > {max}")))
}
pub(super) fn run_pinned_cmd_bounded(
    mut cmd: Command,
    to_ms: u64,
    lbl: &str,
    mo: U,
    me: U,
) -> RRes<SubprocessOutcome> {
    let mut ch = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| dn(E_IO, format!("{lbl}: {e}")))?;
    let mut oh = Some(spawn_bounded_reader(
        ch.stdout.take().ok_or_else(|| dn(E_IO, "o"))?,
        mo,
    ));
    let mut eh = Some(spawn_bounded_reader(
        ch.stderr.take().ok_or_else(|| dn(E_IO, "e"))?,
        me,
    ));
    let mut el = 0u64;
    let st = wait_child_bounded(
        &mut ch,
        &mut el,
        to_ms.max(1),
        "E_RELEASE_SUBPROCESS_TIMEOUT",
        E_IO,
        lbl,
        || {
            let _ = (
                oh.take().map(JoinHandle::join),
                eh.take().map(JoinHandle::join),
            );
        },
    )?;
    let jp = |h: &mut Option<PipeJh>, s, m| {
        join_bounded_pipe(h.take().ok_or_else(|| dn(E_IO, s))?, E_IO, E_TR, lbl, s, m)
    };
    let (ob, eb) = (jp(&mut oh, "o", mo)?, jp(&mut eh, "e", me)?);
    Ok(SubprocessOutcome {
        success: st.success(),
        exit_code: st.code(),
        stdout: S::from_utf8(ob).map_err(|e| dn(E_IO, e.to_string()))?,
        stderr: S::from_utf8_lossy(&eb).into_owned(),
    })
}
pub(super) fn run_scrubbed_tool(
    par: &Path,
    sub: &str,
    mut cmd: Command,
    tc: &PinnedToolchain,
    lps: &[&Path],
    to_ms: u64,
    lbl: &str,
) -> RRes<SubprocessOutcome> {
    let r = create_private_subdir(par, sub, 0o700)?;
    let [c, h, t] = ["cwd", "home", "tmp"].map(|s| create_private_subdir(&r, s, 0o700));
    crate::pcc_elf::apply_scrubbed_lean_env_with_paths(&mut cmd, tc.lean_bin(), &c?, &h?, &t?, lps);
    let m = MAX_RELEASE_DIAG_OUTPUT_BYTES;
    run_pinned_cmd_bounded(cmd, to_ms, lbl, m, m)
}
pub(super) fn parse_nanoda_checked_count(out: &str) -> Option<U> {
    out.lines().find_map(|l| {
        l.trim()
            .strip_prefix("Checked ")?
            .strip_suffix(" declarations with no errors")?
            .trim()
            .parse::<U>()
            .ok()
            .filter(|&n| n > 0)
    })
}
pub(super) fn classify_con_ron_outcome(o: &SubprocessOutcome, m: &str) -> RRes<U> {
    let (has, code) = o.exit_code.map_or((false, -1), |c| (true, c));
    let deny = match classify_con_ron_exit_code(o.success, has, code) {
        K::Accepted => {
            let ls: Vec<_> = o.stdout.lines().collect();
            return (o.stderr.is_empty() && ls.len() == 1)
                .then(|| {
                    ls[0]
                        .strip_prefix("con-ron: accepted ")?
                        .strip_suffix(" declarations (--verified)")
                })
                .flatten()
                .filter(|n| {
                    !n.is_empty() && !n.starts_with('0') && n.bytes().all(|b| b.is_ascii_digit())
                })
                .and_then(|n| n.parse::<U>().ok())
                .filter(|&c| c > 0)
                .ok_or_else(|| dn(E_CF, &o.stdout));
        }
        K::Rejected => "E_RELEASE_CON_RON_REJECTED",
        K::Declined => "E_RELEASE_CON_RON_DECLINED",
        K::Failed => E_CF,
    };
    Err(dn(
        deny,
        format!("{m} ({:?}): {} {}", o.exit_code, o.stdout, o.stderr),
    ))
}
pub(super) fn write_nanoda_8mb_config(cfg_p: &Path, exp_p: &Path, ec: SS) -> RRes<()> {
    let cfg = serde_json::json!({
        "export_file_path": exp_p.display().to_string(),
        "use_stdin": false, "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": RELEASE_PERMITTED_AXIOMS,
        "unpermitted_axiom_hard_error": true, "unsafe_permit_all_axioms": false,
        "nat_extension": true, "string_extension": true,
        "print_success_message": true, "pp_to_stdout": true,
    });
    let b = serde_json::to_vec_pretty(&cfg).map_err(|e| dn(ec, e.to_string()))?;
    fs::write(cfg_p, b).map_err(|e| dn(ec, e.to_string()))?;
    crate::pcc_elf::set_mode_checked(cfg_p, 0o400)
        .map_err(|e| dn("E_RELEASE_SNAPSHOT_IO", e.message))
}
