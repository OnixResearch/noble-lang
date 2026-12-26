use super::{
    custody::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS},
    dn, er, op,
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
ta!(S = String, SS = &'static str, U = usize, PipeJh = JoinHandle<Result<(Vec<u8>, bool), std::io::Error>>);
pub(super) const MAX_DIAG: U = 16 << 20;
cs!(
    E_IO = "E_RELEASE_SUBPROCESS_IO",
    E_TR = "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED",
    E_CF = "E_RELEASE_CON_RON_FAILED"
);
#[derive(Debug)]
pub(super) struct SubprocessOutcome(
    pub(super) bool,
    pub(super) Option<i32>,
    pub(super) S,
    pub(super) S,
);
pub(super) fn join_opt<T>(h: &mut Option<JoinHandle<T>>) {
    if let Some(x) = h.take() {
        let _ = x.join();
    }
}
pub(super) fn spawn_bounded_reader<R: Read + Send + 'static>(r: R, max: U) -> PipeJh {
    thread::spawn(move || {
        let mut o = vec![];
        r.take((max as u64).saturating_add(1)).read_to_end(&mut o)?;
        let tr = o.len() > max;
        o.truncate(max);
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
    let (b, tr) = er(er(h.join().map_err(|_| s), io, lbl)?, io, lbl)?;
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
    let mut ch = er(
        cmd.stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn(),
        E_IO,
        lbl,
    )?;
    let (mut oh, mut eh, mut el) = (
        Some(spawn_bounded_reader(op(ch.stdout.take(), E_IO, "o")?, mo)),
        Some(spawn_bounded_reader(op(ch.stderr.take(), E_IO, "e")?, me)),
        0u64,
    );
    let st = wait_child_bounded(
        &mut ch,
        &mut el,
        to_ms.max(1),
        "E_RELEASE_SUBPROCESS_TIMEOUT",
        E_IO,
        lbl,
        || {
            join_opt(&mut oh);
            join_opt(&mut eh);
        },
    )?;
    let jp = |h: &mut Option<PipeJh>, s, m| {
        join_bounded_pipe(op(h.take(), E_IO, s)?, E_IO, E_TR, lbl, s, m)
    };
    let (ob, eb) = (jp(&mut oh, "o", mo)?, jp(&mut eh, "e", me)?);
    Ok(SubprocessOutcome(
        st.success(),
        st.code(),
        er(S::from_utf8(ob), E_IO, "u")?,
        S::from_utf8_lossy(&eb).into_owned(),
    ))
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
    run_pinned_cmd_bounded(cmd, to_ms, lbl, MAX_DIAG, MAX_DIAG)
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
    let deny = match classify_con_ron_exit_code(o.0, o.1.is_some(), o.1.unwrap_or(-1)) {
        K::Accepted => {
            let ls: Vec<_> = o.2.lines().collect();
            return op(
                (o.3.is_empty() && ls.len() == 1)
                    .then(|| {
                        ls[0]
                            .strip_prefix("con-ron: accepted ")?
                            .strip_suffix(" declarations (--verified)")
                    })
                    .flatten()
                    .filter(|n| noble_verify_core::option_b_dag::is_canonical_decimal_nat(n))
                    .and_then(|n| n.parse::<U>().ok())
                    .filter(|&c| c > 0),
                E_CF,
                &o.2,
            );
        }
        K::Rejected => "E_RELEASE_CON_RON_REJECTED",
        K::Declined => "E_RELEASE_CON_RON_DECLINED",
        K::Failed => E_CF,
    };
    Err(dn(deny, format!("{m} ({:?}): {} {}", o.1, o.2, o.3)))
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
    er(
        fs::write(cfg_p, er(serde_json::to_vec_pretty(&cfg), ec, "j")?),
        ec,
        "w",
    )?;
    crate::pcc_elf::set_mode_checked(cfg_p, 0o400)
        .map_err(|e| dn("E_RELEASE_SNAPSHOT_IO", e.message))
}
