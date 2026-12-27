use super::{
    custody::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS},
    dn,
    option_b_sandbox::create_private_subdir,
    RRes,
};
use alloc::{borrow::ToOwned, string::String, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
    classify_con_ron_exit_code, CoreConRonExitKind as K,
};
use noble_verify_core::{
    option_b_dag::{decode_utf8_string, is_canonical_decimal_nat, utf8_lossy_empty},
    ports::{
        concat_strs, i32_to_decimal_string, HostCmdOutput, HostCmdSpec, HostIoError,
        HostIoErrorKind, HostIoPort, JsonWriter,
    },
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const MAX_DIAG: usize = 16 << 20;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const E_IO: &'static str = "E_RELEASE_SUBPROCESS_IO";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const E_TR: &'static str = "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const E_CF: &'static str = "E_RELEASE_CON_RON_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const E_TO: &'static str = "E_RELEASE_SUBPROCESS_TIMEOUT";

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub(super) struct SubprocessOutcome(
    pub(super) bool,
    pub(super) Option<i32>,
    pub(super) String,
    pub(super) String,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn decode_cmd_result(
    res: &Result<HostCmdOutput, HostIoError>,
    lbl: &str,
) -> RRes<SubprocessOutcome> {
    let out = match res {
        Ok(v) => v,
        Err(e) => {
            let code = match e.kind {
                HostIoErrorKind::Timeout => E_TO,
                HostIoErrorKind::OutputTruncated => E_TR,
                _ => E_IO,
            };
            return Err(dn(code, concat_strs(&[lbl, ": ", e.message.as_str()])));
        }
    };
    let stdout = match decode_utf8_string(out.stdout.as_slice()) {
        Some(s) => s,
        None => return Err(dn(E_IO, "u: non-utf8 stdout".to_owned())),
    };
    let stderr = utf8_lossy_empty(out.stderr.as_slice());
    Ok(SubprocessOutcome(
        out.success,
        out.exit_code,
        stdout,
        stderr,
    ))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn run_pinned_cmd_bounded<P: HostIoPort>(
    io: &P,
    mut cmd: HostCmdSpec,
    to_ms: u64,
    lbl: &str,
    mo: usize,
    me: usize,
) -> RRes<SubprocessOutcome> {
    cmd.timeout_ms = if to_ms == 0 { 1 } else { to_ms };
    cmd.max_stdout_bytes = mo;
    cmd.max_stderr_bytes = me;
    let res = io.run_cmd(&cmd);
    decode_cmd_result(&res, lbl)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn prepare_scrubbed_tool<P: HostIoPort>(
    io: &P,
    par: &str,
    sub: &str,
    mut cmd: HostCmdSpec,
    tc: &PinnedToolchain,
    lps: &[&str],
    to_ms: u64,
) -> RRes<HostCmdSpec> {
    let r = create_private_subdir(io, par, sub, 0o700)?;
    let c = create_private_subdir(io, r.as_str(), "cwd", 0o700)?;
    let h = create_private_subdir(io, r.as_str(), "home", 0o700)?;
    let t = create_private_subdir(io, r.as_str(), "tmp", 0o700)?;
    crate::pcc_elf::apply_scrubbed_lean_env_with_paths(
        &mut cmd,
        tc.lean_bin(),
        c.as_str(),
        h.as_str(),
        t.as_str(),
        lps,
    );
    cmd.timeout_ms = if to_ms == 0 { 1 } else { to_ms };
    cmd.max_stdout_bytes = MAX_DIAG;
    cmd.max_stderr_bytes = MAX_DIAG;
    Ok(cmd)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn trim_ascii<'a>(s: &'a str) -> &'a str {
    let b = s.as_bytes();
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= b@.len(), decreases b@.len() - lo))]
    while lo < b.len() && (b[lo] == 0x20u8 || b[lo] == 0x09u8 || b[lo] == 0x0Au8 || b[lo] == 0x0Du8)
    {
        lo = lo + 1;
    }
    let mut hi = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= hi <= b@.len(), decreases hi - lo))]
    while hi > lo
        && (b[hi - 1] == 0x20u8
            || b[hi - 1] == 0x09u8
            || b[hi - 1] == 0x0Au8
            || b[hi - 1] == 0x0Du8)
    {
        hi = hi - 1;
    }
    if lo <= hi && hi <= s.len() && s.is_char_boundary(lo) && s.is_char_boundary(hi) {
        let (_, tail) = s.split_at(lo);
        let len = hi - lo;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return mid;
        }
    }
    ""
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bytes_starts_with(hay: &[u8], needle: &[u8]) -> bool {
    if hay.len() < needle.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= needle@.len(), needle@.len() <= hay@.len(), decreases needle@.len() - i))]
    while i < needle.len() {
        if hay[i] != needle[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bytes_ends_with(hay: &[u8], needle: &[u8]) -> bool {
    if hay.len() < needle.len() {
        return false;
    }
    let off = hay.len() - needle.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= needle@.len(), off + needle@.len() == hay@.len(), decreases needle@.len() - i))]
    while i < needle.len() {
        let idx = match off.checked_add(i) {
            Some(v) if v < hay.len() => v,
            _ => return false,
        };
        if hay[idx] != needle[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn strip_affixes<'a>(s: &'a str, pfx: &str, sfx: &str) -> Option<&'a str> {
    let sb = s.as_bytes();
    let pb = pfx.as_bytes();
    let eb = sfx.as_bytes();
    if !bytes_starts_with(sb, pb) || !bytes_ends_with(sb, eb) {
        return None;
    }
    let need = match pb.len().checked_add(eb.len()) {
        Some(v) => v,
        None => return None,
    };
    if sb.len() < need {
        return None;
    }
    let start = pb.len();
    let end = sb.len() - eb.len();
    if start <= end && end <= s.len() && s.is_char_boundary(start) && s.is_char_boundary(end) {
        let (_, tail) = s.split_at(start);
        let len = end - start;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return Some(mid);
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn parse_usize_decimal(s: &str) -> Option<usize> {
    let b = s.as_bytes();
    if b.is_empty() {
        return None;
    }
    let mut acc: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= b@.len(), decreases b@.len() - i))]
    while i < b.len() {
        let c = b[i];
        if c < 0x30u8 || c > 0x39u8 {
            return None;
        }
        let d = (c - 0x30u8) as usize;
        acc = match acc.checked_mul(10usize).and_then(|v| v.checked_add(d)) {
            Some(v) => v,
            None => return None,
        };
        i = i + 1;
    }
    Some(acc)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn split_lines<'a>(s: &'a str) -> Vec<&'a str> {
    let mut out: Vec<&'a str> = Vec::new();
    let b = s.as_bytes();
    let mut pos: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant pos <= b@.len(), decreases b@.len() - pos))]
    while pos < b.len() {
        let mut end = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant pos <= end <= b@.len(), decreases b@.len() - end))]
        while end < b.len() && b[end] != 0x0Au8 {
            end = end + 1;
        }
        let line_end = if end > pos && b[end - 1] == 0x0Du8 {
            end - 1
        } else {
            end
        };
        if pos <= line_end
            && line_end <= s.len()
            && s.is_char_boundary(pos)
            && s.is_char_boundary(line_end)
        {
            let (_, tail) = s.split_at(pos);
            let len = line_end - pos;
            if len <= tail.len() && tail.is_char_boundary(len) {
                let (mid, _) = tail.split_at(len);
                out.push(mid);
            }
        }
        if end < b.len() {
            pos = end + 1;
        } else {
            pos = b.len();
        }
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn parse_nanoda_checked_count(out: &str) -> Option<usize> {
    let lines = split_lines(out);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= lines@.len(), decreases lines@.len() - i))]
    while i < lines.len() {
        let t = trim_ascii(lines[i]);
        if let Some(mid) = strip_affixes(t, "Checked ", " declarations with no errors") {
            if let Some(n) = parse_usize_decimal(trim_ascii(mid)) {
                if n > 0 {
                    return Some(n);
                }
            }
        }
        i = i + 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn classify_con_ron_outcome(o: &SubprocessOutcome, m: &str) -> RRes<usize> {
    let code_val = match o.1 {
        Some(v) => v,
        None => -1i32,
    };
    let deny = match classify_con_ron_exit_code(o.0, o.1.is_some(), code_val) {
        K::Accepted => {
            let ls = split_lines(o.2.as_str());
            if o.3.as_str().is_empty() && ls.len() == 1 {
                if let Some(mid) =
                    strip_affixes(ls[0], "con-ron: accepted ", " declarations (--verified)")
                {
                    if is_canonical_decimal_nat(mid) {
                        if let Some(c) = parse_usize_decimal(mid) {
                            if c > 0 {
                                return Ok(c);
                            }
                        }
                    }
                }
            }
            return Err(dn(E_CF, o.2.clone()));
        }
        K::Rejected => "E_RELEASE_CON_RON_REJECTED",
        K::Declined => "E_RELEASE_CON_RON_DECLINED",
        K::Failed => E_CF,
    };
    let code_s = match o.1 {
        Some(v) => i32_to_decimal_string(v),
        None => "none".to_owned(),
    };
    Err(dn(
        deny,
        concat_strs(&[
            m,
            " (",
            code_s.as_str(),
            "): ",
            o.2.as_str(),
            " ",
            o.3.as_str(),
        ]),
    ))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn write_nanoda_8mb_config<P: HostIoPort>(
    io: &P,
    cfg_p: &str,
    exp_p: &str,
    ec: &'static str,
) -> RRes<()> {
    let mut w = JsonWriter::new(true);
    w.begin_obj();
    w.field_str("export_file_path", exp_p);
    w.field_bool("use_stdin", false);
    w.field_u64("num_threads", 1);
    w.field_u64("stack_size_bytes", RELEASE_NANODA_STACK_BYTES);
    w.field_static_str_slice("permitted_axioms", &RELEASE_PERMITTED_AXIOMS);
    w.field_bool("unpermitted_axiom_hard_error", true);
    w.field_bool("unsafe_permit_all_axioms", false);
    w.field_bool("nat_extension", true);
    w.field_bool("string_extension", true);
    w.field_bool("print_success_message", true);
    w.field_bool("pp_to_stdout", true);
    w.end_obj();
    let cfg_json = w.finish();
    match io.write_file(cfg_p, cfg_json.as_str().as_bytes(), false, None) {
        Ok(()) => {}
        Err(e) => return Err(dn(ec, concat_strs(&["w: ", e.message.as_str()]))),
    }
    match crate::pcc_elf::set_mode_checked(io, cfg_p, 0o400) {
        Ok(()) => Ok(()),
        Err(e) => Err(dn("E_RELEASE_SNAPSHOT_IO", e.message)),
    }
}
