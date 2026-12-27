use super::{bytes_to_hex, elf_err, ElfRes as R, PccElfError as Pe};
use alloc::{borrow::ToOwned, collections::BTreeMap, string::String, vec::Vec};
pub use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::tc2_pub::*;
use noble_pcc_elf_core::{
    blake3_core::blake3_hash_256, tcb_parsers::pcc_report_custody_core::tc2_api::*,
};
use noble_verify_core::{
    option_b_dag::utf8_lossy_empty,
    ports::{
        concat_strs, join_path_list, path_ancestors, path_is_absolute, path_join, path_parent,
        u64_to_decimal_string, HostCmdSpec, HostIoError, HostIoErrorKind, HostIoPort,
    },
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

include!(concat!(env!("OUT_DIR"), "/verifier_pins.rs"));

#[cfg_attr(verus_keep_ghost, verus_verify)]
const PFX: &'static str = PINNED_LEAN_435_STORE_PREFIX;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn pin_at(i: usize) -> &'static str {
    match i {
        0 => PINNED_LEAN_435_BINARY_BLAKE3,
        1 => PINNED_LEAN_435_BINARY_SHA256,
        2 => PINNED_LIBLEANSHARED_435_BLAKE3,
        3 => PINNED_LIBLEANSHARED_435_SHA256,
        4 => PINNED_LIBINIT_SHARED_435_BLAKE3,
        5 => PINNED_LIBINIT_SHARED_435_SHA256,
        6 => PINNED_LEANEXPORT_435_BLAKE3,
        7 => PINNED_LEANEXPORT_435_SHA256,
        8 => PINNED_NANODA_435_BLAKE3,
        9 => PINNED_NANODA_435_SHA256,
        10 => PINNED_CON_RON_435_BLAKE3,
        11 => PINNED_CON_RON_435_SHA256,
        12 => PINNED_LEANCHECKER_PARANOID_435_BLAKE3,
        _ => PINNED_LEANCHECKER_PARANOID_435_SHA256,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn pinned_14() -> [&'static [u8]; 14] {
    [
        PINNED_LEAN_435_BINARY_BLAKE3.as_bytes(),
        PINNED_LEAN_435_BINARY_SHA256.as_bytes(),
        PINNED_LIBLEANSHARED_435_BLAKE3.as_bytes(),
        PINNED_LIBLEANSHARED_435_SHA256.as_bytes(),
        PINNED_LIBINIT_SHARED_435_BLAKE3.as_bytes(),
        PINNED_LIBINIT_SHARED_435_SHA256.as_bytes(),
        PINNED_LEANEXPORT_435_BLAKE3.as_bytes(),
        PINNED_LEANEXPORT_435_SHA256.as_bytes(),
        PINNED_NANODA_435_BLAKE3.as_bytes(),
        PINNED_NANODA_435_SHA256.as_bytes(),
        PINNED_CON_RON_435_BLAKE3.as_bytes(),
        PINNED_CON_RON_435_SHA256.as_bytes(),
        PINNED_LEANCHECKER_PARANOID_435_BLAKE3.as_bytes(),
        PINNED_LEANCHECKER_PARANOID_435_SHA256.as_bytes(),
    ]
}

type H64 = [u8; 64];

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn io_er<T>(r: Result<T, HostIoError>, c: &'static str, p: &str) -> R<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(elf_err(
            c,
            concat_strs(&["`", p, "`: ", e.message.as_str()]),
        )),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn te(e: Tle, m: &str) -> Pe {
    elf_err(e.code(), m.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn pe(e: Tpe, m: &'static str) -> Pe {
    elf_err(e.error_code(), concat_strs(&[m, " BLAKE3/SHA256"]))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn anc<P: HostIoPort>(io: &P, p: String, a: Option<&str>, l: &str) -> R<String> {
    match a {
        Some(x) => verify_nix_store_anchored_path(io, p.as_str(), x, l),
        None => Ok(p),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hx(b: H64) -> String {
    if b[0] == 0 {
        String::new()
    } else {
        utf8_lossy_empty(&b)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanTrustOptions {
    pub expected_lean_blake3: Option<String>,
    pub expected_libleanshared_blake3: Option<String>,
    pub expected_lean_sha256: Option<String>,
    pub expected_libleanshared_sha256: Option<String>,
    pub expected_source_closure: Option<String>,
    pub allow_unpinned_lean: bool,
    pub allow_unpinned_semantics: bool,
    pub require_pinned_oleans: bool,
    pub allow_unpinned_base_cache: bool,
    pub expected_olean_blake3: BTreeMap<String, String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ToolchainSearchEnv {
    pub toolchain_dir: Option<String>,
    pub path_dirs: Vec<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLeanToolchain {
    pub lean_bin: String,
    pub lean_binary_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_blake3: String,
    pub libleanshared_sha256: String,
    pub libinit_shared_blake3: String,
    pub libinit_shared_sha256: String,
    pub libleanshared_path: Option<String>,
    pub libinit_shared_path: Option<String>,
    pub nix_store_anchored: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedIndependentKernelTools {
    pub leanexport_bin: String,
    pub nanoda_bin: String,
    pub con_ron_bin: String,
    pub leanchecker_paranoid_bin: String,
    pub leanexport_blake3: String,
    pub leanexport_sha256: String,
    pub nanoda_blake3: String,
    pub nanoda_sha256: String,
    pub con_ron_blake3: String,
    pub con_ron_sha256: String,
    pub leanchecker_paranoid_blake3: String,
    pub leanchecker_paranoid_sha256: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn set_mode_checked<P: HostIoPort>(io: &P, p: &str, m: u32) -> R<()> {
    io_er(io.set_mode(p, m), E_TMP, p)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn apply_scrubbed_lean_env_with_paths(
    c: &mut HostCmdSpec,
    lb: &str,
    cwd: &str,
    h: &str,
    t: &str,
    lp: &[&str],
) {
    let pd = path_parent(lb);
    let pd_s = match pd {
        Some(v) => v,
        None => PATH_FB,
    };
    c.cwd = Some(cwd.to_owned());
    c.clear_env = true;
    c.envs.push((ENV_K3[0].to_owned(), pd_s.to_owned()));
    c.envs.push((ENV_K3[1].to_owned(), h.to_owned()));
    c.envs.push((ENV_K3[2].to_owned(), t.to_owned()));
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= SCRUB_ENV@.len(), decreases SCRUB_ENV@.len() - i))]
    while i < SCRUB_ENV.len() {
        let (k, v) = SCRUB_ENV[i];
        c.envs.push((k.to_owned(), v.to_owned()));
        i = i + 1;
    }
    if let Some(p_dir) = pd {
        if let Some(sr) = path_parent(p_dir) {
            c.envs.push((ENV_SR.to_owned(), sr.to_owned()));
        }
    }
    if !lp.is_empty() {
        c.envs.push((ENV_LP.to_owned(), join_path_list(lp)));
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn sha256_hex(data: &[u8]) -> String {
    let d = sha256_bytes(data);
    bytes_to_hex(&d)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_file_blake3_hex<P: HostIoPort>(io: &P, p: &str) -> R<String> {
    let bytes = io_er(io.read_file(p, None), E_UN, p)?;
    let d = blake3_hash_256(bytes.as_slice());
    Ok(bytes_to_hex(&d))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_file_sha256_hex<P: HostIoPort>(io: &P, p: &str) -> R<String> {
    let bytes = io_er(io.read_file(p, None), E_UN, p)?;
    Ok(sha256_hex(bytes.as_slice()))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn normalize_hash_64_hex(raw: &str, flag: &str) -> R<String> {
    let b = match nhex64(raw.as_bytes()) {
        Ok(v) => v,
        Err(e) => return Err(te(e, flag)),
    };
    Ok(hx(b))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bin_under(d: &str, tool: &str) -> String {
    let b = path_join(d, SUB_BIN);
    path_join(b.as_str(), tool)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn resolve_portable_tool_path<P: HostIoPort>(
    io: &P,
    tool: &str,
    exp: Option<&str>,
    sib: Option<&str>,
    env: &ToolchainSearchEnv,
) -> String {
    let def_l = PINNED_LEAN_435_BINARY_PATH.as_bytes();
    if let Some(p) = exp {
        if use_exp_path(tool.as_bytes(), p.as_bytes(), def_l) {
            return p.to_owned();
        }
    }
    if let Some(d) = &env.toolchain_dir {
        if !d.as_str().is_empty() {
            return bin_under(d.as_str(), tool);
        }
    }
    if let Some(sb) = sib {
        if let Some(par) = path_parent(sb) {
            let cand = path_join(par, tool);
            if io.symlink_metadata(cand.as_str()).is_ok() {
                return cand;
            }
        }
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= env.path_dirs@.len(), decreases env.path_dirs@.len() - i))]
    while i < env.path_dirs.len() {
        let d = env.path_dirs[i].as_str();
        if !d.is_empty() {
            let cand = path_join(d, tool);
            if io.symlink_metadata(cand.as_str()).is_ok() {
                return cand;
            }
        }
        i = i + 1;
    }
    bin_under(PFX, tool)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn resolve_default_lean_bin<P: HostIoPort>(io: &P, env: &ToolchainSearchEnv) -> String {
    resolve_portable_tool_path(io, BIN_L, None, None, env)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_nix_store_anchored_path<P: HostIoPort>(
    io: &P,
    p: &str,
    pfx: &str,
    lbl: &str,
) -> R<String> {
    let m = match anc_mode(p.as_bytes(), pfx.as_bytes(), PFX.as_bytes()) {
        Ok(v) => v,
        Err(e) => return Err(te(e, lbl)),
    };
    if !m.is_relocated() {
        let c = io_er(io.canonicalize(p), E_UA, p)?;
        match chk_can(c.as_str().as_bytes(), m, pfx.as_bytes()) {
            Ok(()) => return Ok(c),
            Err(e) => return Err(te(e, lbl)),
        }
    }
    let euid = current_effective_uid(io)?;
    let md0 = io_er(io.symlink_metadata(p), E_UA, p)?;
    let m0 = fs_meta(md0.is_symlink, md0.is_file, md0.is_dir, md0.uid, md0.mode);
    let (abs, fm) = if path_is_absolute(p) {
        (p.to_owned(), m0)
    } else {
        let a = io_er(io.canonicalize(p), E_UA, p)?;
        let mda = io_er(io.symlink_metadata(a.as_str()), E_UA, a.as_str())?;
        let fma = fs_meta(mda.is_symlink, mda.is_file, mda.is_dir, mda.uid, mda.mode);
        (a, fma)
    };
    let ancs = path_ancestors(abs.as_str());
    let mut anc_m = Vec::new();
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 1 <= i <= ancs@.len() || ancs@.len() == 0, decreases if ancs@.len() > i { ancs@.len() - i } else { 0 }))]
    while i < ancs.len() {
        let q = ancs[i].as_str();
        let md = io_er(io.symlink_metadata(q), E_UA, q)?;
        anc_m.push(fs_meta(
            md.is_symlink,
            md.is_file,
            md.is_dir,
            md.uid,
            md.mode,
        ));
        i = i + 1;
    }
    match chk_rel(
        p.as_bytes(),
        euid,
        is_so_lbl(lbl.as_bytes()),
        m0,
        fm,
        anc_m.as_slice(),
    ) {
        Ok(()) => Ok(abs),
        Err(e) => Err(te(e, lbl)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn dig<P: HostIoPort>(
    io: &P,
    p: &str,
    k: Ttk,
    exp: Option<[Option<H64>; 2]>,
    u: bool,
    a: bool,
) -> R<Tpw> {
    let i = tool_idx(k) * 2;
    let pb = pin_at(i);
    let ps = pin_at(i + 1);
    let b3 = match hash_file_blake3_hex(io, p) {
        Ok(v) => v,
        Err(e) => return Err(elf_err(k.code(), e.message)),
    };
    let sha = if use_sha_short(b3.as_str().as_bytes(), pb.as_bytes()) {
        ps.to_owned()
    } else {
        match hash_file_sha256_hex(io, p) {
            Ok(v) => v,
            Err(e) => return Err(elf_err(k.code(), e.message)),
        }
    };
    let ab = [b3.as_str().as_bytes(), sha.as_str().as_bytes()];
    let eb = [pb.as_bytes(), ps.as_bytes()];
    match v_pin(k, ab, exp, eb, [u, a]) {
        Ok(v) => Ok(v),
        Err(e) => Err(pe(e, k.label())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_vec_contains(xs: &[String], target: &str) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
    while i < xs.len() {
        if xs[i].as_str() == target {
            return true;
        }
        i = i + 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sib_so<P: HostIoPort>(
    io: &P,
    ps: &[Option<&str>],
    k: Ttk,
    exp: [Option<H64>; 2],
    a: Option<&'static str>,
    u: bool,
) -> R<(Option<String>, Option<Tpw>)> {
    let so = k.label();
    let pin = exp[0].is_some() || exp[1].is_some();
    let mut ex: Vec<String> = Vec::new();
    let mut pi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant pi <= ps@.len(), decreases ps@.len() - pi))]
    while pi < ps.len() {
        if let Some(p) = ps[pi] {
            if let Some(p1) = path_parent(p) {
                if let Some(r) = path_parent(p1) {
                    let libd = path_join(r, LIB_L);
                    let c = path_join(libd.as_str(), so);
                    if io.metadata(c.as_str()).is_ok()
                        && !str_vec_contains(ex.as_slice(), c.as_str())
                    {
                        ex.push(c);
                    }
                }
            }
        }
        pi = pi + 1;
    }
    let lim = match sib_lim(ex.len(), pin, k) {
        Ok(v) => v,
        Err(e) => return Err(pe(e, so)),
    };
    if !has_sib(lim) || ex.is_empty() {
        return Ok((None, None));
    }
    let end = if lim <= ex.len() { lim } else { ex.len() };
    let mut last: Option<Tpw> = None;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= end <= ex@.len(), decreases end - j))]
    while j < end {
        let r = dig(io, ex[j].as_str(), k, Some(exp), u, a.is_some());
        if pin {
            last = Some(r?);
        } else {
            last = match r {
                Ok(v) => Some(v),
                Err(_) => None,
            };
        }
        j = j + 1;
    }
    let first = ex[0].clone();
    Ok((Some(anc(io, first, a, so)?), last))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn resolve_and_verify_lean_toolchain<P: HostIoPort>(
    io: &P,
    lb: &str,
    t: &LeanTrustOptions,
) -> R<VerifiedLeanToolchain> {
    let env = ToolchainSearchEnv {
        toolchain_dir: None,
        path_dirs: Vec::new(),
    };
    resolve_and_verify_lean_toolchain_with_env(io, lb, t, &env)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_str_bytes<'a>(o: &'a Option<String>) -> Option<&'a [u8]> {
    match o {
        Some(s) => Some(s.as_str().as_bytes()),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn resolve_and_verify_lean_toolchain_with_env<P: HostIoPort>(
    io: &P,
    lb: &str,
    t: &LeanTrustOptions,
    env: &ToolchainSearchEnv,
) -> R<VerifiedLeanToolchain> {
    let res = resolve_portable_tool_path(io, BIN_L, Some(lb), None, env);
    let u = t.allow_unpinned_lean;
    if io.metadata(res.as_str()).is_err() {
        return Err(elf_err(E_UN, res));
    }
    let o4 = [
        opt_str_bytes(&t.expected_lean_blake3),
        opt_str_bytes(&t.expected_lean_sha256),
        opt_str_bytes(&t.expected_libleanshared_blake3),
        opt_str_bytes(&t.expected_libleanshared_sha256),
    ];
    let p3 = [
        pin_at(0).as_bytes(),
        pin_at(2).as_bytes(),
        pin_at(4).as_bytes(),
    ];
    let pre = match l_pre(u, o4, p3) {
        Ok(v) => v,
        Err(e) => return Err(te(e, "h")),
    };
    let lw = dig(io, res.as_str(), Ttk::LeanBin, Some(pre.lean_exp()), u, !u)?;
    let post = l_post(&pre, lw.actual_blake3_hex());
    let ap = post.apfx(PFX);
    let can = match io.canonicalize(res.as_str()) {
        Ok(v) => Some(v),
        Err(_) => None,
    };
    let can_ref = match &can {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let (sp, sw) = sib_so(
        io,
        &[Some(res.as_str()), can_ref],
        Ttk::LibLeanShared,
        post.lib_exp(),
        ap,
        u,
    )?;
    let lo = anc(io, res, ap, BIN_L)?;
    let (ip, iw) = sib_so(
        io,
        &[Some(lo.as_str())],
        Ttk::LibInitShared,
        post.init_exp(),
        post.init_apfx(PFX),
        u,
    )?;
    let (h6, ar) = match v_lean_hx6(&lw, sw.as_ref(), iw.as_ref(), u, ap.is_some()) {
        Ok(v) => v,
        Err(e) => return Err(pe(e, "l")),
    };
    Ok(VerifiedLeanToolchain {
        lean_bin: lo,
        lean_binary_blake3: hx(h6[0]),
        lean_binary_sha256: hx(h6[1]),
        libleanshared_blake3: hx(h6[2]),
        libleanshared_sha256: hx(h6[3]),
        libinit_shared_blake3: hx(h6[4]),
        libinit_shared_sha256: hx(h6[5]),
        libleanshared_path: sp,
        libinit_shared_path: ip,
        nix_store_anchored: ar,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn verify_one_kernel_tool<P: HostIoPort>(
    io: &P,
    lb: &str,
    env: &ToolchainSearchEnv,
    k: Ttk,
    u: bool,
) -> R<(String, Tpw)> {
    let p = resolve_portable_tool_path(io, k.label(), None, Some(lb), env);
    let is_f = match io.metadata(p.as_str()) {
        Ok(m) => m.is_file,
        Err(_) => false,
    };
    if !is_f {
        return Err(elf_err(k.code(), p));
    }
    let ap_opt = if !u { Some(PFX) } else { None };
    let ap = anc(io, p.clone(), ap_opt, k.label())?;
    let w = dig(io, p.as_str(), k, None, u, !u)?;
    Ok((ap, w))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn resolve_and_verify_independent_kernel_tools_with_env<P: HostIoPort>(
    io: &P,
    lb: &str,
    t: &LeanTrustOptions,
    env: &ToolchainSearchEnv,
) -> R<VerifiedIndependentKernelTools> {
    let u = t.allow_unpinned_lean;
    let a = verify_one_kernel_tool(io, lb, env, Ttk::LeanExport, u)?;
    let b = verify_one_kernel_tool(io, lb, env, Ttk::NanodaBin, u)?;
    let c = verify_one_kernel_tool(io, lb, env, Ttk::ConRon, u)?;
    let d = verify_one_kernel_tool(io, lb, env, Ttk::LeanCheckerParanoid, u)?;
    let h8 = match v_kern_hx8([&a.1, &b.1, &c.1, &d.1], u) {
        Ok(v) => v,
        Err(e) => return Err(pe(e, "k")),
    };
    Ok(VerifiedIndependentKernelTools {
        leanexport_bin: a.0,
        nanoda_bin: b.0,
        con_ron_bin: c.0,
        leanchecker_paranoid_bin: d.0,
        leanexport_blake3: hx(h8[0]),
        leanexport_sha256: hx(h8[1]),
        nanoda_blake3: hx(h8[2]),
        nanoda_sha256: hx(h8[3]),
        con_ron_blake3: hx(h8[4]),
        con_ron_sha256: hx(h8[5]),
        leanchecker_paranoid_blake3: hx(h8[6]),
        leanchecker_paranoid_sha256: hx(h8[7]),
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn current_effective_uid<P: HostIoPort>(io: &P) -> R<u32> {
    if let Ok(bytes) = io.read_file(PROC_ST, Some(65_536)) {
        if let Some(u) = proc_uid(bytes.as_slice()) {
            return Ok(u);
        }
    }
    match io.metadata(PROC_S) {
        Ok(m) => Ok(m.uid),
        Err(e) => Err(elf_err(E_CIO, e.message)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn create_unique_private_sandbox_root<P: HostIoPort>(
    io: &P,
    parent: &str,
    pfx: &str,
) -> R<String> {
    let pid = u64_to_decimal_string(io.process_id() as u64);
    let mut a: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant a <= MAX_DIR_ATT, decreases MAX_DIR_ATT - a))]
    while a < MAX_DIR_ATT {
        let seq = u64_to_decimal_string(io.next_temp_seq());
        let att = u64_to_decimal_string(a);
        let name = concat_strs(&[pfx, "_", pid.as_str(), "_", seq.as_str(), "_", att.as_str()]);
        let c = path_join(parent, name.as_str());
        match io.create_dir(c.as_str(), false, Some(DM_700)) {
            Ok(()) => match set_mode_checked(io, c.as_str(), DM_700) {
                Ok(()) => return Ok(c),
                Err(e) => {
                    let _ = io.remove_dir(c.as_str());
                    return Err(e);
                }
            },
            Err(e) => {
                if !matches!(e.kind, HostIoErrorKind::AlreadyExists) {
                    return Err(elf_err(
                        E_TMP,
                        concat_strs(&[c.as_str(), ": ", e.message.as_str()]),
                    ));
                }
            }
        }
        a = a + 1;
    }
    Err(elf_err(E_TMP, parent.to_owned()))
}
