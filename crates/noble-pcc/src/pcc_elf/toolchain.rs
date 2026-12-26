use super::{bytes_to_hex, elf_err, ElfRes as R, PccElfError as Pe};
use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::tc_api::*;
pub use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core::{
    sha256_bytes, toolchain_consts::*,
};
#[cfg(unix)]
use std::os::unix::fs::*;
use std::{
    collections::BTreeMap,
    fmt::Display,
    fs,
    path::{Path, PathBuf as Pb},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};
include!(concat!(env!("OUT_DIR"), "/verifier_pins.rs"));
const PFX: SS = PINNED_LEAN_435_STORE_PREFIX;
const PINS: [(SS, SS); 7] = [
    (PINNED_LEAN_435_BINARY_BLAKE3, PINNED_LEAN_435_BINARY_SHA256),
    (
        PINNED_LIBLEANSHARED_435_BLAKE3,
        PINNED_LIBLEANSHARED_435_SHA256,
    ),
    (
        PINNED_LIBINIT_SHARED_435_BLAKE3,
        PINNED_LIBINIT_SHARED_435_SHA256,
    ),
    (PINNED_LEANEXPORT_435_BLAKE3, PINNED_LEANEXPORT_435_SHA256),
    (PINNED_NANODA_435_BLAKE3, PINNED_NANODA_435_SHA256),
    (PINNED_CON_RON_435_BLAKE3, PINNED_CON_RON_435_SHA256),
    (
        PINNED_LEANCHECKER_PARANOID_435_BLAKE3,
        PINNED_LEANCHECKER_PARANOID_435_SHA256,
    ),
];
static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);
type O<T> = Option<T>;
ta!(
    S = String, SS = &'static str, H64 = [u8; 64], Env = ToolchainSearchEnv,
    Opt = LeanTrustOptions, Vlt = VerifiedLeanToolchain, Vik = VerifiedIndependentKernelTools
);
fn er<T, E: Display>(r: Result<T, E>, c: SS, p: &Path) -> R<T> {
    r.map_err(|e| elf_err(c, format!("`{}`: {e}", p.display())))
}
fn te(e: Tle, m: impl Into<S>) -> Pe {
    elf_err(e.code(), m)
}
fn pe(e: Tpe, m: SS) -> Pe {
    elf_err(e.error_code(), m)
}
fn anc(p: Pb, a: O<&str>, l: &str) -> R<Pb> {
    a.map_or(Ok(p.clone()), |x| verify_nix_store_anchored_path(&p, x, l))
}
fn hx(b: &H64) -> S {
    S::from_utf8(b.to_vec()).unwrap_or_default()
}
fn hpo(w: O<&Tpw>) -> (S, S) {
    w.map_or_else(Default::default, |w| {
        (hx(w.actual_blake3_hex()), hx(w.actual_sha256_hex()))
    })
}
macro_rules! pstruct {
    ($(#[$m:meta])* $n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq)] $(#[$m])* pub struct $n { $($(pub $f: $t,)+)+ }
    };
    (mk $n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        pstruct!($n { $($($f),+ : $t;)+ });
        impl $n {
            fn mk($($($f: $t),+),+) -> Self {
                Self { $($($f),+),+ }
            }
        }
    };
}
pstruct!(#[derive(Default)] LeanTrustOptions {
    expected_lean_blake3, expected_libleanshared_blake3, expected_lean_sha256,
        expected_libleanshared_sha256, expected_source_closure: O<S>;
    allow_unpinned_lean, allow_unpinned_semantics, require_pinned_oleans,
        allow_unpinned_base_cache: bool;
    expected_olean_blake3: BTreeMap<S, S>;
});
pstruct!(#[derive(Default)] ToolchainSearchEnv {
    toolchain_dir: O<Pb>;
    path_dirs: Vec<Pb>;
});
pstruct!(mk VerifiedLeanToolchain {
    lean_bin: Pb;
    lean_binary_blake3, lean_binary_sha256, libleanshared_blake3, libleanshared_sha256,
        libinit_shared_blake3, libinit_shared_sha256: S;
    libleanshared_path, libinit_shared_path: O<Pb>;
    nix_store_anchored: bool;
});
pstruct!(mk VerifiedIndependentKernelTools {
    leanexport_bin, nanoda_bin, con_ron_bin, leanchecker_paranoid_bin: Pb;
    leanexport_blake3, leanexport_sha256, nanoda_blake3, nanoda_sha256,
        con_ron_blake3, con_ron_sha256, leanchecker_paranoid_blake3,
        leanchecker_paranoid_sha256: S;
});
pub fn set_mode_checked(p: &Path, m: u32) -> R<()> {
    let _ = (p, m);
    #[cfg(unix)]
    er(
        fs::set_permissions(p, fs::Permissions::from_mode(m)),
        E_TMP,
        p,
    )?;
    Ok(())
}
pub fn apply_scrubbed_lean_env_with_paths(
    c: &mut Command,
    lb: &Path,
    cwd: &Path,
    h: &Path,
    t: &Path,
    lp: &[&Path],
) {
    let pd = lb.parent();
    c.current_dir(cwd)
        .env_clear()
        .envs([
            ("PATH", pd.unwrap_or(Path::new("/usr/bin:/bin"))),
            ("HOME", h),
            ("TMPDIR", t),
        ])
        .envs(SCRUB_ENV);
    if let Some(sr) = pd.and_then(Path::parent) {
        c.env("LEAN_SYSROOT", sr);
    }
    if let (false, Ok(j)) = (lp.is_empty(), std::env::join_paths(lp)) {
        c.env("LEAN_PATH", j);
    }
}
pub fn sha256_hex(data: &[u8]) -> S {
    bytes_to_hex(&sha256_bytes(data))
}
pub fn hash_file_blake3_hex(p: &Path) -> R<S> {
    let (mut h, mut f) = (blake3::Hasher::new(), er(fs::File::open(p), E_UN, p)?);
    er(h.update_reader(&mut f), E_UN, p)?;
    Ok(h.finalize().to_hex().to_string())
}
pub fn hash_file_sha256_hex(p: &Path) -> R<S> {
    Ok(sha256_hex(&er(fs::read(p), E_UN, p)?))
}
pub fn normalize_hash_64_hex(raw: &str, flag: &str) -> R<S> {
    Ok(hx(&nhex64(raw.as_bytes()).map_err(|e| te(e, flag))?))
}
pub fn resolve_portable_tool_path(tool: &str, exp: O<&Path>, sib: O<&Path>, env: &Env) -> Pb {
    let (ne, bin) = (
        |p: &Path| !p.as_os_str().is_empty(),
        |d: &Path| d.join("bin").join(tool),
    );
    let lp = PINNED_LEAN_435_BINARY_PATH.as_bytes();
    if let Some(p) =
        exp.filter(|p| use_exp_path(tool.as_bytes(), p.to_string_lossy().as_bytes(), lp))
    {
        return p.into();
    }
    if let Some(d) = env.toolchain_dir.as_deref().filter(|d| ne(d)) {
        return bin(d);
    }
    sib.and_then(Path::parent)
        .into_iter()
        .chain(env.path_dirs.iter().map(Pb::as_path).filter(|d| ne(d)))
        .map(|d| d.join(tool))
        .find(|p| p.symlink_metadata().is_ok())
        .unwrap_or_else(|| bin(Path::new(PFX)))
}
pub fn resolve_default_lean_bin(env: &Env) -> Pb {
    resolve_portable_tool_path("lean", None, None, env)
}
pub fn verify_nix_store_anchored_path(p: &Path, pfx: &str, lbl: &str) -> R<Pb> {
    let (tl, pb, ps) = (|e| te(e, lbl), pfx.as_bytes(), p.to_string_lossy());
    let m = anc_mode(ps.as_bytes(), pb, PFX.as_bytes()).map_err(tl)?;
    let can = || er(fs::canonicalize(p), E_UA, p);
    if !m.is_relocated() {
        let c = can()?;
        chk_can(c.to_string_lossy().as_bytes(), m, pb).map_err(tl)?;
        return Ok(c);
    }
    let meta = |q: &Path| -> R<_> {
        let md = er(fs::symlink_metadata(q), E_UA, q)?;
        let t = md.file_type();
        #[cfg(unix)]
        let (u, pm) = (md.uid(), md.mode());
        #[cfg(not(unix))]
        let (u, pm) = (0, 0);
        Ok(fs_meta(t.is_symlink(), t.is_file(), t.is_dir(), u, pm))
    };
    let (euid, m0) = (current_effective_uid()?, meta(p)?);
    let (abs, fm) = if p.is_absolute() {
        (p.into(), m0)
    } else {
        let a = can()?;
        let m = meta(&a)?;
        (a, m)
    };
    #[cfg(unix)]
    let anc_m: Vec<_> = abs.ancestors().skip(1).map(meta).collect::<R<_>>()?;
    #[cfg(not(unix))]
    let anc_m = vec![];
    chk_rel(ps.as_bytes(), euid, lbl.ends_with(".so"), m0, fm, &anc_m).map_err(tl)?;
    Ok(abs)
}
fn dig(p: &Path, k: Ttk, exp: O<[O<H64>; 2]>, u: bool, a: bool) -> R<Tpw> {
    let (c, (pb, ps)) = (k.code(), PINS[tool_idx(k)]);
    let me = |e: Pe| elf_err(c, e.message);
    let b3 = hash_file_blake3_hex(p).map_err(me)?;
    let sha = if use_sha_short(b3.as_bytes(), pb.as_bytes()) {
        ps.into()
    } else {
        hash_file_sha256_hex(p).map_err(me)?
    };
    v_pin(
        k,
        [b3.as_bytes(), sha.as_bytes()],
        exp,
        [pb.as_bytes(), ps.as_bytes()],
        [u, a],
    )
    .map_err(|e| pe(e, k.label()))
}
fn sib_so(ps: &[O<&Path>], k: Ttk, exp: [O<H64>; 2], a: O<SS>, u: bool) -> R<(O<Pb>, O<Tpw>)> {
    let (so, pin, mut ex) = (k.label(), exp.iter().any(O::is_some), vec![]);
    for c in ps
        .iter()
        .flatten()
        .filter_map(|p| p.parent()?.parent().map(|r| r.join("lib/lean").join(so)))
    {
        if c.exists() && !ex.contains(&c) {
            ex.push(c);
        }
    }
    let lim = sib_lim(ex.len(), pin, k).map_err(|e| pe(e, so))?;
    if lim == 0 {
        return Ok((None, None));
    }
    let mut last = None;
    for lp in &ex[..lim] {
        let r = dig(lp, k, Some(exp), u, a.is_some());
        last = if pin { Some(r?) } else { r.ok() };
    }
    Ok((Some(anc(ex.swap_remove(0), a, so)?), last))
}
pub fn resolve_and_verify_lean_toolchain(lb: &Path, t: &Opt) -> R<Vlt> {
    resolve_and_verify_lean_toolchain_with_env(lb, t, &Env::default())
}
pub fn resolve_and_verify_lean_toolchain_with_env(lb: &Path, t: &Opt, env: &Env) -> R<Vlt> {
    use Ttk::*;
    let (res, u) = (
        resolve_portable_tool_path("lean", Some(lb), None, env),
        t.allow_unpinned_lean,
    );
    ensure_elf!(res.exists(), E_UN, "{}", res.display());
    let opts = [
        &t.expected_lean_blake3,
        &t.expected_lean_sha256,
        &t.expected_libleanshared_blake3,
        &t.expected_libleanshared_sha256,
    ]
    .map(|o| o.as_deref().map(str::as_bytes));
    let pre = l_pre(u, opts, [0, 1, 2].map(|i| PINS[i].0.as_bytes())).map_err(|e| te(e, "h"))?;
    let lw = dig(&res, LeanBin, Some(pre.lean_exp()), u, !u)?;
    let post = l_post(&pre, lw.actual_blake3_hex());
    let (ap, can) = (post.apfx(PFX), fs::canonicalize(&res).ok());
    let (sp, sw) = sib_so(
        &[Some(res.as_path()), can.as_deref()],
        LibLeanShared,
        post.lib_exp(),
        ap,
        u,
    )?;
    let lo = anc(res, ap, "lean")?;
    let (ip, iw) = sib_so(
        &[Some(lo.as_path())],
        LibInitShared,
        post.init_exp(),
        post.init_apfx(PFX),
        u,
    )?;
    let bw = v_lean_bnd(&lw, sw.as_ref(), iw.as_ref(), u, ap.is_some()).map_err(|e| pe(e, "l"))?;
    let [(l1, l2), (s1, s2), (i1, i2)] = [Some(&bw), sw.as_ref(), iw.as_ref()].map(hpo);
    Ok(Vlt::mk(
        lo,
        l1,
        l2,
        s1,
        s2,
        i1,
        i2,
        sp,
        ip,
        bw.anchored_required(),
    ))
}
pub fn resolve_and_verify_independent_kernel_tools_with_env(
    lb: &Path,
    t: &Opt,
    env: &Env,
) -> R<Vik> {
    use Ttk::*;
    let u = t.allow_unpinned_lean;
    let vt = |k: Ttk| -> R<(Pb, Tpw)> {
        let p = resolve_portable_tool_path(k.label(), None, Some(lb), env);
        ensure_elf!(p.is_file(), k.code(), "{}", p.display());
        Ok((
            anc(p.clone(), (!u).then_some(PFX), k.label())?,
            dig(&p, k, None, u, !u)?,
        ))
    };
    let (a, b, c, d) = (
        vt(LeanExport)?,
        vt(NanodaBin)?,
        vt(ConRon)?,
        vt(LeanCheckerParanoid)?,
    );
    v_kern_bnd(&a.1, &b.1, &c.1, &d.1, u).map_err(|e| pe(e, "k"))?;
    let [(a1, a2), (b1, b2), (c1, c2), (d1, d2)] = [&a.1, &b.1, &c.1, &d.1].map(|w| hpo(Some(w)));
    Ok(Vik::mk(a.0, b.0, c.0, d.0, a1, a2, b1, b2, c1, c2, d1, d2))
}
pub fn current_effective_uid() -> R<u32> {
    #[cfg(unix)]
    {
        if let Some(u) = fs::read("/proc/self/status")
            .ok()
            .as_deref()
            .and_then(proc_uid)
        {
            return Ok(u);
        }
        return fs::metadata("/proc/self")
            .map(|m| m.uid())
            .map_err(|e| elf_err("E_PCC_CACHE_IO", format!("{e}")));
    }
    #[cfg(not(unix))]
    Ok(0)
}
pub fn create_unique_private_sandbox_root(parent: &Path, pfx: &str) -> R<Pb> {
    let (pid, mut b) = (std::process::id(), fs::DirBuilder::new());
    #[cfg(unix)]
    b.mode(0o700);
    for a in 0u64..MAX_DIR_ATT {
        let c = parent.join(format!(
            "{pfx}_{pid}_{}_{a}",
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        match b.create(&c) {
            Ok(()) => {
                set_mode_checked(&c, 0o700).inspect_err(|_| {
                    let _ = fs::remove_dir(&c);
                })?;
                return Ok(c);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => bail_elf!(E_TMP, "{}: {e}", c.display()),
        }
    }
    bail_elf!(E_TMP, "{}", parent.display())
}
