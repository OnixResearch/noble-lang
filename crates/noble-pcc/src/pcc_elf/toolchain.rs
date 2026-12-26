use super::{bytes_to_hex, elf_err, ElfRes as R, PccElfError as Pe};
use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core as tlc;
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
pub use tlc::{sha256_bytes, toolchain_consts::*};
use tlc::{
    ToolchainToolKind as Ttk, E_PCC_LEAN_UNANCHORED_PATH as E_UA, E_PCC_LEAN_UNAVAILABLE as E_UN,
    E_PCC_TEMP_IO as E_TMP,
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
ta!(S = String, SS = &'static str, H64 = [u8; 64], Env = ToolchainSearchEnv, Opt = LeanTrustOptions,
    Vlt = VerifiedLeanToolchain, Vik = VerifiedIndependentKernelTools);
fn er<T, E: Display>(r: Result<T, E>, c: SS, p: &Path) -> R<T> {
    r.map_err(|e| elf_err(c, format!("`{}`: {e}", p.display())))
}
fn te(e: tlc::ToolchainLoaderError, m: impl Into<S>) -> Pe {
    elf_err(e.code(), m)
}
fn anc(p: Pb, a: O<&str>, l: &str) -> R<Pb> {
    if let Some(x) = a {
        verify_nix_store_anchored_path(&p, x, l)
    } else {
        Ok(p)
    }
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
    {
        let pm = fs::Permissions::from_mode(m);
        er(fs::set_permissions(p, pm), E_TMP, p)?;
    }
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
        .env("PATH", pd.unwrap_or(Path::new("/usr/bin:/bin")))
        .env("HOME", h)
        .env("TMPDIR", t)
        .envs(tlc::SCRUBBED_LEAN_ENV_DEFAULTS);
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
    let b = tlc::norm_hex64(raw.as_bytes()).map_err(|e| te(e, flag))?;
    Ok(S::from_utf8(b.into()).unwrap_or_default())
}
pub fn resolve_portable_tool_path(tool: &str, exp: O<&Path>, sib: O<&Path>, env: &Env) -> Pb {
    let ne = |p: &Path| !p.as_os_str().is_empty();
    let bin = |d: &Path| d.join("bin").join(tool);
    if let Some(p) =
        exp.filter(|p| ne(p) && !(tool == "lean" && *p == Path::new(PINNED_LEAN_435_BINARY_PATH)))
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
    let m = tlc::anchor_path_mode(ps.as_bytes(), pb, PFX.as_bytes()).map_err(tl)?;
    let can = || er(fs::canonicalize(p), E_UA, p);
    if !m.is_relocated() {
        let c = can()?;
        tlc::check_canon_anchor(c.to_string_lossy().as_bytes(), m, pb).map_err(tl)?;
        return Ok(c);
    }
    let meta = |q: &Path| -> R<_> {
        let md = er(fs::symlink_metadata(q), E_UA, q)?;
        let t = md.file_type();
        #[cfg(unix)]
        let (u, pm) = (md.uid(), md.mode());
        #[cfg(not(unix))]
        let (u, pm) = (0, 0);
        let f = (t.is_symlink(), t.is_file(), t.is_dir());
        Ok(tlc::fs_node_meta(f.0, f.1, f.2, u, pm))
    };
    let (euid, m0) = (current_effective_uid()?, meta(p)?);
    let (mut abs, mut fm) = (p.to_path_buf(), m0);
    if !p.is_absolute() {
        abs = can()?;
        fm = meta(&abs)?;
    }
    let mut anc_m = vec![];
    #[cfg(unix)]
    for d in abs.ancestors().skip(1) {
        anc_m.push(meta(d)?);
    }
    tlc::check_reloc_chain(ps.as_bytes(), euid, lbl.ends_with(".so"), m0, fm, &anc_m)
        .map_err(tl)?;
    Ok(abs)
}
fn dig(p: &Path, k: Ttk, exp: O<[O<H64>; 2]>, u: bool) -> R<(S, S)> {
    let (c, (pb, ps)) = (k.code(), PINS[k.index()]);
    let me = |e: Pe| elf_err(c, e.message);
    let b3 = hash_file_blake3_hex(p).map_err(me)?;
    let sha = if tlc::ct_slice_eq_64(b3.as_bytes(), pb.as_bytes()) {
        ps.into()
    } else {
        hash_file_sha256_hex(p).map_err(me)?
    };
    let (act, pin) = ([&b3, &sha].map(S::as_bytes), [pb, ps].map(str::as_bytes));
    tlc::verify_toolchain_pin_policy(k, act, exp, pin, u)
        .map_err(|e| elf_err(c, format!("{} {}", k.label(), e.pin_tag())))?;
    Ok((b3, sha))
}
fn sib_so(ps: &[O<&Path>], k: Ttk, exp: [O<H64>; 2], a: O<SS>, u: bool) -> R<(O<Pb>, S, S)> {
    let (so, pin, mut ex) = (k.label(), exp.iter().any(O::is_some), vec![]);
    let mut d = (S::new(), S::new());
    let sub = |p: &Path| p.parent()?.parent().map(|r| r.join("lib/lean").join(so));
    for c in ps.iter().flatten().filter_map(|p| sub(p)) {
        if c.exists() && !ex.contains(&c) {
            ex.push(c);
        }
    }
    if ex.is_empty() {
        ensure_elf!(!pin, k.code(), "{so}");
        return Ok((None, d.0, d.1));
    }
    for lp in &ex[..if pin { ex.len() } else { 1 }] {
        let r = dig(lp, k, Some(exp), u);
        d = if pin { r? } else { r.unwrap_or_default() };
    }
    Ok((Some(anc(ex.swap_remove(0), a, so)?), d.0, d.1))
}
pub fn resolve_and_verify_lean_toolchain(lb: &Path, t: &Opt) -> R<Vlt> {
    resolve_and_verify_lean_toolchain_with_env(lb, t, &Env::default())
}
pub fn resolve_and_verify_lean_toolchain_with_env(lb: &Path, t: &Opt, env: &Env) -> R<Vlt> {
    use Ttk::*;
    let res = resolve_portable_tool_path("lean", Some(lb), None, env);
    let unp = t.allow_unpinned_lean;
    ensure_elf!(res.exists(), E_UN, "{}", res.display());
    let opts = [
        &t.expected_lean_blake3,
        &t.expected_lean_sha256,
        &t.expected_libleanshared_blake3,
        &t.expected_libleanshared_sha256,
    ]
    .map(|o| o.as_deref().map(str::as_bytes));
    let pre = tlc::lean_pre_plan(unp, opts, [0, 1, 2].map(|i| PINS[i].0.as_bytes()))
        .map_err(|e| te(e, "hash"))?;
    let l = dig(&res, LeanBin, Some(pre.lean_exp()), unp)?;
    let post = tlc::lean_post_plan(&pre, l.0.as_bytes());
    let (ap, canon) = (post.apfx(PFX), fs::canonicalize(&res).ok());
    let s = sib_so(
        &[Some(res.as_path()), canon.as_deref()],
        LibLeanShared,
        post.lib_exp(),
        ap,
        unp,
    )?;
    let lb_out = anc(res, ap, "lean")?;
    let i = sib_so(
        &[Some(lb_out.as_path())],
        LibInitShared,
        post.init_exp(),
        post.init_apfx(PFX),
        unp,
    )?;
    Ok(Vlt::mk(
        lb_out,
        l.0,
        l.1,
        s.1,
        s.2,
        i.1,
        i.2,
        s.0,
        i.0,
        ap.is_some(),
    ))
}
pub fn resolve_and_verify_independent_kernel_tools_with_env(
    lb: &Path,
    t: &Opt,
    env: &Env,
) -> R<Vik> {
    use Ttk::*;
    let unp = t.allow_unpinned_lean;
    let vt = |k: Ttk| -> R<(Pb, S, S)> {
        let nm = k.label();
        let p = resolve_portable_tool_path(nm, None, Some(lb), env);
        ensure_elf!(p.is_file(), k.code(), "{}", p.display());
        let (b3, sha) = dig(&p, k, None, unp)?;
        Ok((anc(p, (!unp).then_some(PFX), nm)?, b3, sha))
    };
    let (a, b) = (vt(LeanExport)?, vt(NanodaBin)?);
    let (c, d) = (vt(ConRon)?, vt(LeanCheckerParanoid)?);
    Ok(Vik::mk(
        a.0, b.0, c.0, d.0, a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2,
    ))
}
pub fn current_effective_uid() -> R<u32> {
    #[cfg(unix)]
    {
        let st = fs::read("/proc/self/status").ok();
        if let Some(u) = st.as_deref().and_then(tlc::proc_status_euid) {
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
    for a in 0u64..16 {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let c = parent.join(format!("{pfx}_{pid}_{seq}_{a}"));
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
