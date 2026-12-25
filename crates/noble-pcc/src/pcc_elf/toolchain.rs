use super::{bytes_to_hex, elf_err, ElfRes};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _, PermissionsExt as _};
use std::{
    collections::BTreeMap,
    fmt::Display,
    fs,
    num::Wrapping as W,
    path::{Path, PathBuf as Pb},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};
include!(concat!(env!("OUT_DIR"), "/verifier_pins.rs"));
pub const NOBLE_TOOLCHAIN_DIR_ENV: SS = "NOBLE_TOOLCHAIN_DIR";
pub const DEFAULT_PROOF_DIR: SS = "verification/gpu-lower/proofs";
pub const DEFAULT_LEAN_TIMEOUT_MS: u64 = 30_000;
macro_rules! cs {
    ($($n:ident = $v:expr),+ $(,)?) => { $(const $n: SS = $v;)+ };
}
cs!(
    E_UA = "E_PCC_LEAN_UNANCHORED_PATH",
    E_UN = "E_PCC_LEAN_UNAVAILABLE",
    E_IND = "E_PCC_INDEPENDENT_KERNEL_FAILED",
    E_TMP = "E_PCC_TEMP_IO",
    PFX435 = PINNED_LEAN_435_STORE_PREFIX,
    NIX = "/nix/store/"
);
static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);
type S = String;
type SS = &'static str;
type O<T> = Option<T>;
type Env = ToolchainSearchEnv;
type Opt = LeanTrustOptions;
type Vlt = VerifiedLeanToolchain;
type Vik = VerifiedIndependentKernelTools;
fn er<T, E: Display>(r: Result<T, E>, c: SS, p: &Path) -> ElfRes<T> {
    r.map_err(|e| elf_err(c, format!("`{}`: {e}", p.display())))
}
macro_rules! pstruct {
    ($(#[$m:meta])* $n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* pub struct $n { $($(pub $f: $t,)+)+ }
    };
}
pstruct!(#[derive(Clone, Debug, Default, PartialEq, Eq)] LeanTrustOptions {
    expected_lean_blake3, expected_libleanshared_blake3, expected_lean_sha256,
        expected_libleanshared_sha256, expected_source_closure: O<S>;
    allow_unpinned_lean, allow_unpinned_semantics, require_pinned_oleans,
        allow_unpinned_base_cache: bool;
    expected_olean_blake3: BTreeMap<S, S>;
});
pstruct!(#[derive(Clone, Debug, Default, PartialEq, Eq)] ToolchainSearchEnv {
    toolchain_dir: O<Pb>;
    path_dirs: Vec<Pb>;
});
pstruct!(#[derive(Clone, Debug, PartialEq, Eq)] VerifiedLeanToolchain {
    lean_bin: Pb;
    lean_binary_blake3, lean_binary_sha256, libleanshared_blake3, libleanshared_sha256,
        libinit_shared_blake3, libinit_shared_sha256: S;
    libleanshared_path, libinit_shared_path: O<Pb>;
    nix_store_anchored: bool;
});
pstruct!(#[derive(Clone, Debug, PartialEq, Eq)] VerifiedIndependentKernelTools {
    leanexport_bin, nanoda_bin, con_ron_bin, leanchecker_paranoid_bin: Pb;
    leanexport_blake3, leanexport_sha256, nanoda_blake3, nanoda_sha256,
        con_ron_blake3, con_ron_sha256, leanchecker_paranoid_blake3,
        leanchecker_paranoid_sha256: S;
});
#[cfg(unix)]
pub fn set_mode_checked(p: &Path, m: u32) -> ElfRes<()> {
    er(
        fs::set_permissions(p, fs::Permissions::from_mode(m)),
        E_TMP,
        p,
    )
}
#[cfg(not(unix))]
pub fn set_mode_checked(_: &Path, _: u32) -> ElfRes<()> {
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
    c.current_dir(cwd)
        .env_clear()
        .env(
            "PATH",
            lb.parent()
                .map_or_else(|| "/usr/bin:/bin".into(), |d| d.display().to_string()),
        )
        .env("HOME", h)
        .env("TMPDIR", t)
        .env("LANG", "C.UTF-8")
        .env("LEAN_ABORT_ON_PANIC", "1");
    if let Some(sr) = lb.parent().and_then(Path::parent) {
        c.env("LEAN_SYSROOT", sr);
    }
    if !lp.is_empty() {
        if let Ok(j) = std::env::join_paths(lp.iter().copied()) {
            c.env("LEAN_PATH", j);
        }
    }
}
const fn rt(n: u128, e: u32) -> u32 {
    let (mut a, mut b) = (0u128, 1 << 36);
    while a < b {
        let m = (a + b + 1) / 2;
        if m.pow(e) <= n << (32 * e) {
            a = m;
        } else {
            b = m - 1;
        }
    }
    a as u32
}
const SHA_HK: ([u32; 8], [u32; 64]) = {
    let (mut h, mut k, mut p, mut i) = ([0; 8], [0; 64], 2u128, 0);
    while i < 64 {
        let mut d = 2;
        while d * d <= p && p % d != 0 {
            d += 1;
        }
        if d * d > p {
            k[i] = rt(p, 3);
            if i < 8 {
                h[i] = rt(p, 2);
            }
            i += 1;
        }
        p += 1;
    }
    (h, k)
};
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let (mut h, mut out, r) = (SHA_HK.0.map(W), [0u8; 32], |x: W<u32>, a, b, c| {
        W(x.0.rotate_right(a) ^ x.0.rotate_right(b) ^ x.0.rotate_right(c))
    });
    let (rem, mut t) = (data.chunks_exact(64).remainder(), [0u8; 128]);
    let n = if rem.len() < 56 { 64 } else { 128 };
    t[..rem.len()].copy_from_slice(rem);
    t[rem.len()] = 0x80;
    t[n - 8..n].copy_from_slice(&(data.len() as u64).wrapping_mul(8).to_be_bytes());
    for blk in data.chunks_exact(64).chain(t[..n].chunks_exact(64)) {
        let mut w = [W(0u32); 64];
        for (i, c) in blk.chunks_exact(4).enumerate() {
            w[i] = W(u32::from_be_bytes([c[0], c[1], c[2], c[3]]));
        }
        for i in 16..64 {
            let (a, b) = (w[i - 15], w[i - 2]);
            w[i] = w[i - 16]
                + (W(a.0.rotate_right(7) ^ a.0.rotate_right(18)) ^ (a >> 3))
                + w[i - 7]
                + (W(b.0.rotate_right(17) ^ b.0.rotate_right(19)) ^ (b >> 10));
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let t1 = hh + r(e, 6, 11, 25) + ((e & f) ^ ((!e) & g)) + W(SHA_HK.1[i]) + w[i];
            let t2 = r(a, 2, 13, 22) + ((a & b) ^ (a & c) ^ (b & c));
            (hh, g, f, e, d, c, b, a) = (g, f, e, d + t1, c, b, a, t1 + t2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst += add;
        }
    }
    for (i, w) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&w.0.to_be_bytes());
    }
    out
}
pub fn sha256_hex(data: &[u8]) -> S {
    bytes_to_hex(&sha256_bytes(data))
}
pub fn hash_file_blake3_hex(p: &Path) -> ElfRes<S> {
    let mut h = blake3::Hasher::new();
    er(
        h.update_reader(&mut er(fs::File::open(p), E_UN, p)?),
        E_UN,
        p,
    )?;
    Ok(h.finalize().to_hex().to_string())
}
pub fn hash_file_sha256_hex(p: &Path) -> ElfRes<S> {
    Ok(sha256_hex(&er(fs::read(p), E_UN, p)?))
}
pub fn normalize_hash_64_hex(raw: &str, flag: &str) -> ElfRes<S> {
    let t = raw.trim().to_ascii_lowercase();
    ensure_elf!(
        t.len() == 64 && t.bytes().all(|b| b.is_ascii_hexdigit()),
        "E_USAGE",
        "{flag}"
    );
    Ok(t)
}
pub fn resolve_portable_tool_path(tool: &str, exp: O<&Path>, sib: O<&Path>, env: &Env) -> Pb {
    let ne = |p: &Path| !p.as_os_str().is_empty();
    if let Some(p) =
        exp.filter(|p| ne(p) && !(tool == "lean" && *p == Path::new(PINNED_LEAN_435_BINARY_PATH)))
    {
        return p.into();
    }
    if let Some(d) = env.toolchain_dir.as_deref().filter(|d| ne(d)) {
        return d.join("bin").join(tool);
    }
    let ex = |p: &Pb| p.symlink_metadata().is_ok();
    sib.and_then(Path::parent)
        .map(|d| d.join(tool))
        .filter(ex)
        .or_else(|| {
            env.path_dirs
                .iter()
                .filter(|d| ne(d))
                .map(|d| d.join(tool))
                .find(ex)
        })
        .unwrap_or_else(|| Path::new(PFX435).join("bin").join(tool))
}
pub fn resolve_default_lean_bin(env: &Env) -> Pb {
    resolve_portable_tool_path("lean", None, None, env)
}
fn verify_relocated(path: &Path, lbl: &str) -> ElfRes<Pb> {
    let reg = |p: &Path| -> ElfRes<fs::Metadata> {
        let m = er(fs::symlink_metadata(p), E_UA, p)?;
        let ft = m.file_type();
        ensure_elf!(!ft.is_symlink() && ft.is_file(), E_UA, "{lbl}");
        Ok(m)
    };
    ensure_elf!(
        !path
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir)),
        E_UA,
        "`..`"
    );
    reg(path)?;
    let abs = if path.is_absolute() {
        path.into()
    } else {
        er(fs::canonicalize(path), E_UA, path)?
    };
    let fm = reg(&abs)?;
    #[cfg(unix)]
    {
        let (euid, sd, mut d, mut cur) = (
            current_effective_uid()?,
            if lbl.ends_with(".so") { 3usize } else { 2 },
            0usize,
            abs.parent(),
        );
        let own = |u| u == 0 || u == euid;
        ensure_elf!((fm.mode() & 0o022) == 0 && own(fm.uid()), E_UA, "{lbl}");
        while let Some(dir) = cur {
            d += 1;
            let dm = er(fs::symlink_metadata(dir), E_UA, dir)?;
            let (ft, uid, md) = (dm.file_type(), dm.uid(), dm.mode());
            ensure_elf!(
                !ft.is_symlink()
                    && ft.is_dir()
                    && own(uid)
                    && ((md & 0o022) == 0 || (d > sd && uid == 0 && (md & 0o1000) != 0)),
                E_UA,
                "{}",
                dir.display()
            );
            cur = dir.parent();
        }
    }
    Ok(abs)
}
pub fn verify_nix_store_anchored_path(p: &Path, pfx: &str, lbl: &str) -> ElfRes<Pb> {
    let (i435, s) = (pfx == PFX435, p.to_string_lossy());
    if i435 && !s.starts_with(NIX) {
        return verify_relocated(p, lbl);
    }
    let req = if i435 { NIX } else { pfx };
    ensure_elf!(s.starts_with(req), E_UA, "{lbl}");
    let canon = er(fs::canonicalize(p), E_UA, p)?;
    ensure_elf!(canon.to_string_lossy().starts_with(req), E_UA, "{lbl}");
    Ok(canon)
}
fn verify_digests(
    p: &Path,
    lbl: &str,
    code: SS,
    eb3: O<&str>,
    esha: O<&str>,
    pb3: &str,
    psha: &str,
) -> ElfRes<(S, S)> {
    let me = |e: super::PccElfError| elf_err(code, e.message);
    let b3 = hash_file_blake3_hex(p).map_err(me)?;
    let sha = if b3 == pb3 {
        psha.into()
    } else {
        hash_file_sha256_hex(p).map_err(me)?
    };
    for (act, exp_o) in [(&b3, eb3), (&sha, esha)] {
        if let Some(exp) = exp_o {
            ensure_elf!(act == exp, code, "{lbl}");
        }
    }
    Ok((b3, sha))
}
fn verify_sibling_so(
    paths: &[&Path],
    so: &str,
    code: SS,
    eb3: O<&str>,
    esha: O<&str>,
    pb3: &str,
    psha: &str,
    anchor: O<&str>,
) -> ElfRes<(O<Pb>, S, S)> {
    let mut ex = vec![];
    for p in paths {
        if let Some(c) = p
            .parent()
            .and_then(Path::parent)
            .map(|r| r.join("lib/lean").join(so))
            .filter(|c| c.exists() && !ex.contains(c))
        {
            ex.push(c);
        }
    }
    let (pin, mut vb3, mut vsha) = (eb3.is_some() || esha.is_some(), S::new(), S::new());
    if ex.is_empty() {
        ensure_elf!(!pin, code, "{so}");
        return Ok((None, vb3, vsha));
    }
    for lp in if pin { &ex[..] } else { &ex[..1] } {
        let r = verify_digests(lp, so, code, eb3, esha, pb3, psha);
        (vb3, vsha) = if pin { r? } else { r.unwrap_or_default() };
    }
    let f = ex.swap_remove(0);
    Ok((
        Some(match anchor {
            Some(pfx) => verify_nix_store_anchored_path(&f, pfx, so)?,
            None => f,
        }),
        vb3,
        vsha,
    ))
}
pub fn resolve_and_verify_lean_toolchain(lb: &Path, t: &Opt) -> ElfRes<Vlt> {
    resolve_and_verify_lean_toolchain_with_env(lb, t, &Env::default())
}
pub fn resolve_and_verify_lean_toolchain_with_env(lb: &Path, t: &Opt, env: &Env) -> ElfRes<Vlt> {
    let (res, unp, pb3, sb3p, ib3p) = (
        resolve_portable_tool_path("lean", Some(lb), None, env),
        t.allow_unpinned_lean,
        PINNED_LEAN_435_BINARY_BLAKE3,
        PINNED_LIBLEANSHARED_435_BLAKE3,
        PINNED_LIBINIT_SHARED_435_BLAKE3,
    );
    let oh = |v: &O<S>, fl| {
        v.as_deref()
            .map(|e| normalize_hash_64_hex(e, &format!("--expected-{fl}")))
            .transpose()
    };
    ensure_elf!(res.exists(), E_UN, "{}", res.display());
    let (els, elbs) = (
        oh(&t.expected_lean_sha256, "lean-sha256")?,
        oh(&t.expected_libleanshared_sha256, "libleanshared-sha256")?,
    );
    let (el0, es0) = (&t.expected_lean_blake3, &t.expected_lean_sha256);
    let elb = oh(el0, "lean-blake3")?.or_else(|| (els.is_none() && !unp).then(|| pb3.into()));
    let (lb3, lsha) = verify_digests(
        &res,
        "lean",
        "E_PCC_LEAN_BINARY_MISMATCH",
        elb.as_deref(),
        els.as_deref(),
        pb3,
        PINNED_LEAN_435_BINARY_SHA256,
    )?;
    let u435 = (el0.is_none() && es0.is_none()) || lb3 == pb3;
    let (apfx, p435) = (
        (!unp).then_some(if u435 { PFX435 } else { NIX }),
        !unp && u435,
    );
    let elbb = oh(&t.expected_libleanshared_blake3, "libleanshared-blake3")?
        .or_else(|| (elbs.is_none() && p435).then(|| sb3p.into()));
    let canon = fs::canonicalize(&res).ok();
    let mut cands = vec![res.as_path()];
    cands.extend(canon.as_deref());
    let (sp, sb3, ssha) = verify_sibling_so(
        &cands,
        "libleanshared.so",
        "E_PCC_LIBLEANSHARED_MISMATCH",
        elbb.as_deref(),
        elbs.as_deref(),
        sb3p,
        PINNED_LIBLEANSHARED_435_SHA256,
        apfx,
    )?;
    let lean_bin = match apfx {
        Some(pfx) => verify_nix_store_anchored_path(&res, pfx, "lean")?,
        None => res,
    };
    let (ip, ib3, isha) = verify_sibling_so(
        &[lean_bin.as_path()],
        "libInit_shared.so",
        "E_PCC_LIBINIT_SHARED_MISMATCH",
        p435.then_some(ib3p),
        None,
        ib3p,
        PINNED_LIBINIT_SHARED_435_SHA256,
        p435.then_some(PFX435),
    )?;
    Ok(Vlt {
        lean_bin,
        lean_binary_blake3: lb3,
        lean_binary_sha256: lsha,
        libleanshared_path: sp,
        libleanshared_blake3: sb3,
        libleanshared_sha256: ssha,
        libinit_shared_path: ip,
        libinit_shared_blake3: ib3,
        libinit_shared_sha256: isha,
        nix_store_anchored: apfx.is_some(),
    })
}
pub fn resolve_and_verify_independent_kernel_tools_with_env(
    lb: &Path,
    t: &Opt,
    env: &Env,
) -> ElfRes<Vik> {
    let unp = t.allow_unpinned_lean;
    let vt = |nm: &str, eb3: &str, esha: &str| -> ElfRes<(Pb, S, S)> {
        let p = resolve_portable_tool_path(nm, None, Some(lb), env);
        ensure_elf!(p.is_file(), E_IND, "{}", p.display());
        let (b3, sha) = verify_digests(&p, nm, E_IND, (!unp).then_some(eb3), None, eb3, esha)?;
        Ok((
            if unp {
                p
            } else {
                verify_nix_store_anchored_path(&p, PFX435, nm)?
            },
            b3,
            sha,
        ))
    };
    let (a, b, c, d) = (
        vt(
            "leanexport",
            PINNED_LEANEXPORT_435_BLAKE3,
            PINNED_LEANEXPORT_435_SHA256,
        )?,
        vt(
            "nanoda_bin",
            PINNED_NANODA_435_BLAKE3,
            PINNED_NANODA_435_SHA256,
        )?,
        vt(
            "con-ron",
            PINNED_CON_RON_435_BLAKE3,
            PINNED_CON_RON_435_SHA256,
        )?,
        vt(
            "leanchecker-paranoid",
            PINNED_LEANCHECKER_PARANOID_435_BLAKE3,
            PINNED_LEANCHECKER_PARANOID_435_SHA256,
        )?,
    );
    Ok(Vik {
        leanexport_bin: a.0,
        leanexport_blake3: a.1,
        leanexport_sha256: a.2,
        nanoda_bin: b.0,
        nanoda_blake3: b.1,
        nanoda_sha256: b.2,
        con_ron_bin: c.0,
        con_ron_blake3: c.1,
        con_ron_sha256: c.2,
        leanchecker_paranoid_bin: d.0,
        leanchecker_paranoid_blake3: d.1,
        leanchecker_paranoid_sha256: d.2,
    })
}
#[cfg(unix)]
pub fn current_effective_uid() -> ElfRes<u32> {
    if let Some(Ok(u)) = fs::read_to_string("/proc/self/status").ok().and_then(|st| {
        st.lines()
            .find_map(|l| l.strip_prefix("Uid:"))?
            .split_whitespace()
            .nth(1)
            .map(str::parse::<u32>)
    }) {
        return Ok(u);
    }
    fs::metadata("/proc/self")
        .map(|m| m.uid())
        .map_err(|e| elf_err("E_PCC_CACHE_IO", format!("{e}")))
}
#[cfg(not(unix))]
pub fn current_effective_uid() -> ElfRes<u32> {
    Ok(0)
}
pub fn create_unique_private_sandbox_root(parent: &Path, pfx: &str) -> ElfRes<Pb> {
    for a in 0u64..16 {
        let (cand, mut b) = (
            parent.join(format!(
                "{pfx}_{}_{}_{a}",
                std::process::id(),
                TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
            )),
            fs::DirBuilder::new(),
        );
        #[cfg(unix)]
        b.mode(0o700);
        match b.create(&cand) {
            Ok(()) => {
                set_mode_checked(&cand, 0o700).inspect_err(|_| {
                    let _ = fs::remove_dir(&cand);
                })?;
                return Ok(cand);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => bail_elf!(E_TMP, "{}: {e}", cand.display()),
        }
    }
    bail_elf!(E_TMP, "{}", parent.display())
}
