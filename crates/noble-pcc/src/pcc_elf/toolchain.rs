use super::{bytes_to_hex, elf_err, PccElfError};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _, PermissionsExt as _};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};
include!(concat!(env!("OUT_DIR"), "/verifier_pins.rs"));
pub const NOBLE_TOOLCHAIN_DIR_ENV: &str = "NOBLE_TOOLCHAIN_DIR";
pub const DEFAULT_PROOF_DIR: &str = "verification/gpu-lower/proofs";
pub const DEFAULT_LEAN_TIMEOUT_MS: u64 = 30_000;
static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanTrustOptions {
    pub expected_lean_blake3: Option<String>,
    pub expected_libleanshared_blake3: Option<String>,
    pub expected_lean_sha256: Option<String>,
    pub expected_libleanshared_sha256: Option<String>,
    pub allow_unpinned_lean: bool,
    pub allow_unpinned_semantics: bool,
    pub expected_source_closure: Option<String>,
    pub expected_olean_blake3: BTreeMap<String, String>,
    pub require_pinned_oleans: bool,
    pub allow_unpinned_base_cache: bool,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ToolchainSearchEnv {
    pub toolchain_dir: Option<PathBuf>,
    pub path_dirs: Vec<PathBuf>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLeanToolchain {
    pub lean_bin: PathBuf,
    pub lean_binary_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_path: Option<PathBuf>,
    pub libleanshared_blake3: String,
    pub libleanshared_sha256: String,
    pub libinit_shared_path: Option<PathBuf>,
    pub libinit_shared_blake3: String,
    pub libinit_shared_sha256: String,
    pub nix_store_anchored: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedIndependentKernelTools {
    pub leanexport_bin: PathBuf,
    pub leanexport_blake3: String,
    pub leanexport_sha256: String,
    pub nanoda_bin: PathBuf,
    pub nanoda_blake3: String,
    pub nanoda_sha256: String,
    pub con_ron_bin: PathBuf,
    pub con_ron_blake3: String,
    pub con_ron_sha256: String,
    pub leanchecker_paranoid_bin: PathBuf,
    pub leanchecker_paranoid_blake3: String,
    pub leanchecker_paranoid_sha256: String,
}
#[cfg(unix)]
pub fn set_mode_checked(p: &Path, m: u32) -> Result<(), PccElfError> {
    fs::set_permissions(p, fs::Permissions::from_mode(m)).map_err(|e| {
        elf_err(
            "E_PCC_TEMP_IO",
            format!("chmod 0o{m:o} `{}`: {e}", p.display()),
        )
    })
}
#[cfg(not(unix))]
pub fn set_mode_checked(_p: &Path, _m: u32) -> Result<(), PccElfError> {
    Ok(())
}
pub fn apply_scrubbed_lean_env_with_paths(
    cmd: &mut Command,
    lean_bin: &Path,
    cwd: &Path,
    home: &Path,
    tmp: &Path,
    lean_path_dirs: &[&Path],
) {
    cmd.current_dir(cwd)
        .env_clear()
        .env(
            "PATH",
            lean_bin
                .parent()
                .map_or_else(|| "/usr/bin:/bin".into(), |d| d.display().to_string()),
        )
        .env("HOME", home)
        .env("TMPDIR", tmp)
        .env("LANG", "C.UTF-8")
        .env("LEAN_ABORT_ON_PANIC", "1");
    if let Some(sysroot) = lean_bin.parent().and_then(Path::parent) {
        cmd.env("LEAN_SYSROOT", sysroot);
    }
    if !lean_path_dirs.is_empty() {
        if let Ok(j) = std::env::join_paths(lean_path_dirs.iter().copied()) {
            cmd.env("LEAN_PATH", j);
        }
    }
}
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let (mut h, mut out, compress) = (
        [
            0x6a09e667u32,
            0xbb67ae85,
            0x3c6ef372,
            0xa54ff53a,
            0x510e527f,
            0x9b05688c,
            0x1f83d9ab,
            0x5be0cd19,
        ],
        [0u8; 32],
        |st: &mut [u32; 8], blk: &[u8]| {
            let mut w = [0u32; 64];
            for (i, c) in blk.chunks_exact(4).take(16).enumerate() {
                w[i] = u32::from_be_bytes([c[0], c[1], c[2], c[3]]);
            }
            for i in 16..64 {
                let (a, b) = (w[i - 15], w[i - 2]);
                w[i] = w[i - 16]
                    .wrapping_add(a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3))
                    .wrapping_add(w[i - 7])
                    .wrapping_add(b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10));
            }
            let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *st;
            for i in 0..64 {
                let (t1, t2) = (
                    hh.wrapping_add(e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25))
                        .wrapping_add((e & f) ^ ((!e) & g))
                        .wrapping_add(K[i])
                        .wrapping_add(w[i]),
                    (a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22))
                        .wrapping_add((a & b) ^ (a & c) ^ (b & c)),
                );
                (hh, g, f, e, d, c, b, a) =
                    (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
            }
            for (dst, add) in st.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
                *dst = dst.wrapping_add(add);
            }
        },
    );
    let mut chunks = data.chunks_exact(64);
    for ch in &mut chunks {
        compress(&mut h, ch);
    }
    let (rem, mut tail) = (chunks.remainder(), [0u8; 128]);
    let tlen = if rem.len() + 9 <= 64 { 64 } else { 128 };
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    tail[tlen - 8..tlen].copy_from_slice(&(data.len() as u64).wrapping_mul(8).to_be_bytes());
    for blk in tail[..tlen].chunks_exact(64) {
        compress(&mut h, blk);
    }
    for (i, w) in h.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&w.to_be_bytes());
    }
    out
}
pub fn sha256_hex(data: &[u8]) -> String {
    bytes_to_hex(&sha256_bytes(data))
}
pub fn hash_file_blake3_hex(p: &Path) -> Result<String, PccElfError> {
    let mut h = blake3::Hasher::new();
    h.update_reader(&mut fs::File::open(p).map_err(|e| {
        elf_err(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("open `{}`: {e}", p.display()),
        )
    })?)
    .map_err(|e| {
        elf_err(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("read `{}`: {e}", p.display()),
        )
    })?;
    Ok(h.finalize().to_hex().to_string())
}
pub fn hash_file_sha256_hex(p: &Path) -> Result<String, PccElfError> {
    Ok(sha256_hex(&fs::read(p).map_err(|e| {
        elf_err(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("read `{}`: {e}", p.display()),
        )
    })?))
}
pub fn normalize_hash_64_hex(raw: &str, flag: &str) -> Result<String, PccElfError> {
    let t = raw.trim().to_ascii_lowercase();
    ensure_elf!(
        t.len() == 64 && t.bytes().all(|b| b.is_ascii_hexdigit()),
        "E_USAGE",
        "invalid {flag} `{raw}`"
    );
    Ok(t)
}
pub fn resolve_portable_tool_path(
    tool: &str,
    explicit: Option<&Path>,
    sibling_lean: Option<&Path>,
    env: &ToolchainSearchEnv,
) -> PathBuf {
    if let Some(p) = explicit.filter(|p| {
        !(p.as_os_str().is_empty()
            || (tool == "lean" && *p == Path::new(PINNED_LEAN_435_BINARY_PATH)))
    }) {
        return p.to_path_buf();
    }
    if let Some(d) = env
        .toolchain_dir
        .as_deref()
        .filter(|d| !d.as_os_str().is_empty())
    {
        return d.join("bin").join(tool);
    }
    sibling_lean
        .and_then(Path::parent)
        .map(|d| d.join(tool))
        .filter(|p| p.symlink_metadata().is_ok())
        .or_else(|| {
            env.path_dirs
                .iter()
                .filter(|d| !d.as_os_str().is_empty())
                .map(|d| d.join(tool))
                .find(|p| p.symlink_metadata().is_ok())
        })
        .unwrap_or_else(|| {
            Path::new(PINNED_LEAN_435_STORE_PREFIX)
                .join("bin")
                .join(tool)
        })
}
pub fn resolve_default_lean_bin(env: &ToolchainSearchEnv) -> PathBuf {
    resolve_portable_tool_path("lean", None, None, env)
}
fn verify_hygienic_relocated_tool_path(path: &Path, label: &str) -> Result<PathBuf, PccElfError> {
    let (ua, chk_reg) = (
        |m: String| elf_err("E_PCC_LEAN_UNANCHORED_PATH", m),
        |p: &Path| -> Result<fs::Metadata, PccElfError> {
            let m = fs::symlink_metadata(p).map_err(|e| {
                elf_err(
                    "E_PCC_LEAN_UNANCHORED_PATH",
                    format!("stat {label} `{}`: {e}", p.display()),
                )
            })?;
            ensure_elf!(
                !m.file_type().is_symlink() && m.file_type().is_file(),
                "E_PCC_LEAN_UNANCHORED_PATH",
                "refusing symlink/non-regular {label} `{}`",
                p.display()
            );
            Ok(m)
        },
    );
    ensure_elf!(
        !path
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir)),
        "E_PCC_LEAN_UNANCHORED_PATH",
        "refusing {label} `{}` with `..`",
        path.display()
    );
    let _ = chk_reg(path)?;
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        fs::canonicalize(path)
            .map_err(|e| ua(format!("canonicalize {label} `{}`: {e}", path.display())))?
    };
    let fmeta = chk_reg(&abs)?;
    #[cfg(unix)]
    {
        let (euid, strict_d, mut d, mut cur) = (
            current_effective_uid()?,
            if label.ends_with(".so") { 3usize } else { 2 },
            0usize,
            abs.parent(),
        );
        ensure_elf!(
            (fmeta.mode() & 0o022) == 0 && (fmeta.uid() == 0 || fmeta.uid() == euid),
            "E_PCC_LEAN_UNANCHORED_PATH",
            "refusing writable/foreign {label} `{}`",
            abs.display()
        );
        while let Some(dir) = cur {
            d += 1;
            let dm = fs::symlink_metadata(dir)
                .map_err(|e| ua(format!("stat ancestor `{}`: {e}", dir.display())))?;
            ensure_elf!(
                !dm.file_type().is_symlink()
                    && dm.file_type().is_dir()
                    && (dm.uid() == 0 || dm.uid() == euid)
                    && ((dm.mode() & 0o022) == 0
                        || (d > strict_d && dm.uid() == 0 && (dm.mode() & 0o1000) != 0)),
                "E_PCC_LEAN_UNANCHORED_PATH",
                "refusing unsafe dir `{}`",
                dir.display()
            );
            cur = dir.parent();
        }
    }
    Ok(abs)
}
pub fn verify_nix_store_anchored_path(
    path: &Path,
    expected_prefix: &str,
    label: &str,
) -> Result<PathBuf, PccElfError> {
    if expected_prefix == PINNED_LEAN_435_STORE_PREFIX
        && !path.to_string_lossy().starts_with("/nix/store/")
    {
        return verify_hygienic_relocated_tool_path(path, label);
    }
    let req = if expected_prefix == PINNED_LEAN_435_STORE_PREFIX {
        "/nix/store/"
    } else {
        expected_prefix
    };
    ensure_elf!(
        path.to_string_lossy().starts_with(req),
        "E_PCC_LEAN_UNANCHORED_PATH",
        "unanchored {label} `{}` outside `{req}`",
        path.display()
    );
    let canon = fs::canonicalize(path).map_err(|e| {
        elf_err(
            "E_PCC_LEAN_UNANCHORED_PATH",
            format!("canonicalize {label} `{}`: {e}", path.display()),
        )
    })?;
    ensure_elf!(
        canon.to_string_lossy().starts_with(req),
        "E_PCC_LEAN_UNANCHORED_PATH",
        "canonical {label} `{}` outside `{req}`",
        canon.display()
    );
    Ok(canon)
}
fn verify_pinned_file_digests(
    path: &Path,
    label: &str,
    err_code: &str,
    exp_b3: Option<&str>,
    exp_sha: Option<&str>,
    pinned_b3: &str,
    pinned_sha: &str,
) -> Result<(String, String), PccElfError> {
    let b3 = hash_file_blake3_hex(path).map_err(|e| elf_err(err_code, e.message))?;
    let sha = if b3 == pinned_b3 {
        pinned_sha.into()
    } else {
        hash_file_sha256_hex(path).map_err(|e| elf_err(err_code, e.message))?
    };
    for (alg, act, exp_opt) in [("BLAKE3", &b3, exp_b3), ("SHA-256", &sha, exp_sha)] {
        if let Some(exp) = exp_opt {
            ensure_elf!(
                act == exp,
                err_code,
                "unauthenticated {label} `{}`: {alg} {act} != {exp}",
                path.display()
            );
        }
    }
    Ok((b3, sha))
}
fn verify_sibling_so(
    lean_paths: &[&Path],
    so_name: &str,
    err_code: &str,
    exp_b3: Option<&str>,
    exp_sha: Option<&str>,
    pin_b3: &str,
    pin_sha: &str,
    anchor_pfx: Option<&str>,
) -> Result<(Option<PathBuf>, String, String), PccElfError> {
    let mut existing = Vec::new();
    for p in lean_paths {
        if let Some(c) = p
            .parent()
            .and_then(Path::parent)
            .map(|r| r.join("lib").join("lean").join(so_name))
            .filter(|c| c.exists() && !existing.contains(c))
        {
            existing.push(c);
        }
    }
    let (label, pinned, mut vb3, mut vsha) = (
        format!("sibling {so_name}"),
        exp_b3.is_some() || exp_sha.is_some(),
        String::new(),
        String::new(),
    );
    if existing.is_empty() {
        ensure_elf!(!pinned, err_code, "missing {label}");
        return Ok((None, vb3, vsha));
    }
    if pinned {
        for lp in &existing {
            (vb3, vsha) =
                verify_pinned_file_digests(lp, &label, err_code, exp_b3, exp_sha, pin_b3, pin_sha)?;
        }
    } else {
        (vb3, vsha) =
            verify_pinned_file_digests(&existing[0], &label, err_code, None, None, pin_b3, pin_sha)
                .unwrap_or_default();
    }
    let first = existing.swap_remove(0);
    Ok((
        Some(match anchor_pfx {
            Some(pfx) => verify_nix_store_anchored_path(&first, pfx, so_name)?,
            None => first,
        }),
        vb3,
        vsha,
    ))
}
pub fn resolve_and_verify_lean_toolchain(
    lean_bin: &Path,
    trust: &LeanTrustOptions,
) -> Result<VerifiedLeanToolchain, PccElfError> {
    resolve_and_verify_lean_toolchain_with_env(lean_bin, trust, &ToolchainSearchEnv::default())
}
pub fn resolve_and_verify_lean_toolchain_with_env(
    lean_bin: &Path,
    trust: &LeanTrustOptions,
    env: &ToolchainSearchEnv,
) -> Result<VerifiedLeanToolchain, PccElfError> {
    let (resolved, opt_hex) = (
        resolve_portable_tool_path("lean", Some(lean_bin), None, env),
        |v: &Option<String>, fl| {
            v.as_deref()
                .map(|e| normalize_hash_64_hex(e, fl))
                .transpose()
        },
    );
    ensure_elf!(
        resolved.exists(),
        "E_PCC_LEAN_UNAVAILABLE",
        "Lean executable `{}` does not exist",
        resolved.display()
    );
    let (exp_lean_sha, exp_lib_sha) = (
        opt_hex(&trust.expected_lean_sha256, "--expected-lean-sha256")?,
        opt_hex(
            &trust.expected_libleanshared_sha256,
            "--expected-libleanshared-sha256",
        )?,
    );
    let exp_lean_b3 =
        opt_hex(&trust.expected_lean_blake3, "--expected-lean-blake3")?.or_else(|| {
            (exp_lean_sha.is_none() && !trust.allow_unpinned_lean)
                .then(|| PINNED_LEAN_435_BINARY_BLAKE3.into())
        });
    let (lean_binary_blake3, lean_binary_sha256) = verify_pinned_file_digests(
        &resolved,
        "Lean binary",
        "E_PCC_LEAN_BINARY_MISMATCH",
        exp_lean_b3.as_deref(),
        exp_lean_sha.as_deref(),
        PINNED_LEAN_435_BINARY_BLAKE3,
        PINNED_LEAN_435_BINARY_SHA256,
    )?;
    let using_435 = (trust.expected_lean_blake3.is_none() && trust.expected_lean_sha256.is_none())
        || lean_binary_blake3 == PINNED_LEAN_435_BINARY_BLAKE3;
    let (anchor_pfx, pin435) = (
        (!trust.allow_unpinned_lean).then_some(if using_435 {
            PINNED_LEAN_435_STORE_PREFIX
        } else {
            "/nix/store/"
        }),
        !trust.allow_unpinned_lean && using_435,
    );
    let exp_lib_b3 = opt_hex(
        &trust.expected_libleanshared_blake3,
        "--expected-libleanshared-blake3",
    )?
    .or_else(|| (exp_lib_sha.is_none() && pin435).then(|| PINNED_LIBLEANSHARED_435_BLAKE3.into()));
    let canon_lean = fs::canonicalize(&resolved).ok();
    let mut lean_cands = vec![resolved.as_path()];
    lean_cands.extend(canon_lean.as_deref());
    let (libleanshared_path, libleanshared_blake3, libleanshared_sha256) = verify_sibling_so(
        &lean_cands,
        "libleanshared.so",
        "E_PCC_LIBLEANSHARED_MISMATCH",
        exp_lib_b3.as_deref(),
        exp_lib_sha.as_deref(),
        PINNED_LIBLEANSHARED_435_BLAKE3,
        PINNED_LIBLEANSHARED_435_SHA256,
        anchor_pfx,
    )?;
    let final_lean = match anchor_pfx {
        Some(pfx) => verify_nix_store_anchored_path(&resolved, pfx, "lean")?,
        None => resolved,
    };
    let (libinit_shared_path, libinit_shared_blake3, libinit_shared_sha256) = verify_sibling_so(
        &[final_lean.as_path()],
        "libInit_shared.so",
        "E_PCC_LIBINIT_SHARED_MISMATCH",
        pin435.then_some(PINNED_LIBINIT_SHARED_435_BLAKE3),
        None,
        PINNED_LIBINIT_SHARED_435_BLAKE3,
        PINNED_LIBINIT_SHARED_435_SHA256,
        pin435.then_some(PINNED_LEAN_435_STORE_PREFIX),
    )?;
    Ok(VerifiedLeanToolchain {
        lean_bin: final_lean,
        lean_binary_blake3,
        lean_binary_sha256,
        libleanshared_path,
        libleanshared_blake3,
        libleanshared_sha256,
        libinit_shared_path,
        libinit_shared_blake3,
        libinit_shared_sha256,
        nix_store_anchored: anchor_pfx.is_some(),
    })
}
pub fn resolve_and_verify_independent_kernel_tools_with_env(
    lean_bin: &Path,
    trust: &LeanTrustOptions,
    env: &ToolchainSearchEnv,
) -> Result<VerifiedIndependentKernelTools, PccElfError> {
    let vt =
        |name: &str, eb3: &str, esha: &str| -> Result<(PathBuf, String, String), PccElfError> {
            let p = resolve_portable_tool_path(name, None, Some(lean_bin), env);
            ensure_elf!(
                p.is_file(),
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                "missing required tool `{}`",
                p.display()
            );
            let (b3, sha) = verify_pinned_file_digests(
                &p,
                name,
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                (!trust.allow_unpinned_lean).then_some(eb3),
                None,
                eb3,
                esha,
            )?;
            Ok((
                if !trust.allow_unpinned_lean {
                    verify_nix_store_anchored_path(&p, PINNED_LEAN_435_STORE_PREFIX, name)?
                } else {
                    p
                },
                b3,
                sha,
            ))
        };
    let [(leanexport_bin, leanexport_blake3, leanexport_sha256), (nanoda_bin, nanoda_blake3, nanoda_sha256), (con_ron_bin, con_ron_blake3, con_ron_sha256), (leanchecker_paranoid_bin, leanchecker_paranoid_blake3, leanchecker_paranoid_sha256)] =
        [
            (
                "leanexport",
                PINNED_LEANEXPORT_435_BLAKE3,
                PINNED_LEANEXPORT_435_SHA256,
            ),
            (
                "nanoda_bin",
                PINNED_NANODA_435_BLAKE3,
                PINNED_NANODA_435_SHA256,
            ),
            (
                "con-ron",
                PINNED_CON_RON_435_BLAKE3,
                PINNED_CON_RON_435_SHA256,
            ),
            (
                "leanchecker-paranoid",
                PINNED_LEANCHECKER_PARANOID_435_BLAKE3,
                PINNED_LEANCHECKER_PARANOID_435_SHA256,
            ),
        ]
        .map(|(n, b, s)| vt(n, b, s))
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?
        .try_into()
        .map_err(|_| elf_err("E_PCC_INDEPENDENT_KERNEL_FAILED", "tool count"))?;
    Ok(VerifiedIndependentKernelTools {
        leanexport_bin,
        leanexport_blake3,
        leanexport_sha256,
        nanoda_bin,
        nanoda_blake3,
        nanoda_sha256,
        con_ron_bin,
        con_ron_blake3,
        con_ron_sha256,
        leanchecker_paranoid_bin,
        leanchecker_paranoid_blake3,
        leanchecker_paranoid_sha256,
    })
}
#[cfg(unix)]
pub fn current_effective_uid() -> Result<u32, PccElfError> {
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
        .map_err(|e| elf_err("E_PCC_CACHE_IO", format!("unable to determine euid: {e}")))
}
#[cfg(not(unix))]
pub fn current_effective_uid() -> Result<u32, PccElfError> {
    Ok(0)
}
pub fn create_unique_private_sandbox_root(
    parent: &Path,
    prefix: &str,
) -> Result<PathBuf, PccElfError> {
    for attempt in 0u64..16 {
        let (cand, mut b) = (
            parent.join(format!(
                "{prefix}_{}_{}_{attempt}",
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
            Err(e) => bail_elf!(
                "E_PCC_TEMP_IO",
                "create sandbox root {}: {e}",
                cand.display()
            ),
        }
    }
    bail_elf!(
        "E_PCC_TEMP_IO",
        "exhausted nonce attempts under {}",
        parent.display()
    );
}
