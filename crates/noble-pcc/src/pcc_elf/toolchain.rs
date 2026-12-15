//! Pinned Lean 4.35.0 & Independent Triple-Kernel Toolchain Verification,
//! Scrubbed Process Environment, Pure-Safe FIPS 180-4 SHA-256, and Exclusive `0o700` Sandboxes.

use std::collections::BTreeMap;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use super::{bytes_to_hex, elf_err, PccElfError};

pub const DEFAULT_LEAN_BIN: &str = "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean";
pub const PINNED_LEAN_435_BINARY_PATH: &str = DEFAULT_LEAN_BIN;
pub const NOBLE_TOOLCHAIN_DIR_ENV: &str = "NOBLE_TOOLCHAIN_DIR";
/// Compiled-in Nix store fallback prefix for the pinned Lean 4.35.0 release toolchain closure.
pub const PINNED_LEAN_435_STORE_PREFIX: &str = "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/";
/// Primary BLAKE3-256 pins for the Lean 4.35.0 verifier toolchain closure (enforced by default).
pub const PINNED_LEAN_435_BINARY_BLAKE3: &str = "5207829387ba5b34576b0f558535ba239d4c5df5dedf78362f563e4da15961cf";
pub const PINNED_LIBLEANSHARED_435_BLAKE3: &str = "2f28e96803da9aeab54aa07c680e713ffef2d035dff45a42a109487279913fcc";
pub const PINNED_LIBINIT_SHARED_435_BLAKE3: &str = "f8a0209f2bdd738f170e855cef837e4a78d39e427b82bdd885f53c48573df01e";
pub const PINNED_LEANEXPORT_435_BLAKE3: &str = "c5ba6c7e39749e762a15da058986e721774aa0606202a4ef889cad0c12650b70";
pub const PINNED_NANODA_435_BLAKE3: &str = "9b860d9e30bd76204c63772c5a779a6e35a9562b079da3561a960dcad4269983";
pub const PINNED_CON_RON_435_BLAKE3: &str = "0a43f56c7a3ab6094e8ae02ccaa5fb140946572a625bd1c304a69124b3f7ccd8";
pub const PINNED_LEANCHECKER_PARANOID_435_BLAKE3: &str = "92540a60e67f5aae979eb8b3dff18d79fd4d6dd5b7d199aaf5853d70c0469c7c";
/// Legacy SHA-256 compatibility pins for the Lean 4.35.0 verifier toolchain closure.
pub const PINNED_LEAN_435_BINARY_SHA256: &str = "f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c";
pub const PINNED_LIBLEANSHARED_435_SHA256: &str = "efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4";
pub const PINNED_LIBINIT_SHARED_435_SHA256: &str = "7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350";
pub const PINNED_LEANEXPORT_435_SHA256: &str = "beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f";
pub const PINNED_NANODA_435_SHA256: &str = "42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770";
pub const PINNED_CON_RON_435_SHA256: &str = "6a546cccd55ca70f1b1337baaa1424fab6a98542491b09ab816fcb7b6882db73";
pub const PINNED_LEANCHECKER_PARANOID_435_SHA256: &str = "ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea";
pub const DEFAULT_PROOF_DIR: &str = "verification/gpu-lower/proofs";
pub const DEFAULT_LEAN_TIMEOUT_MS: u64 = 30_000;

pub(super) static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Cryptographic trust-root options enforced before spawning Lean or trusting cached `.olean`s.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanTrustOptions {
    /// Primary optional override for expected 64-hex BLAKE3 of `lean`.
    pub expected_lean_blake3: Option<String>,
    /// Primary optional override for expected 64-hex BLAKE3 of sibling `libleanshared.so`.
    pub expected_libleanshared_blake3: Option<String>,
    /// Legacy optional override for expected 64-hex SHA-256 of `lean`.
    pub expected_lean_sha256: Option<String>,
    /// Legacy optional override for expected 64-hex SHA-256 of sibling `libleanshared.so`.
    pub expected_libleanshared_sha256: Option<String>,
    /// Explicit opt-in to bypass default pinned Lean 4.35 binary/lib verification (default: `false`).
    pub allow_unpinned_lean: bool,
    /// Explicit opt-in to bypass compiled-in semantics closure pinning (`trust_model = "unpinned-dev"`).
    pub allow_unpinned_semantics: bool,
    /// Optional expected 64-hex BLAKE3 digest of the Lean semantics source closure.
    pub expected_source_closure: Option<String>,
    /// Optional explicit per-module `.olean` BLAKE3 pins (`mod_name -> 64-hex`).
    pub expected_olean_blake3: BTreeMap<String, String>,
    /// When `true`, refuses any cached `.olean` without an explicit BLAKE3 pin.
    pub require_pinned_oleans: bool,
    /// Explicit diagnostic opt-in for unpinned warm `--olean-dir` (always forbidden on `--register-store`).
    pub allow_unpinned_base_cache: bool,
}

/// Explicit shell-captured toolchain environment (FCIS: zero ambient `std::env` reads in core).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ToolchainSearchEnv {
    pub toolchain_dir: Option<PathBuf>,
    pub path_dirs: Vec<PathBuf>,
}

/// Verified Lean 4.35 toolchain closure (BLAKE3-primary + legacy SHA-256 compatibility).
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

/// Verified pinned independent Lean kernel replay tools (BLAKE3-primary + legacy SHA-256 compat).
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

/// Renders raw `.text` machine bytes as a Lean `List UInt8` literal.
pub fn emit_lean_byte_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", items.join(", "))
}

fn minimal_lean_env_path(lean_bin: &Path) -> String {
    lean_bin
        .parent()
        .map(|d| d.display().to_string())
        .unwrap_or_else(|| "/usr/bin:/bin".to_string())
}

#[cfg(unix)]
pub fn set_mode_checked(path: &Path, mode: u32) -> Result<(), PccElfError> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        elf_err("E_PCC_TEMP_IO", format!("failed setting permissions 0o{mode:o} on `{}`: {e}", path.display()))
    })
}

#[cfg(not(unix))]
pub fn set_mode_checked(_path: &Path, _mode: u32) -> Result<(), PccElfError> {
    Ok(())
}

/// Applies a minimal scrubbed child environment (`env_clear()` + minimal `PATH`/`HOME`/`TMPDIR`/`LANG`/`LEAN_SYSROOT`/`LEAN_PATH`).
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
        .env("PATH", minimal_lean_env_path(lean_bin))
        .env("HOME", home)
        .env("TMPDIR", tmp)
        .env("LANG", "C.UTF-8")
        .env("LEAN_ABORT_ON_PANIC", "1");
    if let Some(sysroot) = lean_bin.parent().and_then(|p| p.parent()) {
        cmd.env("LEAN_SYSROOT", sysroot);
    }
    if !lean_path_dirs.is_empty() {
        if let Ok(joined) = std::env::join_paths(lean_path_dirs.iter().copied()) {
            cmd.env("LEAN_PATH", joined);
        }
    }
}

pub fn apply_scrubbed_lean_env(
    cmd: &mut Command,
    lean_bin: &Path,
    cwd: &Path,
    home: &Path,
    tmp: &Path,
    olean_dir: Option<&Path>,
) {
    match olean_dir {
        Some(dir) => apply_scrubbed_lean_env_with_paths(cmd, lean_bin, cwd, home, tmp, &[dir]),
        None => apply_scrubbed_lean_env_with_paths(cmd, lean_bin, cwd, home, tmp, &[]),
    }
}

/// Pure safe Rust (`#![forbid(unsafe_code)]`, zero external deps) FIPS 180-4 SHA-256.
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let compress = |state: &mut [u32; 8], block: &[u8]| {
        let mut w = [0u32; 64];
        for (i, c) in block.chunks_exact(4).take(16).enumerate() {
            w[i] = u32::from_be_bytes([c[0], c[1], c[2], c[3]]);
        }
        for i in 16usize..64 {
            let (a, b) = (w[i.saturating_sub(15)], w[i.saturating_sub(2)]);
            let s0 = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
            let s1 = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
            w[i] = w[i.saturating_sub(16)].wrapping_add(s0).wrapping_add(w[i.saturating_sub(7)]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let t1 = hh.wrapping_add(s1).wrapping_add((e & f) ^ ((!e) & g)).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
            (hh, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (dst, add) in state.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    };
    let mut chunks = data.chunks_exact(64);
    for chunk in &mut chunks { compress(&mut h, chunk); }
    let rem = chunks.remainder();
    let total_tail: usize = if rem.len().saturating_add(9) <= 64 { 64 } else { 128 };
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    tail[total_tail.saturating_sub(8)..total_tail].copy_from_slice(&(data.len() as u64).wrapping_mul(8).to_be_bytes());
    compress(&mut h, &tail[0..64]);
    if total_tail == 128 { compress(&mut h, &tail[64..128]); }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i.saturating_mul(4)..i.saturating_add(1).saturating_mul(4)].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn sha256_hex(data: &[u8]) -> String { bytes_to_hex(&sha256_bytes(data)) }

pub fn hash_file_blake3_hex(path: &Path) -> Result<String, PccElfError> {
    let mut f = fs::File::open(path).map_err(|e| elf_err("E_PCC_LEAN_UNAVAILABLE", format!("failed opening `{}` for BLAKE3 verification: {e}", path.display())))?;
    let mut h = blake3::Hasher::new();
    h.update_reader(&mut f).map_err(|e| elf_err("E_PCC_LEAN_UNAVAILABLE", format!("failed reading `{}` for BLAKE3 verification: {e}", path.display())))?;
    Ok(h.finalize().to_hex().to_string())
}

pub fn hash_file_sha256_hex(path: &Path) -> Result<String, PccElfError> {
    let bytes = fs::read(path)
        .map_err(|e| elf_err("E_PCC_LEAN_UNAVAILABLE", format!("failed reading `{}` for SHA-256 verification: {e}", path.display())))?;
    Ok(sha256_hex(&bytes))
}

pub fn normalize_hash_64_hex(raw: &str, flag_name: &str) -> Result<String, PccElfError> {
    let trimmed = raw.trim().to_ascii_lowercase();
    ensure_elf!(trimmed.len() == 64 && trimmed.bytes().all(|b| b.is_ascii_hexdigit()), "E_USAGE", "invalid {flag_name} `{raw}` (expected 64 lowercase/uppercase hex characters)");
    Ok(trimmed)
}

/// Parses `--expected-olean-blake3 <ModA=hex,ModB=hex,...>` into a canonical map.
pub fn parse_expected_olean_blake3_csv(raw: &str) -> Result<BTreeMap<String, String>, PccElfError> {
    let mut entries = Vec::with_capacity(raw.split(',').count());
    for item in raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let Some((mod_name, hex)) = item.split_once('=') else { bail_elf!("E_USAGE", "invalid --expected-olean-blake3 entry `{item}` (expected `<Module>=<64-hex>`)"); };
        let m = mod_name.trim();
        ensure_elf!(!m.is_empty() && m.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.'), "E_USAGE", "invalid module name `{m}` in --expected-olean-blake3");
        entries.push((m.to_string(), normalize_hash_64_hex(hex, "--expected-olean-blake3")?));
    }
    let map: BTreeMap<String, String> = entries.into_iter().collect();
    ensure_elf!(!map.is_empty(), "E_USAGE", "--expected-olean-blake3 requires at least one `<Module>=<64-hex>` pair");
    Ok(map)
}

/// Resolves a pinned Lean 4.35 toolchain binary in strict precedence order:
/// explicit path -> `$NOBLE_TOOLCHAIN_DIR/bin/<tool>` -> sibling of `lean` -> `PATH` -> Nix fallback.
pub fn resolve_portable_tool_path(tool_name: &str, explicit: Option<&Path>, sibling_lean: Option<&Path>, env: &ToolchainSearchEnv) -> PathBuf {
    if let Some(p) = explicit.filter(|p| !(p.as_os_str().is_empty() || (tool_name == "lean" && *p == Path::new(PINNED_LEAN_435_BINARY_PATH)))) {
        return p.to_path_buf();
    }
    if let Some(dir) = env.toolchain_dir.as_deref().filter(|d| !d.as_os_str().is_empty()) {
        return dir.join("bin").join(tool_name);
    }
    if let Some(sib) = sibling_lean.and_then(Path::parent).map(|d| d.join(tool_name)).filter(|p| p.symlink_metadata().is_ok()) {
        return sib;
    }
    if let Some(found) = env.path_dirs.iter().filter(|d| !d.as_os_str().is_empty()).map(|d| d.join(tool_name)).find(|p| p.symlink_metadata().is_ok()) {
        return found;
    }
    Path::new(PINNED_LEAN_435_STORE_PREFIX).join("bin").join(tool_name)
}

pub fn resolve_default_lean_bin(env: &ToolchainSearchEnv) -> PathBuf {
    resolve_portable_tool_path("lean", None, None, env)
}

fn resolve_lean_executable_path(lean_bin: &Path, env: &ToolchainSearchEnv) -> Result<PathBuf, PccElfError> {
    let cand = resolve_portable_tool_path("lean", Some(lean_bin), None, env);
    ensure_elf!(cand.exists(), "E_PCC_LEAN_UNAVAILABLE", "Lean executable `{}` does not exist", cand.display());
    Ok(cand)
}

fn sibling_lean_lib_path(lean_bin: &Path, filename: &str) -> Option<PathBuf> {
    lean_bin.parent().and_then(|d| d.parent()).map(|p| p.join("lib").join("lean").join(filename))
}

fn verify_hygienic_relocated_tool_path(path: &Path, label: &str) -> Result<PathBuf, PccElfError> {
    ensure_elf!(!path.components().any(|c| matches!(c, std::path::Component::ParentDir)), "E_PCC_LEAN_UNANCHORED_PATH", "refusing {label} `{}` with `..`", path.display());
    let raw_meta = fs::symlink_metadata(path).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("stat {label} `{}`: {e}", path.display())))?;
    ensure_elf!(!raw_meta.file_type().is_symlink() && raw_meta.file_type().is_file(), "E_PCC_LEAN_UNANCHORED_PATH", "refusing symlink/non-regular {label} `{}`", path.display());
    let abs = if path.is_absolute() { path.to_path_buf() } else {
        fs::canonicalize(path).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("canonicalize {label} `{}`: {e}", path.display())))?
    };
    let fmeta = fs::symlink_metadata(&abs).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("stat {label} `{}`: {e}", abs.display())))?;
    ensure_elf!(!fmeta.file_type().is_symlink() && fmeta.file_type().is_file(), "E_PCC_LEAN_UNANCHORED_PATH", "refusing symlink/non-regular {label} `{}`", abs.display());
    #[cfg(unix)]
    {
        let euid = current_effective_uid()?;
        ensure_elf!((fmeta.mode() & 0o022) == 0 && (fmeta.uid() == 0 || fmeta.uid() == euid), "E_PCC_LEAN_UNANCHORED_PATH", "refusing writable/foreign {label} `{}` (mode=0o{:o})", abs.display(), fmeta.mode() & 0o7777);
        let strict_depth: usize = if label.ends_with(".so") { 3 } else { 2 };
        let (mut depth, mut cur) = (0usize, abs.parent());
        while let Some(dir) = cur {
            depth = depth.saturating_add(1);
            let dm = fs::symlink_metadata(dir).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("stat ancestor `{}` for {label}: {e}", dir.display())))?;
            ensure_elf!(!dm.file_type().is_symlink() && dm.file_type().is_dir(), "E_PCC_LEAN_UNANCHORED_PATH", "refusing symlink/non-dir ancestor `{}` for {label}", dir.display());
            let sticky_root_ok = depth > strict_depth && dm.uid() == 0 && (dm.mode() & 0o1000) != 0;
            ensure_elf!((dm.uid() == 0 || dm.uid() == euid) && ((dm.mode() & 0o022) == 0 || sticky_root_ok), "E_PCC_LEAN_UNANCHORED_PATH", "refusing writable/foreign dir `{}` (mode=0o{:o}) for {label}", dir.display(), dm.mode() & 0o7777);
            cur = dir.parent();
        }
    }
    Ok(abs)
}

/// Verifies immutable `/nix/store/` anchoring OR (for content-addressed pinned 4.35 tools)
/// strict non-symlink, regular-file, non-group/world-writable directory hygiene.
pub fn verify_nix_store_anchored_path(path: &Path, expected_prefix: &str, label: &str) -> Result<PathBuf, PccElfError> {
    if expected_prefix == PINNED_LEAN_435_STORE_PREFIX {
        if path.to_string_lossy().starts_with("/nix/store/") {
            let canon = fs::canonicalize(path).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("failed canonicalizing {label} `{}`: {e}", path.display())))?;
            ensure_elf!(canon.to_string_lossy().starts_with("/nix/store/"), "E_PCC_LEAN_UNANCHORED_PATH", "refusing canonical {label} `{}` outside /nix/store/", canon.display());
            return Ok(canon);
        }
        return verify_hygienic_relocated_tool_path(path, label);
    }
    ensure_elf!(path.to_string_lossy().starts_with(expected_prefix), "E_PCC_LEAN_UNANCHORED_PATH", "refusing unanchored {label} path `{}` outside immutable Nix store prefix `{expected_prefix}`", path.display());
    let canon = fs::canonicalize(path)
        .map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("failed canonicalizing {label} path `{}` for Nix store anchoring: {e}", path.display())))?;
    ensure_elf!(canon.to_string_lossy().starts_with(expected_prefix), "E_PCC_LEAN_UNANCHORED_PATH", "refusing unanchored canonical {label} path `{}` (from `{}`) outside immutable Nix store prefix `{expected_prefix}`", canon.display(), path.display());
    Ok(canon)
}

fn verify_pinned_file_digests(
    path: &Path, label: &str, err_code: &str, exp_b3: Option<&str>, exp_sha: Option<&str>, pinned_b3: &str, pinned_sha: &str,
) -> Result<(String, String), PccElfError> {
    let actual_b3 = hash_file_blake3_hex(path).map_err(|e| elf_err(err_code, e.message))?;
    if let Some(expected) = exp_b3 {
        ensure_elf!(actual_b3 == expected, err_code, "refusing unauthenticated {label} `{}`: BLAKE3 {actual_b3} != pinned expected {expected}", path.display());
    }
    let actual_sha = if actual_b3 == pinned_b3 { pinned_sha.to_string() } else { hash_file_sha256_hex(path).map_err(|e| elf_err(err_code, e.message))? };
    if let Some(expected) = exp_sha {
        ensure_elf!(actual_sha == expected, err_code, "refusing unauthenticated {label} `{}`: SHA-256 {actual_sha} != expected {expected}", path.display());
    }
    Ok((actual_b3, actual_sha))
}

pub fn resolve_and_verify_lean_toolchain(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<VerifiedLeanToolchain, PccElfError> {
    resolve_and_verify_lean_toolchain_with_env(lean_bin, trust, &ToolchainSearchEnv::default())
}

pub fn resolve_and_verify_lean_toolchain_with_env(lean_bin: &Path, trust: &LeanTrustOptions, env: &ToolchainSearchEnv) -> Result<VerifiedLeanToolchain, PccElfError> {
    let resolved = resolve_lean_executable_path(lean_bin, env)?;
    let exp_lean_b3 = if let Some(e) = &trust.expected_lean_blake3 { Some(normalize_hash_64_hex(e, "--expected-lean-blake3")?) }
        else if trust.expected_lean_sha256.is_none() && !trust.allow_unpinned_lean { Some(PINNED_LEAN_435_BINARY_BLAKE3.to_string()) } else { None };
    let exp_lean_sha = trust.expected_lean_sha256.as_deref().map(|e| normalize_hash_64_hex(e, "--expected-lean-sha256")).transpose()?;
    let (lean_binary_blake3, lean_binary_sha256) = verify_pinned_file_digests(
        &resolved, "Lean binary", "E_PCC_LEAN_BINARY_MISMATCH", exp_lean_b3.as_deref(), exp_lean_sha.as_deref(), PINNED_LEAN_435_BINARY_BLAKE3, PINNED_LEAN_435_BINARY_SHA256,
    )?;

    let using_pinned_435 = (trust.expected_lean_blake3.is_none() && trust.expected_lean_sha256.is_none()) || lean_binary_blake3 == PINNED_LEAN_435_BINARY_BLAKE3;
    let exp_lib_b3 = if let Some(e) = &trust.expected_libleanshared_blake3 { Some(normalize_hash_64_hex(e, "--expected-libleanshared-blake3")?) }
        else if trust.expected_libleanshared_sha256.is_none() && !trust.allow_unpinned_lean && using_pinned_435 { Some(PINNED_LIBLEANSHARED_435_BLAKE3.to_string()) } else { None };
    let exp_lib_sha = trust.expected_libleanshared_sha256.as_deref().map(|e| normalize_hash_64_hex(e, "--expected-libleanshared-sha256")).transpose()?;

    let mut candidate_lib_paths: Vec<PathBuf> = sibling_lean_lib_path(&resolved, "libleanshared.so").into_iter().collect();
    if let Some(canon_sib) = fs::canonicalize(&resolved).ok().and_then(|c| sibling_lean_lib_path(&c, "libleanshared.so")) {
        if !candidate_lib_paths.iter().any(|p| p == &canon_sib) { candidate_lib_paths.push(canon_sib); }
    }
    let existing_libs: Vec<PathBuf> = candidate_lib_paths.iter().filter(|p| p.exists()).cloned().collect();

    let (libleanshared_path, libleanshared_blake3, libleanshared_sha256) = if exp_lib_b3.is_some() || exp_lib_sha.is_some() {
        if existing_libs.is_empty() {
            let searched = candidate_lib_paths.iter().map(|p| p.display().to_string()).collect::<Vec<_>>().join(", ");
            bail_elf!("E_PCC_LIBLEANSHARED_MISMATCH", "refusing Lean binary `{}`: sibling `../lib/lean/libleanshared.so` missing (searched: [{searched}])", resolved.display());
        }
        let (mut vb3, mut vsha) = (String::new(), String::new());
        for lib_path in &existing_libs {
            (vb3, vsha) = verify_pinned_file_digests(lib_path, "sibling libleanshared.so", "E_PCC_LIBLEANSHARED_MISMATCH", exp_lib_b3.as_deref(), exp_lib_sha.as_deref(), PINNED_LIBLEANSHARED_435_BLAKE3, PINNED_LIBLEANSHARED_435_SHA256)?;
        }
        (existing_libs.into_iter().next(), vb3, vsha)
    } else if let Some(first_lib) = existing_libs.into_iter().next() {
        let (b3, sha) = verify_pinned_file_digests(&first_lib, "sibling libleanshared.so", "E_PCC_LIBLEANSHARED_MISMATCH", None, None, PINNED_LIBLEANSHARED_435_BLAKE3, PINNED_LIBLEANSHARED_435_SHA256).unwrap_or_default();
        (Some(first_lib), b3, sha)
    } else {
        (None, String::new(), String::new())
    };

    let (final_lean_bin, final_lib_path, nix_store_anchored) = if !trust.allow_unpinned_lean {
        let prefix = if using_pinned_435 { PINNED_LEAN_435_STORE_PREFIX } else { "/nix/store/" };
        let anchored_lean = verify_nix_store_anchored_path(&resolved, prefix, "lean")?;
        let anchored_lib = libleanshared_path.as_deref().map(|lp| verify_nix_store_anchored_path(lp, prefix, "libleanshared.so")).transpose()?;
        (anchored_lean, anchored_lib, true)
    } else {
        (resolved, libleanshared_path, false)
    };

    let (libinit_shared_path, libinit_shared_blake3, libinit_shared_sha256) = if !trust.allow_unpinned_lean && using_pinned_435 {
        let init_path = sibling_lean_lib_path(&final_lean_bin, "libInit_shared.so")
            .ok_or_else(|| elf_err("E_PCC_LIBINIT_SHARED_MISMATCH", format!("refusing Lean binary `{}`: unable to resolve sibling ../lib/lean/libInit_shared.so", final_lean_bin.display())))?;
        ensure_elf!(init_path.exists(), "E_PCC_LIBINIT_SHARED_MISMATCH", "refusing Lean binary `{}`: sibling `{}` missing (expected BLAKE3 {PINNED_LIBINIT_SHARED_435_BLAKE3})", final_lean_bin.display(), init_path.display());
        let anchored_init = verify_nix_store_anchored_path(&init_path, PINNED_LEAN_435_STORE_PREFIX, "libInit_shared.so")?;
        let (b3, sha) = verify_pinned_file_digests(&anchored_init, "sibling libInit_shared.so", "E_PCC_LIBINIT_SHARED_MISMATCH", Some(PINNED_LIBINIT_SHARED_435_BLAKE3), None, PINNED_LIBINIT_SHARED_435_BLAKE3, PINNED_LIBINIT_SHARED_435_SHA256)?;
        (Some(anchored_init), b3, sha)
    } else if let Some(init_path) = sibling_lean_lib_path(&final_lean_bin, "libInit_shared.so").filter(|p| p.exists()) {
        let (b3, sha) = verify_pinned_file_digests(&init_path, "sibling libInit_shared.so", "E_PCC_LIBINIT_SHARED_MISMATCH", None, None, PINNED_LIBINIT_SHARED_435_BLAKE3, PINNED_LIBINIT_SHARED_435_SHA256).unwrap_or_default();
        (Some(init_path), b3, sha)
    } else {
        (None, String::new(), String::new())
    };

    Ok(VerifiedLeanToolchain {
        lean_bin: final_lean_bin, lean_binary_blake3, lean_binary_sha256,
        libleanshared_path: final_lib_path, libleanshared_blake3, libleanshared_sha256,
        libinit_shared_path, libinit_shared_blake3, libinit_shared_sha256, nix_store_anchored,
    })
}

pub fn resolve_and_verify_independent_kernel_tools(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<VerifiedIndependentKernelTools, PccElfError> {
    resolve_and_verify_independent_kernel_tools_with_env(lean_bin, trust, &ToolchainSearchEnv::default())
}

pub fn resolve_and_verify_independent_kernel_tools_with_env(lean_bin: &Path, trust: &LeanTrustOptions, env: &ToolchainSearchEnv) -> Result<VerifiedIndependentKernelTools, PccElfError> {
    let verify_tool = |name: &str, expected_b3: &str, expected_sha: &str| -> Result<(PathBuf, String, String), PccElfError> {
        let p = resolve_portable_tool_path(name, None, Some(lean_bin), env);
        ensure_elf!(p.is_file(), "E_PCC_INDEPENDENT_KERNEL_FAILED", "missing required independent kernel tool `{}`", p.display());
        let exp_b3 = (!trust.allow_unpinned_lean).then_some(expected_b3);
        let (actual_b3, actual_sha) = verify_pinned_file_digests(&p, name, "E_PCC_INDEPENDENT_KERNEL_FAILED", exp_b3, None, expected_b3, expected_sha)?;
        let out_path = if !trust.allow_unpinned_lean { verify_nix_store_anchored_path(&p, PINNED_LEAN_435_STORE_PREFIX, name)? } else { p };
        Ok((out_path, actual_b3, actual_sha))
    };
    let (leanexport_bin, leanexport_blake3, leanexport_sha256) = verify_tool("leanexport", PINNED_LEANEXPORT_435_BLAKE3, PINNED_LEANEXPORT_435_SHA256)?;
    let (nanoda_bin, nanoda_blake3, nanoda_sha256) = verify_tool("nanoda_bin", PINNED_NANODA_435_BLAKE3, PINNED_NANODA_435_SHA256)?;
    let (con_ron_bin, con_ron_blake3, con_ron_sha256) = verify_tool("con-ron", PINNED_CON_RON_435_BLAKE3, PINNED_CON_RON_435_SHA256)?;
    let (leanchecker_paranoid_bin, leanchecker_paranoid_blake3, leanchecker_paranoid_sha256) = verify_tool("leanchecker-paranoid", PINNED_LEANCHECKER_PARANOID_435_BLAKE3, PINNED_LEANCHECKER_PARANOID_435_SHA256)?;
    Ok(VerifiedIndependentKernelTools {
        leanexport_bin, leanexport_blake3, leanexport_sha256, nanoda_bin, nanoda_blake3, nanoda_sha256,
        con_ron_bin, con_ron_blake3, con_ron_sha256, leanchecker_paranoid_bin, leanchecker_paranoid_blake3, leanchecker_paranoid_sha256,
    })
}

/// Returns the current process effective UID using pure safe Rust (`#![forbid(unsafe_code)]`).
#[cfg(unix)]
pub fn current_effective_uid() -> Result<u32, PccElfError> {
    if let Ok(status) = fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("Uid:") {
                if let Some(Ok(euid)) = rest.split_whitespace().nth(1).map(str::parse::<u32>) {
                    return Ok(euid);
                }
            }
        }
    }
    fs::metadata("/proc/self").map(|m| m.uid())
        .map_err(|e| elf_err("E_PCC_CACHE_IO", format!("unable to determine current effective UID: {e}")))
}

#[cfg(not(unix))]
pub fn current_effective_uid() -> Result<u32, PccElfError> { Ok(0) }

fn create_private_0700_dir_raw(dir: &Path) -> std::io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(dir)
}

fn finalize_private_0700_dir(dir: &Path) -> Result<(), PccElfError> {
    if let Err(err) = set_mode_checked(dir, 0o700) {
        let _ = fs::remove_dir(dir).is_err();
        return Err(err);
    }
    Ok(())
}

/// Exclusively creates a brand-new private `0o700` sandbox directory (NEVER reuses existing paths).
pub fn create_exclusive_private_sandbox_dir(dir: &Path) -> Result<(), PccElfError> {
    create_private_0700_dir_raw(dir).map_err(|e| {
        let prefix = if e.kind() == std::io::ErrorKind::AlreadyExists {
            "refusing pre-existing path/symlink while exclusively creating private 0700 sandbox dir"
        } else {
            "failed exclusively creating private 0700 sandbox dir"
        };
        elf_err("E_PCC_TEMP_IO", format!("{prefix} {}: {e}", dir.display()))
    })?;
    finalize_private_0700_dir(dir)
}

/// Creates a brand-new exclusive private `0o700` sandbox root under `parent` using a unique nonce.
pub fn create_unique_private_sandbox_root(parent: &Path, prefix: &str) -> Result<PathBuf, PccElfError> {
    let pid = std::process::id();
    for attempt in 0u64..16 {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!("{prefix}_{pid}_{seq}_{attempt}"));
        match create_private_0700_dir_raw(&candidate) {
            Ok(()) => { finalize_private_0700_dir(&candidate)?; return Ok(candidate); }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => bail_elf!("E_PCC_TEMP_IO", "failed exclusively creating private 0700 sandbox root {}: {e}", candidate.display()),
        }
    }
    bail_elf!("E_PCC_TEMP_IO", "exhausted unique nonce attempts creating exclusive private 0700 sandbox root under {}", parent.display());
}
