//! Mutable Namespace Table (`noble-ns.json`) & Hash Propagation Tool (`propagate-hash`).
//!
//! Lives in untrusted `crates/noble-lower` (out of the `noble-pcc` verification TCB) because it is
//! a workspace-mutating developer utility rather than a read-only proof consumer.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`) preserving all confinement, owner-only permission,
//! atomic `O_NOFOLLOW` staging, workspace Dekker lock exclusion, strict JSON duplicate-key
//! rejection, and exact 64-hex hash invariants (Rounds 42–50).

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use noble_pcc::cli::cli_arg_val_checked;
use noble_pcc::pcc_elf::{current_effective_uid, PccElfError};
use crate::proof_scope::RefinementError;
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::canonical_store_lock_path;

pub const NAMESPACE_MANIFEST_SCHEMA: &str = "noble-namespace/v1";
pub const PROPAGATION_RECEIPT_SCHEMA: &str = "noble-hash-propagation/v1";
pub const PROPAGATION_RECEIPT_DOMAIN: &str = "noble-hash-propagation/v1";

pub const PROPAGATE_CONFINEMENT_MODEL: &str = "safe-rust-canonical-no-symlink-atomic-replace";
pub const PROPAGATE_WRITER_SERIALIZATION: &str = "advisory-workspace-lock+dekker-overlap-check+pre-stage-content-digest+pre-rename-inode-and-mode-check (requires cooperating writers; safe-Rust fs::rename is not kernel atomic CAS)";
pub const PROPAGATE_DEST_BYTES_DOMAIN: &str = "noble-propagate-dest-bytes/v1";
/// Sentinel filename passed to `PropagateWorkspaceLock::acquire` inside `root_canon` (`R50-P1-1`).
/// `canonical_store_lock_path` maps `<root_canon>/.noble-propagate-workspace` to
/// `<root_canon>/.noble-propagate-workspace.noble-store.lock`.
pub const PROPAGATE_WORKSPACE_LOCK_SENTINEL: &str = ".noble-propagate-workspace";
pub const PROPAGATE_WORKSPACE_LOCK_FILENAME: &str = ".noble-propagate-workspace.noble-store.lock";

pub const E_PROPAGATE_SYMLINK_FORBIDDEN: &str = "E_PROPAGATE_SYMLINK_FORBIDDEN";
pub const E_PROPAGATE_UNSAFE_PARENT_DIR: &str = "E_PROPAGATE_UNSAFE_PARENT_DIR";
pub const E_PROPAGATE_GROUP_ACCESS_WIDENING: &str = "E_PROPAGATE_GROUP_ACCESS_WIDENING";
pub const E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN: &str = "E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN";
pub const E_PROPAGATE_DEST_IDENTITY_CHANGED: &str = "E_PROPAGATE_DEST_IDENTITY_CHANGED";
pub const E_PROPAGATE_DEST_PERMS_CHANGED: &str = "E_PROPAGATE_DEST_PERMS_CHANGED";
pub const E_PROPAGATE_DEST_CONTENT_CHANGED: &str = "E_PROPAGATE_DEST_CONTENT_CHANGED";
pub const E_PROPAGATE_NOFOLLOW_UNSUPPORTED: &str = "E_PROPAGATE_NOFOLLOW_UNSUPPORTED";
pub const E_PROPAGATE_AMBIGUOUS_PATH: &str = "E_PROPAGATE_AMBIGUOUS_PATH";
pub const E_PROPAGATE_ABBREVIATED_HASH: &str = "E_PROPAGATE_ABBREVIATED_HASH";
pub const E_PROPAGATE_UNSUPPORTED_PLATFORM: &str = "E_PROPAGATE_UNSUPPORTED_PLATFORM";
pub const E_PROPAGATE_NS_OUTSIDE_WORKSPACE: &str = "E_PROPAGATE_NS_OUTSIDE_WORKSPACE";
pub const E_PROPAGATE_OVERLAPPING_WORKSPACE: &str = "E_PROPAGATE_OVERLAPPING_WORKSPACE";
pub const E_NS_SCHEMA_UNSUPPORTED: &str = "E_NS_SCHEMA_UNSUPPORTED";

static PROP_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Advisory exclusive workspace lockfile acquired via atomic `O_CREAT | O_EXCL` on
/// `<root_canon>/.noble-propagate-workspace.noble-store.lock` and removed unconditionally on `Drop`.
#[derive(Debug)]
struct PropagateWorkspaceLock {
    lock_path: PathBuf,
}

impl PropagateWorkspaceLock {
    fn acquire(
        dest_path: &Path,
        max_attempts: usize,
        backoff: Duration,
    ) -> Result<Self, RefinementError> {
        let (_canon_path, lock_path) = canonical_store_lock_path(dest_path)
            .map_err(|e| RefinementError::new("E_PCC_TEMP_IO", e.message))?;
        let pid = std::process::id();
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        for attempt in 0..max_attempts {
            match std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&lock_path)
            {
                Ok(mut f) => {
                    let _ = writeln!(f, "pid={pid} ts_ns={nanos}");
                    let _ = f.sync_all();
                    return Ok(Self { lock_path });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    if attempt + 1 < max_attempts {
                        std::thread::sleep(backoff);
                    }
                }
                Err(e) => {
                    return Err(RefinementError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed acquiring manifest lock {}: {e}", lock_path.display()),
                    ));
                }
            }
        }
        Err(RefinementError::new(
            "E_PCC_MANIFEST_LOCK_BUSY",
            format!(
                "manifest lock {} remained busy after {max_attempts} attempts",
                lock_path.display()
            ),
        ))
    }
}

impl Drop for PropagateWorkspaceLock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.lock_path);
    }
}

#[derive(Clone, Debug)]
pub struct PropagateHashArgs {
    pub ns_path: PathBuf,
    pub from_hash: String,
    pub to_hash: String,
    pub dir_path: PathBuf,
    pub apply: bool,
}

/// Strictly parse `propagate-hash` CLI arguments (`R47-P2-3`):
/// - Requires singleton `--ns`, `--from`, `--to`, `--dir` via `cli_arg_val_checked`.
/// - Accepts optional `--apply` OR `--dry-run` (defaulting to dry-run when omitted), rejecting
///   contradictory `--apply --dry-run`, duplicate boolean flags, or unknown/unexpected arguments
///   fail-closed with `E_USAGE`.
pub fn parse_propagate_hash_args(rest: &[String]) -> Result<PropagateHashArgs, PccElfError> {
    let mut has_apply = false;
    let mut has_dry_run = false;
    let mut i = 0usize;
    while i < rest.len() {
        match rest[i].as_str() {
            "--ns" | "--from" | "--to" | "--dir" => {
                // Value & singleton validation is enforced below via `cli_arg_val_checked`.
                i += 2;
            }
            "--apply" => {
                if has_apply {
                    return Err(PccElfError::new("E_USAGE", "duplicate flag --apply"));
                }
                has_apply = true;
                i += 1;
            }
            "--dry-run" => {
                if has_dry_run {
                    return Err(PccElfError::new("E_USAGE", "duplicate flag --dry-run"));
                }
                has_dry_run = true;
                i += 1;
            }
            other => {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("unknown or unexpected argument `{other}` for propagate-hash"),
                ));
            }
        }
    }
    if has_apply && has_dry_run {
        return Err(PccElfError::new(
            "E_USAGE",
            "propagate-hash cannot combine --apply and --dry-run",
        ));
    }
    let parse_req = |flag: &str, msg: &str| -> Result<String, PccElfError> {
        cli_arg_val_checked(rest, flag)?
            .ok_or_else(|| PccElfError::new("E_USAGE", msg))
    };
    let ns_path = PathBuf::from(parse_req("--ns", "propagate-hash requires --ns <NS.json>")?);
    let from_hash = parse_req("--from", "propagate-hash requires --from <H_OLD>")?;
    let to_hash = parse_req("--to", "propagate-hash requires --to <H_NEW>")?;
    let dir_path = PathBuf::from(parse_req("--dir", "propagate-hash requires --dir <DIR>")?);
    Ok(PropagateHashArgs {
        ns_path,
        from_hash,
        to_hash,
        dir_path,
        apply: has_apply,
    })
}

/// CLI entrypoint for `noble-lower propagate-hash` and `noble-lower refinement-store propagate-hash`.
pub fn run_propagate_hash_cli(rest: &[String]) {
    let pargs = match parse_propagate_hash_args(rest) {
        Ok(a) => a,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    match run_propagate_hash(&pargs) {
        Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
        Err(err) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
            );
            std::process::exit(1);
        }
    }
}

/// Validates and normalizes an exact 64-character BLAKE3 hex digest for `propagate-hash`
/// (`R48-P1-2`): fails closed with `E_PROPAGATE_ABBREVIATED_HASH` on any abbreviated (`< 64`),
/// overlong (`> 64`), or non-hex digest so hash propagation NEVER guesses ambiguous prefixes.
fn normalize_propagate_exact_64hex(raw: &str, label: &str) -> Result<String, RefinementError> {
    let trimmed = raw.trim();
    let stripped = trimmed.strip_prefix('#').unwrap_or(trimmed);
    if stripped.len() != 64 || !stripped.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(RefinementError::new(
            E_PROPAGATE_ABBREVIATED_HASH,
            format!(
                "{label} hash `{raw}` must be an exact 64-character ASCII hex BLAKE3 digest (optional leading `#`); abbreviated or malformed hashes are refused fail-closed"
            ),
        ));
    }
    Ok(stripped.to_ascii_lowercase())
}

// ---------------------------------------------------------------------------
// 3. Mutable Namespace Manifest (`noble-ns.json`) & `propagate-hash`
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NamespaceBinding {
    pub hash: String,
    #[serde(default)]
    pub history: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NamespaceManifest {
    pub schema: String,
    pub bindings: BTreeMap<String, NamespaceBinding>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NamespaceDiff {
    pub name: String,
    pub old_hash: String,
    pub new_hash: String,
    pub history_len_after: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FileSiteDiff {
    pub line: u32,
    pub col: u32,
    pub kind: String,
    pub old_ref: String,
    pub new_ref: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FileLineDiff {
    pub line: u32,
    pub columns: Vec<u32>,
    pub site_count: usize,
    pub old_line: String,
    pub new_line: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FileDiff {
    pub path: String,
    pub old_blake3: String,
    pub new_blake3: String,
    pub replacements: Vec<FileSiteDiff>,
    pub modified_lines: Vec<FileLineDiff>,
}

/// Computes a strictly injective, canonical `/`-delimited relative path for propagation receipts
/// (`R47-P2-5`):
/// - Requires `bound_path` to be strictly beneath `root_canon` (`strip_prefix` non-empty).
/// - Accepts ONLY `Component::Normal(os)` segments.
/// - Converts each segment strictly via `os.to_str()` (failing closed with
///   `E_PROPAGATE_AMBIGUOUS_PATH` on non-UTF-8 names rather than lossy replacement).
/// - Rejects any segment containing `'/'` or `'\\'` (e.g., a literal backslash in a Unix filename
///   that would collide with a nested subdirectory path in receipt diffs).
fn canonical_relative_receipt_path(
    root_canon: &Path,
    bound_path: &Path,
) -> Result<String, RefinementError> {
    let rel = bound_path.strip_prefix(root_canon).map_err(|_| {
        RefinementError::new(
            E_PROPAGATE_AMBIGUOUS_PATH,
            format!(
                "bound path {} escapes canonical source directory {}",
                bound_path.display(),
                root_canon.display()
            ),
        )
    })?;
    let mut parts: Vec<&str> = Vec::new();
    for comp in rel.components() {
        let seg = match comp {
            std::path::Component::Normal(os) => os.to_str().ok_or_else(|| {
                RefinementError::new(
                    E_PROPAGATE_AMBIGUOUS_PATH,
                    format!(
                        "non-UTF-8 path component in {} beneath {} cannot be represented injectively in receipt",
                        bound_path.display(),
                        root_canon.display()
                    ),
                )
            })?,
            _ => {
                return Err(RefinementError::new(
                    E_PROPAGATE_AMBIGUOUS_PATH,
                    format!(
                        "non-normal path component in {} beneath {}",
                        bound_path.display(),
                        root_canon.display()
                    ),
                ));
            }
        };
        if seg.is_empty() || seg.contains('/') || seg.contains('\\') {
            return Err(RefinementError::new(
                E_PROPAGATE_AMBIGUOUS_PATH,
                format!(
                    "ambiguous path component `{seg}` in {} contains `/` or `\\` separator",
                    bound_path.display()
                ),
            ));
        }
        parts.push(seg);
    }
    if parts.is_empty() {
        return Err(RefinementError::new(
            E_PROPAGATE_AMBIGUOUS_PATH,
            format!(
                "bound path {} equals canonical source directory {}",
                bound_path.display(),
                root_canon.display()
            ),
        ));
    }
    Ok(parts.join("/"))
}

/// Canonicalizes `dir_path` into a verified real directory root (`R42-P2-D`).
fn canonicalize_propagate_root_dir(dir_path: &Path) -> Result<PathBuf, RefinementError> {
    let root_canon = std::fs::canonicalize(dir_path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing source directory {}: {e}",
                dir_path.display()
            ),
        )
    })?;
    let meta = std::fs::symlink_metadata(&root_canon).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed stating canonical source directory {}: {e}",
                root_canon.display()
            ),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(RefinementError::new(
            "E_IO",
            format!(
                "source directory {} is not a real directory",
                root_canon.display()
            ),
        ));
    }
    Ok(root_canon)
}

/// Verifies that every path component strictly beneath `root_canon` down to `target` is a real
/// non-symlink entry (`R42-P2-D`), failing closed with `E_PROPAGATE_SYMLINK_FORBIDDEN` on any
/// symlink or escape outside `root_canon`.
fn verify_no_symlink_components_under_root(
    root_canon: &Path,
    target: &Path,
) -> Result<(), RefinementError> {
    let rel = target.strip_prefix(root_canon).map_err(|_| {
        RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "target path {} escapes canonical source directory {}",
                target.display(),
                root_canon.display()
            ),
        )
    })?;
    if rel.as_os_str().is_empty() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "target path {} equals source directory root {}",
                target.display(),
                root_canon.display()
            ),
        ));
    }
    let mut cur = root_canon.to_path_buf();
    let comps: Vec<_> = rel.components().collect();
    for (idx, comp) in comps.iter().enumerate() {
        match comp {
            std::path::Component::Normal(seg) => cur.push(seg),
            _ => {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "non-normal path component in {} beneath {}",
                        target.display(),
                        root_canon.display()
                    ),
                ));
            }
        }
        let meta = std::fs::symlink_metadata(&cur).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating path component {}: {e}", cur.display()),
            )
        })?;
        if meta.file_type().is_symlink() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "refusing to traverse or modify symlink {} beneath {}",
                    cur.display(),
                    root_canon.display()
                ),
            ));
        }
        let is_last = idx + 1 == comps.len();
        if is_last {
            if !meta.is_file() {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!("target {} is not a regular file", cur.display()),
                ));
            }
        } else if !meta.is_dir() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!("intermediate component {} is not a directory", cur.display()),
            ));
        }
    }
    Ok(())
}

fn current_propagate_effective_uid() -> Result<u32, RefinementError> {
    current_effective_uid(&noble_os_port::StdHostIoPort::new()).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed determining current effective UID ({}): {}",
                e.code, e.message
            ),
        )
    })
}

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "s390x",
        target_arch = "loongarch64",
    )
))]
const UNIX_O_NOFOLLOW: Option<i32> = Some(0o400_000);

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    )
))]
const UNIX_O_NOFOLLOW: Option<i32> = Some(0o100_000);

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const UNIX_O_NOFOLLOW: Option<i32> = Some(0x0100);

#[cfg(all(
    unix,
    not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "s390x",
                target_arch = "loongarch64",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "powerpc",
                target_arch = "powerpc64",
            )
        ),
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "dragonfly",
        target_os = "openbsd",
        target_os = "netbsd",
    ))
))]
const UNIX_O_NOFOLLOW: Option<i32> = None;

#[cfg(unix)]
fn unix_o_nofollow_from_opt(flag: Option<i32>) -> Result<i32, RefinementError> {
    match flag {
        Some(o_nofollow) => Ok(o_nofollow),
        None => Err(RefinementError::new(
            E_PROPAGATE_NOFOLLOW_UNSUPPORTED,
            "O_NOFOLLOW flag constant is not defined for this Unix target; refusing to open without kernel O_NOFOLLOW protection",
        )),
    }
}

#[cfg(unix)]
fn unix_o_nofollow_required() -> Result<i32, RefinementError> {
    unix_o_nofollow_from_opt(UNIX_O_NOFOLLOW)
}

#[cfg(unix)]
fn is_eloop_io_error(e: &std::io::Error) -> bool {
    #[cfg(target_os = "linux")]
    const ELOOP_CODE: i32 = 40;
    #[cfg(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "dragonfly",
        target_os = "openbsd",
        target_os = "netbsd",
    ))]
    const ELOOP_CODE: i32 = 62;
    #[cfg(not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "dragonfly",
        target_os = "openbsd",
        target_os = "netbsd",
    )))]
    const ELOOP_CODE: i32 = -1;

    e.raw_os_error() == Some(ELOOP_CODE)
}

#[cfg(unix)]
fn dir_dev_ino(path: &Path) -> Result<(u64, u64), RefinementError> {
    use std::os::unix::fs::MetadataExt as _;
    let meta = std::fs::symlink_metadata(path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed stating directory {}: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!("directory {} is a symlink or non-directory", path.display()),
        ));
    }
    Ok((meta.dev(), meta.ino()))
}

/// Verifies that the staging/target parent directory chain cannot have entries substituted by
/// another non-root principal or alter GID inheritance (`R45-P1-1`, `R46-P1-2`, `R46-P2-1`):
/// - Every directory from `required_root_canon` (when present) down to `parent_canon` inclusive
///   MUST be a real non-symlink directory, MUST NOT be group- or world-writable
///   (`(mode & 0o022) == 0`), MUST NOT have setuid/setgid bits (`(mode & 0o6000) == 0`), and when
///   `expected_uid` is known MUST be owned by `expected_uid`.
/// - Every strict ancestor above that top directory up to `/` MUST be a real non-symlink
///   directory that is either non-group/world-writable (`(mode & 0o022) == 0`) or sticky
///   (`(mode & 0o1000) != 0`, e.g., `/tmp` `1777`), and when `expected_uid` is known MUST be
///   owned by `0` (root) or `expected_uid`.
#[cfg(unix)]
fn verify_safe_parent_dir_chain(
    parent_canon: &Path,
    required_root_canon: Option<&Path>,
    expected_uid: Option<u32>,
) -> Result<(), RefinementError> {
    use std::os::unix::fs::MetadataExt as _;

    let top_dir = required_root_canon.unwrap_or(parent_canon);
    let mut managed_dirs: Vec<PathBuf> = Vec::new();
    if let Some(root_canon) = required_root_canon {
        let rel = parent_canon.strip_prefix(root_canon).map_err(|_| {
            RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "parent directory {} escapes canonical source directory {}",
                    parent_canon.display(),
                    root_canon.display()
                ),
            )
        })?;
        let mut cur = root_canon.to_path_buf();
        managed_dirs.push(cur.clone());
        for comp in rel.components() {
            match comp {
                std::path::Component::Normal(seg) => {
                    cur.push(seg);
                    managed_dirs.push(cur.clone());
                }
                _ => {
                    return Err(RefinementError::new(
                        E_PROPAGATE_SYMLINK_FORBIDDEN,
                        format!(
                            "non-normal path component in parent {} beneath {}",
                            parent_canon.display(),
                            root_canon.display()
                        ),
                    ));
                }
            }
        }
    } else {
        managed_dirs.push(parent_canon.to_path_buf());
    }

    for dir in &managed_dirs {
        let meta = std::fs::symlink_metadata(dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating parent directory {}: {e}", dir.display()),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "parent directory {} is a symlink or non-directory",
                    dir.display()
                ),
            ));
        }
        let mode = meta.mode();
        if (mode & 0o022) != 0 {
            return Err(RefinementError::new(
                E_PROPAGATE_UNSAFE_PARENT_DIR,
                format!(
                    "refusing apply/rollback in group- or world-writable directory {} (mode {:04o})",
                    dir.display(),
                    mode & 0o7777
                ),
            ));
        }
        if (mode & 0o6000) != 0 {
            return Err(RefinementError::new(
                E_PROPAGATE_UNSAFE_PARENT_DIR,
                format!(
                    "refusing propagate in setuid/setgid directory {} (mode {:04o}) that alters group inheritance",
                    dir.display(),
                    mode & 0o7777
                ),
            ));
        }
        if let Some(uid) = expected_uid {
            if meta.uid() != uid {
                return Err(RefinementError::new(
                    E_PROPAGATE_UNSAFE_PARENT_DIR,
                    format!(
                        "refusing apply/rollback in directory {} owned by uid {} (expected effective uid {})",
                        dir.display(),
                        meta.uid(),
                        uid
                    ),
                ));
            }
        }
    }

    let mut cur_anc = top_dir.parent();
    while let Some(anc) = cur_anc {
        let meta = std::fs::symlink_metadata(anc).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating ancestor directory {}: {e}", anc.display()),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "ancestor directory {} is a symlink or non-directory",
                    anc.display()
                ),
            ));
        }
        let mode = meta.mode();
        if (mode & 0o022) != 0 && (mode & 0o1000) == 0 {
            return Err(RefinementError::new(
                E_PROPAGATE_UNSAFE_PARENT_DIR,
                format!(
                    "refusing apply/rollback beneath non-sticky group- or world-writable ancestor directory {} (mode {:04o})",
                    anc.display(),
                    mode & 0o7777
                ),
            ));
        }
        if let Some(uid) = expected_uid {
            if meta.uid() != 0 && meta.uid() != uid {
                return Err(RefinementError::new(
                    E_PROPAGATE_UNSAFE_PARENT_DIR,
                    format!(
                        "refusing apply/rollback beneath ancestor directory {} owned by uid {} (expected 0 or effective uid {})",
                        anc.display(),
                        meta.uid(),
                        uid
                    ),
                ));
            }
        }
        cur_anc = anc.parent();
    }

    Ok(())
}

/// Fail-closed Unix owner-only / POSIX-ACL non-widening guard (`R47-P1-1`, `R46-P1-2`):
/// ensures atomic replacement with a newly created `0o600` temp inode can NEVER drop restrictive
/// POSIX.1e access ACLs or widen access to any non-owner principal in pure safe Rust
/// (`#![forbid(unsafe_code)]`):
/// 1. Target MUST be owned by `expected_uid` (`orig_uid == expected_uid`).
/// 2. Special mode bits (`setuid`/`setgid`/`sticky`, `0o7000`) MUST be zero.
/// 3. Non-owner permission bits (`group` and `other`, `0o077`) MUST ALL be zero (strictly
///    owner-only: e.g., `0o600`, `0o400`, `0o700`), failing closed with
///    `E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN` on any `0o644`/`0o640`/`0o664`/`0o666`/`0o755` target!
///    Because `(mode & 0o077) == 0` enforces BOTH `ACL_MASK == 0` AND `other == 0` on both the
///    original and staged inodes, ZERO non-owner access existed before or can exist after,
///    regardless of POSIX.1e access ACLs, inherited default ACLs, or GIDs.
#[cfg(unix)]
fn verify_regular_file_mode_and_owner_safe(
    path: &Path,
    orig_uid: u32,
    mode_bits: u32,
    expected_uid: u32,
) -> Result<(), RefinementError> {
    let mode = mode_bits & 0o7777;
    if orig_uid != expected_uid {
        return Err(RefinementError::new(
            E_PROPAGATE_GROUP_ACCESS_WIDENING,
            format!(
                "refusing atomic replacement of {} owned by uid {} (expected effective uid {})",
                path.display(),
                orig_uid,
                expected_uid
            ),
        ));
    }
    if (mode & 0o7000) != 0 {
        return Err(RefinementError::new(
            E_PROPAGATE_GROUP_ACCESS_WIDENING,
            format!(
                "refusing atomic replacement of {} with special mode bits {:04o}",
                path.display(),
                mode
            ),
        ));
    }
    if (mode & 0o077) != 0 {
        return Err(RefinementError::new(
            E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN,
            format!(
                "refusing atomic replacement of non-owner-accessible target {} (mode {:04o}): safe-Rust (#![forbid(unsafe_code)]) propagate-hash --apply cannot inspect or copy POSIX.1e access ACLs on non-owner-accessible files; restrict target files to owner-only permissions (e.g., 0600) before applying",
                path.display(),
                mode
            ),
        ));
    }
    Ok(())
}

/// Snapshot of a regular file bound ONCE to its canonical parent directory, basename, open-fd
/// inode identity, metadata, and exact bytes read strictly from that single `O_NOFOLLOW` descriptor
/// (`R46-P1-1`, `R46-P2-3`).
#[derive(Clone, Debug)]
struct BoundRegularFile {
    parent_canon: PathBuf,
    file_name: OsString,
    bound_path: PathBuf,
    bytes: Vec<u8>,
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
    #[cfg(unix)]
    uid: u32,
    #[cfg(unix)]
    mode: u32,
    perms: std::fs::Permissions,
}

/// Resolves `raw_path` ONCE into `(parent_canon, file_name, bound_path)`, verifies parent directory
/// chain safety and optional root confinement, opens `bound_path` with `O_NOFOLLOW` on Unix, checks
/// `fstat(fd)` matches `lstat(bound_path)` `(dev, ino)`, and reads all bytes strictly from that
/// single open `File` descriptor (`R46-P1-1`, `R46-P2-3`).
fn open_bound_regular_file_no_symlink(
    raw_path: &Path,
    required_root: Option<&Path>,
    expected_uid: Option<u32>,
) -> Result<BoundRegularFile, RefinementError> {
    if let Some(root_canon) = required_root {
        if raw_path.starts_with(root_canon) {
            verify_no_symlink_components_under_root(root_canon, raw_path)?;
        }
    }

    let parent_raw = raw_path.parent().ok_or_else(|| {
        RefinementError::new(
            "E_IO",
            format!("path {} has no parent directory", raw_path.display()),
        )
    })?;
    let parent = if parent_raw.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent_raw
    };
    let parent_canon = std::fs::canonicalize(parent).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing parent directory {}: {e}",
                parent.display()
            ),
        )
    })?;
    let file_name = raw_path
        .file_name()
        .ok_or_else(|| {
            RefinementError::new(
                "E_IO",
                format!("path {} has no file name", raw_path.display()),
            )
        })?
        .to_os_string();
    let bound_path = parent_canon.join(&file_name);

    if let Some(root_canon) = required_root {
        if !parent_canon.starts_with(root_canon) || !bound_path.starts_with(root_canon) {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "target {} escapes canonical source directory {}",
                    bound_path.display(),
                    root_canon.display()
                ),
            ));
        }
        verify_no_symlink_components_under_root(root_canon, &bound_path)?;
    }

    #[cfg(unix)]
    verify_safe_parent_dir_chain(&parent_canon, required_root, expected_uid)?;
    #[cfg(not(unix))]
    let _ = expected_uid;

    let sym_meta = std::fs::symlink_metadata(&bound_path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed stating bound file {}: {e}", bound_path.display()),
        )
    })?;
    if sym_meta.file_type().is_symlink() || !sym_meta.is_file() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "refusing to read symlinked or non-regular file {}",
                bound_path.display()
            ),
        ));
    }

    let mut open_opts = std::fs::OpenOptions::new();
    open_opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        let o_nofollow = unix_o_nofollow_required()?;
        open_opts.custom_flags(o_nofollow);
    }
    let mut file = open_opts.open(&bound_path).map_err(|e| {
        #[cfg(unix)]
        if is_eloop_io_error(&e) {
            return RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "refusing to follow symlink while opening {}: {e}",
                    bound_path.display()
                ),
            );
        }
        RefinementError::new(
            "E_IO",
            format!("failed opening bound file {}: {e}", bound_path.display()),
        )
    })?;

    let fd_meta = file.metadata().map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed stating open descriptor for {}: {e}",
                bound_path.display()
            ),
        )
    })?;
    if !fd_meta.is_file() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "open descriptor for {} is not a regular file",
                bound_path.display()
            ),
        ));
    }

    #[cfg(unix)]
    let (dev, ino, uid, mode) = {
        use std::os::unix::fs::MetadataExt as _;
        let sym_id = (sym_meta.dev(), sym_meta.ino());
        let fd_id = (fd_meta.dev(), fd_meta.ino());
        if fd_id != sym_id {
            return Err(RefinementError::new(
                E_PROPAGATE_DEST_IDENTITY_CHANGED,
                format!(
                    "file {} changed identity between lstat ({:?}) and open ({:?})",
                    bound_path.display(),
                    sym_id,
                    fd_id
                ),
            ));
        }
        (fd_meta.dev(), fd_meta.ino(), fd_meta.uid(), fd_meta.mode())
    };
    let perms = fd_meta.permissions();

    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed reading bound file {}: {e}", bound_path.display()),
        )
    })?;

    Ok(BoundRegularFile {
        parent_canon,
        file_name,
        bound_path,
        bytes,
        #[cfg(unix)]
        dev,
        #[cfg(unix)]
        ino,
        #[cfg(unix)]
        uid,
        #[cfg(unix)]
        mode,
        perms,
    })
}

#[cfg(unix)]
fn remove_tmp_if_same_inode(tmp_path: &Path, expected_id: (u64, u64)) {
    use std::os::unix::fs::MetadataExt as _;
    if let Ok(meta) = std::fs::symlink_metadata(tmp_path) {
        if !meta.file_type().is_symlink()
            && meta.is_file()
            && (meta.dev(), meta.ino()) == expected_id
        {
            let _ = std::fs::remove_file(tmp_path);
        }
    }
}

#[derive(Debug)]
struct AtomicReplaceOutcome {
    orig_perms: std::fs::Permissions,
    new_identity: Option<(u64, u64)>,
}

/// Atomically replaces an existing regular non-symlink file using an `O_CREAT | O_EXCL` temp file
/// (initial Unix mode `0o600` so sensitive content is never briefly world-readable under umask
/// `022`) in its verified owner-only non-group/world-writable non-setgid canonical parent directory,
/// enforcing:
/// - `R47-P1-1`: strictly owner-only target mode (`(mode & 0o077) == 0`, `(mode & 0o7000) == 0`,
///   `uid == expected_uid`) so POSIX.1e access ACLs can NEVER be dropped to widen access;
/// - `R47-P1-2`: exact destination permission preservation (`expected_dest_mode` verified BOTH
///   before staging AND immediately before `fs::rename`, failing closed with
///   `E_PROPAGATE_DEST_PERMS_CHANGED` on any permission drift);
/// - `R47-P2-1`: pre-staging `O_NOFOLLOW` destination content BLAKE3 verification
///   (`E_PROPAGATE_DEST_CONTENT_CHANGED`) so concurrent in-place edits fail closed;
/// - `R46-P1-1`/`R46-P2-3`: destination `(dev, ino)` identity binding immediately before `fs::rename`,
///   restoring owner-only permissions strictly through the open `File` descriptor (`fchmod`, NEVER
///   pathname `chmod`) + `sync_all()`.
///
/// Used identically on both `--apply` AND rollback so both enforce the exact same invariants.
///
/// `R48-P1-3`: On non-Unix platforms, fails closed with `E_PROPAGATE_UNSUPPORTED_PLATFORM`
/// because pure safe Rust cannot preserve native ACLs/DACLs via fd-bound permissions.
#[cfg(not(unix))]
fn write_regular_file_atomic_no_symlink(
    _target_path: &Path,
    _required_root_canon: Option<&Path>,
    _bytes: &[u8],
    _explicit_perms: Option<&std::fs::Permissions>,
    _expected_dest_identity: Option<(u64, u64)>,
    _expected_dest_mode: Option<u32>,
    _expected_dest_blake3: Option<&str>,
) -> Result<AtomicReplaceOutcome, RefinementError> {
    Err(RefinementError::new(
        E_PROPAGATE_UNSUPPORTED_PLATFORM,
        "propagate-hash --apply requires Unix owner-only fd-bound permission preservation; non-Unix mutation is refused fail-closed because safe Rust cannot preserve native ACLs/DACLs",
    ))
}

#[cfg(unix)]
fn write_regular_file_atomic_no_symlink(
    target_path: &Path,
    required_root_canon: Option<&Path>,
    bytes: &[u8],
    explicit_perms: Option<&std::fs::Permissions>,
    expected_dest_identity: Option<(u64, u64)>,
    expected_dest_mode: Option<u32>,
    expected_dest_blake3: Option<&str>,
) -> Result<AtomicReplaceOutcome, RefinementError> {
    let expected_uid = current_propagate_effective_uid()?;

    if let Some(root_canon) = required_root_canon {
        if target_path.starts_with(root_canon) {
            verify_no_symlink_components_under_root(root_canon, target_path)?;
        }
    }

    let parent_raw = target_path.parent().ok_or_else(|| {
        RefinementError::new(
            "E_IO",
            format!("target path {} has no parent directory", target_path.display()),
        )
    })?;
    let parent = if parent_raw.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent_raw
    };
    let parent_canon = std::fs::canonicalize(parent).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing parent directory {}: {e}",
                parent.display()
            ),
        )
    })?;
    let file_name = target_path.file_name().ok_or_else(|| {
        RefinementError::new(
            "E_IO",
            format!("target path {} has no file name", target_path.display()),
        )
    })?;
    let safe_target = parent_canon.join(file_name);

    if let Some(root_canon) = required_root_canon {
        if !parent_canon.starts_with(root_canon) || !safe_target.starts_with(root_canon) {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "target {} escapes canonical source directory {}",
                    safe_target.display(),
                    root_canon.display()
                ),
            ));
        }
        verify_no_symlink_components_under_root(root_canon, &safe_target)?;
    }

    // R45-P1-1 & R46-P1-2 & R46-P2-1: Verify owner-only, non-group/world-writable, non-setgid
    // parent directory chain BEFORE stating/creating any temp file!
    #[cfg(unix)]
    verify_safe_parent_dir_chain(&parent_canon, required_root_canon, Some(expected_uid))?;
    #[cfg(unix)]
    let expected_parent_id = dir_dev_ino(&parent_canon)?;

    let target_meta = std::fs::symlink_metadata(&safe_target).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed stating target file {}: {e}", safe_target.display()),
        )
    })?;
    if target_meta.file_type().is_symlink() || !target_meta.is_file() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "refusing to write non-regular or symlinked target {}",
                safe_target.display()
            ),
        ));
    }

    let canon_target = std::fs::canonicalize(&safe_target).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing target file {}: {e}",
                safe_target.display()
            ),
        )
    })?;
    if canon_target != safe_target {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "canonical path {} disagrees with confined target {}",
                canon_target.display(),
                safe_target.display()
            ),
        ));
    }

    let orig_perms = target_meta.permissions();

    let (orig_dev_ino, orig_uid, staged_mode) = {
        use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
        let cur_id = (target_meta.dev(), target_meta.ino());
        if let Some(exp_id) = expected_dest_identity {
            if cur_id != exp_id {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_IDENTITY_CHANGED,
                    format!(
                        "destination {} changed (dev, ino) from {:?} to {:?} before staging",
                        safe_target.display(),
                        exp_id,
                        cur_id
                    ),
                ));
            }
        }
        let orig_uid = target_meta.uid();
        let orig_mode = target_meta.mode() & 0o7777;
        // R47-P1-2: Reject ANY destination permission drift before staging!
        if let Some(exp_mode_raw) = expected_dest_mode {
            let exp_mode = exp_mode_raw & 0o7777;
            if orig_mode != exp_mode {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "destination {} changed permissions from {:04o} to {:04o} before staging",
                        safe_target.display(),
                        exp_mode,
                        orig_mode
                    ),
                ));
            }
        }
        if let Some(exp_perms) = explicit_perms {
            let desired_mode = exp_perms.mode() & 0o7777;
            if desired_mode != orig_mode {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "destination {} current permissions {:04o} disagree with planned permissions {:04o} before staging",
                        safe_target.display(),
                        orig_mode,
                        desired_mode
                    ),
                ));
            }
        }
        // R47-P1-1: Fail closed unless destination is owned by `expected_uid`, has zero special
        // bits (`0o7000`), and is strictly owner-only (`(mode & 0o077) == 0`).
        verify_regular_file_mode_and_owner_safe(&safe_target, orig_uid, orig_mode, expected_uid)?;
        (cur_id, orig_uid, orig_mode & 0o700)
    };

    // R47-P2-1: Pre-staging `O_NOFOLLOW` destination content BLAKE3 verification so concurrent
    // in-place edits between planning and apply fail closed instead of silently being overwritten!
    if let Some(expected_digest) = expected_dest_blake3 {
        let mut read_opts = std::fs::OpenOptions::new();
        read_opts.read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt as _;
            let o_nofollow = unix_o_nofollow_required()?;
            read_opts.custom_flags(o_nofollow);
        }
        let mut cur_file = read_opts.open(&safe_target).map_err(|e| {
            #[cfg(unix)]
            if is_eloop_io_error(&e) {
                return RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "refusing to follow symlink while verifying destination {}: {e}",
                        safe_target.display()
                    ),
                );
            }
            RefinementError::new(
                "E_IO",
                format!(
                    "failed opening destination {} for pre-stage digest verification: {e}",
                    safe_target.display()
                ),
            )
        })?;
        let cur_fd_meta = cur_file.metadata().map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!(
                    "failed stating open destination descriptor {}: {e}",
                    safe_target.display()
                ),
            )
        })?;
        if !cur_fd_meta.is_file() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "open destination descriptor {} is not a regular file",
                    safe_target.display()
                ),
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            let cur_fd_id = (cur_fd_meta.dev(), cur_fd_meta.ino());
            let required_id = expected_dest_identity.unwrap_or(orig_dev_ino);
            if cur_fd_id != required_id {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_IDENTITY_CHANGED,
                    format!(
                        "destination {} changed (dev, ino) from {:?} to {:?} during pre-stage digest check",
                        safe_target.display(),
                        required_id,
                        cur_fd_id
                    ),
                ));
            }
            let cur_fd_mode = cur_fd_meta.mode() & 0o7777;
            if cur_fd_mode != staged_mode {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "destination {} changed permissions from {:04o} to {:04o} during pre-stage digest check",
                        safe_target.display(),
                        staged_mode,
                        cur_fd_mode
                    ),
                ));
            }
            verify_regular_file_mode_and_owner_safe(
                &safe_target,
                cur_fd_meta.uid(),
                cur_fd_mode,
                expected_uid,
            )?;
        }
        let mut cur_bytes = Vec::new();
        cur_file.read_to_end(&mut cur_bytes).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!(
                    "failed reading destination {} for pre-stage digest verification: {e}",
                    safe_target.display()
                ),
            )
        })?;
        let actual_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &cur_bytes);
        if actual_digest != expected_digest {
            return Err(RefinementError::new(
                E_PROPAGATE_DEST_CONTENT_CHANGED,
                format!(
                    "destination {} content changed before staging (expected blake3 {}, observed {})",
                    safe_target.display(),
                    expected_digest,
                    actual_digest
                ),
            ));
        }
    }

    let file_name_str = file_name.to_string_lossy();
    let tmp_path = parent_canon.join(format!(
        ".{file_name_str}.noble-prop.tmp.{}.{}",
        std::process::id(),
        PROP_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut open_opts = std::fs::OpenOptions::new();
    open_opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        let o_nofollow = unix_o_nofollow_required()?;
        open_opts.mode(0o600).custom_flags(o_nofollow);
    }
    let mut tmp_file = open_opts.open(&tmp_path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed creating temp file {}: {e}", tmp_path.display()),
        )
    })?;

    #[cfg(unix)]
    let (effective_uid, expected_tmp_id) = {
        use std::os::unix::fs::MetadataExt as _;
        let tmp_meta = tmp_file.metadata().map_err(|e| {
            let _ = std::fs::remove_file(&tmp_path);
            RefinementError::new(
                "E_IO",
                format!("failed stating open temp file {}: {e}", tmp_path.display()),
            )
        })?;
        (tmp_meta.uid(), (tmp_meta.dev(), tmp_meta.ino()))
    };
    let cleanup_tmp = || {
        remove_tmp_if_same_inode(&tmp_path, expected_tmp_id);
    };

    // R45-P1-1 & R47-P1-1: Verify parent directory chain and effective UID of the newly created
    // `0o600` temp inode BEFORE writing/setting permissions!
    #[cfg(unix)]
    {
        if effective_uid != expected_uid {
            cleanup_tmp();
            return Err(RefinementError::new(
                E_PROPAGATE_UNSAFE_PARENT_DIR,
                format!(
                    "new temp file {} has uid {} disagreeing with effective uid {}",
                    tmp_path.display(),
                    effective_uid,
                    expected_uid
                ),
            ));
        }
        if let Err(err) =
            verify_safe_parent_dir_chain(&parent_canon, required_root_canon, Some(effective_uid))
        {
            cleanup_tmp();
            return Err(err);
        }
        if let Err(err) = verify_regular_file_mode_and_owner_safe(
            &safe_target,
            orig_uid,
            staged_mode,
            effective_uid,
        ) {
            cleanup_tmp();
            return Err(err);
        }
    }

    // R45-P1-1: Write bytes, restore exact verified owner-only permissions STRICTLY through the
    // open `File` fd (`fchmod`, NEVER pathname `std::fs::set_permissions`), and `sync_all()` while
    // `tmp_file` is open!
    let staged_perms = {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::Permissions::from_mode(staged_mode & 0o700)
    };

    if let Err(e) = tmp_file
        .write_all(bytes)
        .and_then(|()| tmp_file.set_permissions(staged_perms))
        .and_then(|()| tmp_file.sync_all())
    {
        cleanup_tmp();
        return Err(RefinementError::new(
            "E_IO",
            format!(
                "failed writing/restoring permissions/syncing temp file {}: {e}",
                tmp_path.display()
            ),
        ));
    }

    // R45-P1-1 & R47-P1-1 & R47-P1-2: Confirm open temp fd carries the exact verified owner-only
    // mode, re-verify parent directory safety and `(dev, ino)`, AND confirm `&tmp_path` still
    // resolves (without following symlinks) to our exact open `tmp_file` `(dev, ino)` right
    // before atomic rename!
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        match tmp_file.metadata() {
            Ok(fd_m) if (fd_m.mode() & 0o7777) == (staged_mode & 0o700) => {}
            Ok(fd_m) => {
                cleanup_tmp();
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "staged temp file {} mode {:04o} disagrees with verified owner-only mode {:04o}",
                        tmp_path.display(),
                        fd_m.mode() & 0o7777,
                        staged_mode & 0o700
                    ),
                ));
            }
            Err(e) => {
                cleanup_tmp();
                return Err(RefinementError::new(
                    "E_IO",
                    format!(
                        "failed fstat on staged temp file {} before rename: {e}",
                        tmp_path.display()
                    ),
                ));
            }
        }
        if let Err(err) =
            verify_safe_parent_dir_chain(&parent_canon, required_root_canon, Some(effective_uid))
        {
            cleanup_tmp();
            return Err(err);
        }
        match dir_dev_ino(&parent_canon) {
            Ok(cur_id) if cur_id == expected_parent_id => {}
            Ok(_) => {
                cleanup_tmp();
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "parent directory {} changed (dev, ino) before atomic rename",
                        parent_canon.display()
                    ),
                ));
            }
            Err(err) => {
                cleanup_tmp();
                return Err(err);
            }
        }
        match std::fs::symlink_metadata(&tmp_path) {
            Ok(m)
                if !m.file_type().is_symlink()
                    && m.is_file()
                    && (m.dev(), m.ino()) == expected_tmp_id => {}
            Ok(_) => {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "staging temp path {} changed inode or became a symlink before rename",
                        tmp_path.display()
                    ),
                ));
            }
            Err(e) => {
                return Err(RefinementError::new(
                    "E_IO",
                    format!(
                        "failed re-stating temp file {} before rename: {e}",
                        tmp_path.display()
                    ),
                ));
            }
        }
    }
    drop(tmp_file);

    if let Some(root_canon) = required_root_canon {
        if let Err(err) = verify_no_symlink_components_under_root(root_canon, &safe_target) {
            cleanup_tmp();
            return Err(err);
        }
    }
    let dest_meta = match std::fs::symlink_metadata(&safe_target) {
        Ok(m) => m,
        Err(e) => {
            cleanup_tmp();
            return Err(RefinementError::new(
                "E_IO",
                format!(
                    "failed re-stating target {} before rename: {e}",
                    safe_target.display()
                ),
            ));
        }
    };
    if dest_meta.file_type().is_symlink() || !dest_meta.is_file() {
        cleanup_tmp();
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "target {} became a symlink or non-regular file before rename",
                safe_target.display()
            ),
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let cur_dest_id = (dest_meta.dev(), dest_meta.ino());
        let required_dest_id = expected_dest_identity.unwrap_or(orig_dev_ino);
        if cur_dest_id != required_dest_id {
            cleanup_tmp();
            return Err(RefinementError::new(
                E_PROPAGATE_DEST_IDENTITY_CHANGED,
                format!(
                    "destination {} changed (dev, ino) from {:?} to {:?} immediately before rename",
                    safe_target.display(),
                    required_dest_id,
                    cur_dest_id
                ),
            ));
        }
        // R47-P1-2: Reject ANY destination permission drift immediately before `fs::rename`!
        let final_dest_mode = dest_meta.mode() & 0o7777;
        if let Some(exp_mode_raw) = expected_dest_mode {
            let exp_mode = exp_mode_raw & 0o7777;
            if final_dest_mode != exp_mode {
                cleanup_tmp();
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "destination {} changed permissions from {:04o} to {:04o} immediately before rename",
                        safe_target.display(),
                        exp_mode,
                        final_dest_mode
                    ),
                ));
            }
        }
        if final_dest_mode != staged_mode {
            cleanup_tmp();
            return Err(RefinementError::new(
                E_PROPAGATE_DEST_PERMS_CHANGED,
                format!(
                    "destination {} permissions {:04o} disagree with staged mode {:04o} immediately before rename",
                    safe_target.display(),
                    final_dest_mode,
                    staged_mode
                ),
            ));
        }
        if let Err(err) = verify_regular_file_mode_and_owner_safe(
            &safe_target,
            dest_meta.uid(),
            final_dest_mode,
            effective_uid,
        ) {
            cleanup_tmp();
            return Err(err);
        }
    }

    std::fs::rename(&tmp_path, &safe_target).map_err(|e| {
        cleanup_tmp();
        RefinementError::new(
            "E_IO",
            format!("failed atomically replacing {}: {e}", safe_target.display()),
        )
    })?;

    let new_identity = Some(expected_tmp_id);

    Ok(AtomicReplaceOutcome {
        orig_perms,
        new_identity,
    })
}

/// Acquires ONE canonical workspace lock inside `root_canon` (`R50-P1-1`):
/// `<root_canon>/.noble-propagate-workspace.noble-store.lock` via atomic `O_CREAT|O_EXCL`.
fn acquire_propagate_workspace_lock(
    root_canon: &Path,
    max_attempts: usize,
    backoff: Duration,
) -> Result<PropagateWorkspaceLock, RefinementError> {
    let sentinel = root_canon.join(PROPAGATE_WORKSPACE_LOCK_SENTINEL);
    PropagateWorkspaceLock::acquire(&sentinel, max_attempts, backoff)
}

/// Dekker's protocol overlap exclusion (`R50-P1-1`): called IMMEDIATELY AFTER acquiring our own
/// workspace lock in `root_canon` and BEFORE reading/planning/writing ANY file.
///
/// Fails closed with `E_PROPAGATE_OVERLAPPING_WORKSPACE` if:
/// 1. ANY strict ancestor directory (`root_canon.ancestors().skip(1)`) holds an active
///    `.noble-propagate-workspace.noble-store.lock`, OR
/// 2. ANY strict non-symlink descendant directory in the propagation traversal domain holds an
///    active `.noble-propagate-workspace.noble-store.lock`.
fn check_no_overlapping_workspace_locks(root_canon: &Path) -> Result<(), RefinementError> {
    for anc in root_canon.ancestors().skip(1) {
        let anc_lock = anc.join(PROPAGATE_WORKSPACE_LOCK_FILENAME);
        match std::fs::symlink_metadata(&anc_lock) {
            Ok(_) => {
                return Err(RefinementError::new(
                    E_PROPAGATE_OVERLAPPING_WORKSPACE,
                    format!(
                        "refusing propagate-hash --apply on {}: overlapping active workspace lock detected in ancestor directory {} ({})",
                        root_canon.display(),
                        anc.display(),
                        anc_lock.display()
                    ),
                ));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(RefinementError::new(
                    E_PROPAGATE_OVERLAPPING_WORKSPACE,
                    format!(
                        "failed checking ancestor workspace lock {}: {e}",
                        anc_lock.display()
                    ),
                ));
            }
        }
    }

    let mut stack = vec![root_canon.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let dir_meta = std::fs::symlink_metadata(&dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating directory {}: {e}", dir.display()),
            )
        })?;
        if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() || !dir.starts_with(root_canon) {
            continue;
        }
        if dir != root_canon {
            let sub_lock = dir.join(PROPAGATE_WORKSPACE_LOCK_FILENAME);
            match std::fs::symlink_metadata(&sub_lock) {
                Ok(_) => {
                    return Err(RefinementError::new(
                        E_PROPAGATE_OVERLAPPING_WORKSPACE,
                        format!(
                            "refusing propagate-hash --apply on {}: overlapping active workspace lock detected in descendant directory {} ({})",
                            root_canon.display(),
                            dir.display(),
                            sub_lock.display()
                        ),
                    ));
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(RefinementError::new(
                        E_PROPAGATE_OVERLAPPING_WORKSPACE,
                        format!(
                            "failed checking descendant workspace lock {}: {e}",
                            sub_lock.display()
                        ),
                    ));
                }
            }
        }
        let entries = std::fs::read_dir(&dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed reading directory {}: {e}", dir.display()),
            )
        })?;
        for entry in entries {
            let entry = entry.map_err(|e| {
                RefinementError::new("E_IO", format!("failed iterating directory entry: {e}"))
            })?;
            let p = entry.path();
            let meta = std::fs::symlink_metadata(&p).map_err(|e| {
                RefinementError::new("E_IO", format!("failed stating {}: {e}", p.display()))
            })?;
            if meta.file_type().is_symlink() || !meta.is_dir() {
                continue;
            }
            let name = entry.file_name();
            let name_s = name.to_string_lossy();
            if name_s.starts_with('.') || name_s == "target" || name_s == "node_modules" {
                continue;
            }
            let sub_canon = std::fs::canonicalize(&p).map_err(|e| {
                RefinementError::new(
                    "E_IO",
                    format!("failed canonicalizing subdirectory {}: {e}", p.display()),
                )
            })?;
            if sub_canon.starts_with(root_canon) && sub_canon != root_canon {
                stack.push(sub_canon);
            }
        }
    }
    Ok(())
}

/// Strictly parses `noble-ns.json` (`R50-P1-2`, `R50-P2-3`):
/// - Rejects ANY duplicate JSON object key at ANY nesting level with `E_PCC_DUPLICATE_JSON_KEY`,
/// - Rejects positional JSON array root (`["noble-namespace/v1", {}]`) with `E_NAMESPACE_INVALID`,
/// - Rejects non-object `bindings` or positional JSON array bindings (`["<hash>", []]`) with
///   `E_NAMESPACE_INVALID`,
/// - Enforces `#[serde(deny_unknown_fields)]` on both `NamespaceManifest` and `NamespaceBinding`.
fn parse_strict_namespace_manifest(
    ns_raw: &str,
    path: &Path,
) -> Result<NamespaceManifest, RefinementError> {
    let strict_val =
        noble_ssa::nssa_call_ir::parse_strict_json_object(ns_raw).map_err(|e| match e {
            noble_ssa::nssa_call_ir::StrictJsonError::DuplicateKey(k) => RefinementError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!(
                    "namespace manifest {} contains duplicate JSON key `{k}`",
                    path.display()
                ),
            ),
            other => RefinementError::new(
                "E_NAMESPACE_INVALID",
                format!("invalid namespace manifest JSON {}: {other}", path.display()),
            ),
        })?;
    let root_map = strict_val.as_object().ok_or_else(|| {
        RefinementError::new(
            "E_NAMESPACE_INVALID",
            format!(
                "invalid namespace manifest JSON {}: root must be a JSON object",
                path.display()
            ),
        )
    })?;
    let bindings_map = match root_map.get("bindings") {
        Some(Value::Object(map)) => map,
        _ => {
            return Err(RefinementError::new(
                "E_NAMESPACE_INVALID",
                format!(
                    "invalid namespace manifest JSON {}: `bindings` must be a JSON object",
                    path.display()
                ),
            ));
        }
    };
    for (name, binding_val) in bindings_map {
        if !binding_val.is_object() {
            return Err(RefinementError::new(
                "E_NAMESPACE_INVALID",
                format!(
                    "invalid namespace manifest JSON {}: binding `{name}` must be a JSON object (positional arrays are forbidden)",
                    path.display()
                ),
            ));
        }
    }
    serde_json::from_value::<NamespaceManifest>(strict_val).map_err(|e| {
        RefinementError::new(
            "E_NAMESPACE_INVALID",
            format!("invalid namespace manifest JSON {}: {e}", path.display()),
        )
    })
}

/// Discovers regular `.nssa` files strictly beneath canonical `root_canon` without EVER following
/// symlinks (`fs::symlink_metadata` only, skipping symlinked files and symlinked directories, and
/// checking `canonicalize(p).starts_with(root_canon)`, `R42-P2-D`).
///
/// When `check_descendant_locks` is `true` (`R50-P1-1`), also fails closed with
/// `E_PROPAGATE_OVERLAPPING_WORKSPACE` if any strict subdirectory contains an active workspace
/// lockfile.
fn collect_nssa_files_sorted(
    root_canon: &Path,
    check_descendant_locks: bool,
) -> Result<Vec<PathBuf>, RefinementError> {
    let mut out = Vec::new();
    let mut stack = vec![root_canon.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let dir_meta = std::fs::symlink_metadata(&dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating directory {}: {e}", dir.display()),
            )
        })?;
        if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() || !dir.starts_with(root_canon) {
            continue;
        }
        let entries = std::fs::read_dir(&dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed reading directory {}: {e}", dir.display()),
            )
        })?;
        for entry in entries {
            let entry = entry.map_err(|e| {
                RefinementError::new("E_IO", format!("failed iterating directory entry: {e}"))
            })?;
            let p = entry.path();
            let name = entry.file_name();
            if check_descendant_locks
                && dir != root_canon
                && name == PROPAGATE_WORKSPACE_LOCK_FILENAME
            {
                return Err(RefinementError::new(
                    E_PROPAGATE_OVERLAPPING_WORKSPACE,
                    format!(
                        "refusing propagate-hash --apply on {}: overlapping active workspace lock detected in descendant directory {} ({})",
                        root_canon.display(),
                        dir.display(),
                        p.display()
                    ),
                ));
            }
            let meta = std::fs::symlink_metadata(&p).map_err(|e| {
                RefinementError::new("E_IO", format!("failed stating {}: {e}", p.display()))
            })?;
            // NEVER follow symlinks (files OR directories) during propagation discovery!
            if meta.file_type().is_symlink() {
                continue;
            }
            let name_s = name.to_string_lossy();
            if meta.is_dir() {
                if name_s.starts_with('.') || name_s == "target" || name_s == "node_modules" {
                    continue;
                }
                let sub_canon = std::fs::canonicalize(&p).map_err(|e| {
                    RefinementError::new(
                        "E_IO",
                        format!("failed canonicalizing subdirectory {}: {e}", p.display()),
                    )
                })?;
                if sub_canon.starts_with(root_canon) {
                    stack.push(sub_canon);
                }
            } else if meta.is_file() && p.extension().and_then(|e| e.to_str()) == Some("nssa") {
                let file_canon = std::fs::canonicalize(&p).map_err(|e| {
                    RefinementError::new(
                        "E_IO",
                        format!("failed canonicalizing file {}: {e}", p.display()),
                    )
                })?;
                if file_canon.starts_with(root_canon) && file_canon == p {
                    out.push(file_canon);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Rewrites exact 64-hex `#<from_hex>` references at unquoted non-comment `call #<hash>`,
/// `|> #<hash>`, and `slice.map #<hash>` sites on a single physical `.nssa` line (`R45-P2-3`,
/// `R46-P2-2`, `R47-P2-4`, `R48-P1-2`):
/// - Whole-line `#` comments (`line.trim_start().starts_with('#')`) are returned unchanged.
/// - Quoted string literals (`"..."` supporting `\"` / `\\` escapes, e.g. nominal type salts) are
///   skipped verbatim so quoted text is NEVER rewritten and `//` or `#` inside quotes never starts
///   a comment.
/// - Scanning matches `noble_ssa::nssa_module`'s exact tokenizer:
///   - Any unquoted `//` starts a line comment to EOL.
///   - Any unquoted `#` NOT immediately followed by a nonempty, entirely ASCII-hexadecimal token
///     (terminated by EOF, whitespace, `( ) { } , : = ;`, `->`, `=>`, `|>`, or `//`) starts an
///     inline `#` comment to EOL and preserves the remainder verbatim!
/// - `R48-P1-2`: Exact 64-hex matches are rewritten to `#<to_hex>`. Any abbreviated `8..64`-hex
///   token that matches a prefix of `from_hex` FAILS CLOSED with `E_PROPAGATE_ABBREVIATED_HASH`
///   rather than guessing. Distinct full 64-hex hashes and `< 8` / `> 64` hex tokens are untouched.
fn rewrite_line_hash_sites(
    line: &str,
    line_no: u32,
    from_hex: &str,
    to_hex: &str,
) -> Result<(String, Vec<FileSiteDiff>, Option<FileLineDiff>), RefinementError> {
    if line.trim_start().starts_with('#') {
        return Ok((line.to_string(), Vec::new(), None));
    }

    let bytes = line.as_bytes();
    let mut i = 0usize;
    let mut prev_tok = String::new();
    let mut new_code = String::with_capacity(line.len());
    let mut last_copied = 0usize;
    let mut diffs: Vec<FileSiteDiff> = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            // Skip quoted string literal (`"..."` with `\"` / `\\` escapes) verbatim.
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() && bytes[i + 1].is_ascii() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            prev_tok = line[start..i].to_string();
            continue;
        }
        if bytes[i..].starts_with(b"//") {
            // First unquoted `//` line comment; preserve the entire comment suffix verbatim.
            break;
        }
        let ch = b as char;
        if ch.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"|>") {
            prev_tok = "|>".to_string();
            i += 2;
            continue;
        }
        if bytes[i..].starts_with(b"->")
            || bytes[i..].starts_with(b"=>")
            || bytes[i..].starts_with(b"::")
        {
            prev_tok = line[i..i + 2].to_string();
            i += 2;
            continue;
        }
        if matches!(ch, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';') {
            prev_tok = ch.to_string();
            i += 1;
            continue;
        }
        if b == b'#' {
            // R46-P2-2: Exact NSSA tokenizer alignment (`nssa_module.rs:132-165`):
            // scan until token boundary; if the suffix after `#` is empty or contains ANY non-hex
            // byte, this `#` begins an inline `#` comment to EOL -> STOP immediately!
            let hash_start = i + 1;
            let mut end = hash_start;
            while end < bytes.len() {
                let c = bytes[end];
                if c.is_ascii_whitespace()
                    || matches!(c, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';')
                {
                    break;
                }
                if bytes[end..].starts_with(b"->")
                    || bytes[end..].starts_with(b"=>")
                    || bytes[end..].starts_with(b"|>")
                    || bytes[end..].starts_with(b"//")
                {
                    break;
                }
                end += line[end..].chars().next().map_or(1, char::len_utf8);
            }
            let site_hex_raw = &line[hash_start..end];
            if site_hex_raw.is_empty() || !site_hex_raw.bytes().all(|hb| hb.is_ascii_hexdigit()) {
                // Inline `#` comment to EOL; copy the remainder verbatim without rewriting.
                break;
            }

            let kind = match prev_tok.as_str() {
                "call" => Some("call"),
                "|>" => Some("pipe"),
                "slice.map" => Some("slice.map"),
                _ => None,
            };
            if let Some(site_kind) = kind {
                let site_hex_lower = site_hex_raw.to_ascii_lowercase();
                let hex_len = site_hex_lower.len();
                // R47-P2-4 + R48-P1-2:
                // - Exact 64-hex match is rewritten to `#<to_hex>`.
                // - Abbreviated `8..64`-hex token matching prefix of `from_hex` fails closed with
                //   `E_PROPAGATE_ABBREVIATED_HASH` (never guess which function an abbreviation
                //   targets!).
                // - Distinct full 64-hex hashes and `< 8` / `> 64` hex tokens remain untouched!
                if hex_len == 64 {
                    if site_hex_lower == from_hex && site_hex_lower != to_hex {
                        let old_ref = format!("#{site_hex_raw}");
                        let new_ref = format!("#{to_hex}");
                        if old_ref != new_ref {
                            new_code.push_str(&line[last_copied..i]);
                            new_code.push_str(&new_ref);
                            last_copied = end;
                            diffs.push(FileSiteDiff {
                                line: line_no,
                                col: (i + 1) as u32,
                                kind: site_kind.to_string(),
                                old_ref,
                                new_ref,
                            });
                        }
                    }
                } else if (8..64).contains(&hex_len) && from_hex.starts_with(&site_hex_lower) {
                    return Err(RefinementError::new(
                        E_PROPAGATE_ABBREVIATED_HASH,
                        format!(
                            "line {line_no} col {}: abbreviated {site_kind} hash reference `#{site_hex_raw}` ({hex_len} hex chars) matches prefix of --from `{from_hex}`; refusing to guess whether it aliases --from or another function",
                            i + 1
                        ),
                    ));
                }
            }
            prev_tok = line[i..end].to_string();
            i = end;
            continue;
        }

        // General identifier / number / keyword token
        let start = i;
        while i < bytes.len() {
            let c = bytes[i] as char;
            if c.is_ascii_whitespace()
                || matches!(c, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';' | '#' | '"')
            {
                break;
            }
            if bytes[i..].starts_with(b"|>")
                || bytes[i..].starts_with(b"->")
                || bytes[i..].starts_with(b"=>")
                || bytes[i..].starts_with(b"//")
            {
                break;
            }
            i += 1;
        }
        prev_tok = line[start..i].to_string();
    }

    if diffs.is_empty() {
        return Ok((line.to_string(), diffs, None));
    }

    new_code.push_str(&line[last_copied..]);
    // R47-P2-6: Store each modified line's `old_line`/`new_line` ONCE (`O(L + k)` linear storage).
    let columns: Vec<u32> = diffs.iter().map(|d| d.col).collect();
    let line_diff = FileLineDiff {
        line: line_no,
        columns,
        site_count: diffs.len(),
        old_line: line.to_string(),
        new_line: new_code.clone(),
    };
    Ok((new_code, diffs, Some(line_diff)))
}

fn rewrite_nssa_source(
    src: &str,
    from_hex: &str,
    to_hex: &str,
) -> Result<(String, Vec<FileSiteDiff>, Vec<FileLineDiff>), RefinementError> {
    let from_norm = normalize_propagate_exact_64hex(from_hex, "from")?;
    let to_norm = normalize_propagate_exact_64hex(to_hex, "to")?;

    let mut out = String::with_capacity(src.len());
    let mut all_diffs = Vec::new();
    let mut modified_lines = Vec::new();

    for (line_no, segment) in (1u32..).zip(src.split_inclusive('\n')) {
        let (body, ending) = if let Some(b) = segment.strip_suffix("\r\n") {
            (b, "\r\n")
        } else if let Some(b) = segment.strip_suffix('\n') {
            (b, "\n")
        } else {
            (segment, "")
        };
        let (rewritten, diffs, line_diff) =
            rewrite_line_hash_sites(body, line_no, &from_norm, &to_norm)?;
        out.push_str(&rewritten);
        out.push_str(ending);
        all_diffs.extend(diffs);
        if let Some(ld) = line_diff {
            modified_lines.push(ld);
        }
    }

    Ok((out, all_diffs, modified_lines))
}

struct PendingSourceWrite {
    bound: BoundRegularFile,
    orig: String,
    orig_dest_blake3: String,
    rewritten: String,
    rewritten_dest_blake3: String,
}

struct WrittenSourceRollback<'a> {
    bound: &'a BoundRegularFile,
    orig_bytes: &'a [u8],
    orig_perms: std::fs::Permissions,
    new_identity: Option<(u64, u64)>,
    #[cfg(unix)]
    expected_mode: u32,
    written_dest_blake3: &'a str,
}

/// Rolls back previously written `.nssa` source files in reverse order without discarding any
/// rollback failures (`R46-P2-1`), attaching structured `rollback_attempted`, `rollback_succeeded`,
/// and `rollback_errors` fields to `original_err.details` and summarizing any rollback failures in
/// `original_err.message`.
fn rollback_written_sources(
    written_sources: &[WrittenSourceRollback<'_>],
    root_canon: &Path,
    mut original_err: RefinementError,
) -> RefinementError {
    if written_sources.is_empty() {
        return original_err;
    }

    let mut rollback_errors: Vec<String> = Vec::new();
    for rb in written_sources.iter().rev() {
        #[cfg(unix)]
        let rb_expected_mode = Some(rb.expected_mode);
        #[cfg(not(unix))]
        let rb_expected_mode = None;
        if let Err(rb_err) = write_regular_file_atomic_no_symlink(
            &rb.bound.bound_path,
            Some(root_canon),
            rb.orig_bytes,
            Some(&rb.orig_perms),
            rb.new_identity,
            rb_expected_mode,
            Some(rb.written_dest_blake3),
        ) {
            rollback_errors.push(format!(
                "{}: {}: {}",
                rb.bound.bound_path.display(),
                rb_err.code,
                rb_err.message
            ));
        }
    }

    let rollback_succeeded = rollback_errors.is_empty();
    if !rollback_succeeded {
        original_err.message = format!(
            "{}; ROLLBACK FAILED for {} file(s): {}",
            original_err.message,
            rollback_errors.len(),
            rollback_errors.join("; ")
        );
    }

    let details_obj = match original_err.details.take() {
        Some(Value::Object(mut map)) => {
            map.insert("rollback_attempted".to_string(), json!(true));
            map.insert("rollback_succeeded".to_string(), json!(rollback_succeeded));
            map.insert("rollback_errors".to_string(), json!(rollback_errors));
            Value::Object(map)
        }
        Some(other) => json!({
            "cause_details": other,
            "rollback_attempted": true,
            "rollback_succeeded": rollback_succeeded,
            "rollback_errors": rollback_errors,
        }),
        None => json!({
            "rollback_attempted": true,
            "rollback_succeeded": rollback_succeeded,
            "rollback_errors": rollback_errors,
        }),
    };
    original_err.details = Some(details_obj);
    original_err
}

/// Propagates a hash update (`from_hash -> to_hash`) across a mutable `noble-ns.json`
/// namespace manifest (preserving old hashes in append-only `history[]`) and all `.nssa`
/// files under `<DIR>`, returning a deterministic dry-run/apply diff and `propagation_blake3` receipt.
pub fn run_propagate_hash(args: &PropagateHashArgs) -> Result<Value, RefinementError> {
    // R48-P1-2: Require exact 64-character ASCII hex BLAKE3 digests for both `--from` and `--to`
    // (never guess ambiguous prefixes!).
    let from_hex = normalize_propagate_exact_64hex(&args.from_hash, "from")?;
    let to_hex = normalize_propagate_exact_64hex(&args.to_hash, "to")?;

    // R48-P1-3: On non-Unix platforms, fail closed immediately on `--apply` because pure safe Rust
    // cannot preserve native ACLs/DACLs via fd-bound permissions.
    #[cfg(not(unix))]
    if args.apply {
        return Err(RefinementError::new(
            E_PROPAGATE_UNSUPPORTED_PLATFORM,
            "propagate-hash --apply requires Unix owner-only fd-bound permission preservation; non-Unix mutation is refused fail-closed because safe Rust cannot preserve native ACLs/DACLs",
        ));
    }

    // R46-P1-1, R46-P2-1, R46-P2-3, R48-P1-1, R50-P1-1:
    // Obtain effective UID UP FRONT, canonicalize and verify BOTH `ns_parent_canon` AND
    // `root_canon` (`--dir`) BEFORE acquiring any lock.
    // On `--apply`:
    // 1. Require `ns_parent_canon == root_canon` (`E_PROPAGATE_NS_OUTSIDE_WORKSPACE`),
    // 2. Acquire ONE single canonical workspace lock (`root_canon/.noble-propagate-workspace.noble-store.lock`)
    //    via atomic `O_CREAT|O_EXCL` BEFORE reading/planning/writing ANY file,
    // 3. Immediately run Dekker's ancestor/descendant overlap check (`E_PROPAGATE_OVERLAPPING_WORKSPACE`)
    //    while holding `_workspace_lock` across the ENTIRE
    //    `[overlap check -> read manifest -> discover/read sources -> plan -> preflight -> write sources -> write manifest / rollback]`
    //    critical section!
    let my_uid = current_propagate_effective_uid()?;
    let ns_parent_raw = args.ns_path.parent().ok_or_else(|| {
        RefinementError::new(
            "E_IO",
            format!(
                "namespace manifest path {} has no parent directory",
                args.ns_path.display()
            ),
        )
    })?;
    let ns_parent = if ns_parent_raw.as_os_str().is_empty() {
        Path::new(".")
    } else {
        ns_parent_raw
    };
    let ns_parent_canon = std::fs::canonicalize(ns_parent).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing namespace manifest parent directory {}: {e}",
                ns_parent.display()
            ),
        )
    })?;
    let ns_file_name = args
        .ns_path
        .file_name()
        .ok_or_else(|| {
            RefinementError::new(
                "E_IO",
                format!(
                    "namespace manifest path {} has no file name",
                    args.ns_path.display()
                ),
            )
        })?
        .to_os_string();
    #[cfg(unix)]
    verify_safe_parent_dir_chain(&ns_parent_canon, Some(&ns_parent_canon), Some(my_uid))?;
    let ns_canonical_target = ns_parent_canon.join(&ns_file_name);

    let root_canon = canonicalize_propagate_root_dir(&args.dir_path)?;
    #[cfg(unix)]
    verify_safe_parent_dir_chain(&root_canon, Some(&root_canon), Some(my_uid))?;

    let _workspace_lock = if args.apply {
        if ns_parent_canon != root_canon {
            return Err(RefinementError::new(
                E_PROPAGATE_NS_OUTSIDE_WORKSPACE,
                format!(
                    "refusing propagate-hash --apply: namespace manifest parent {} must equal canonical workspace directory {}",
                    ns_parent_canon.display(),
                    root_canon.display()
                ),
            ));
        }
        let lock =
            acquire_propagate_workspace_lock(&root_canon, 100, Duration::from_millis(20))?;
        check_no_overlapping_workspace_locks(&root_canon)?;
        Some(lock)
    } else {
        None
    };

    // Bind `noble-ns.json` ONCE via safe `O_NOFOLLOW` descriptor read against the locked canonical
    // target before parsing JSON — never re-resolve raw `args.ns_path`!
    let ns_required_root = if args.apply {
        Some(root_canon.as_path())
    } else {
        None
    };
    let ns_bound =
        open_bound_regular_file_no_symlink(&ns_canonical_target, ns_required_root, Some(my_uid))?;
    if ns_bound.bound_path != ns_canonical_target {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "bound namespace path {} disagrees with locked canonical target {}",
                ns_bound.bound_path.display(),
                ns_canonical_target.display()
            ),
        ));
    }
    let ns_orig_dest_blake3 = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &ns_bound.bytes);
    #[cfg(unix)]
    verify_safe_parent_dir_chain(
        &ns_bound.parent_canon,
        Some(&ns_bound.parent_canon),
        Some(my_uid),
    )?;

    let ns_raw = String::from_utf8(ns_bound.bytes.clone()).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "namespace manifest {} is not valid UTF-8: {e}",
                ns_bound.bound_path.display()
            ),
        )
    })?;
    let mut manifest = parse_strict_namespace_manifest(&ns_raw, &ns_bound.bound_path)?;
    // R48-P2-1: Reject any unsupported namespace manifest schema fail-closed!
    if manifest.schema != NAMESPACE_MANIFEST_SCHEMA {
        return Err(RefinementError::new(
            E_NS_SCHEMA_UNSUPPORTED,
            format!(
                "unsupported namespace manifest schema `{}` in {} (expected `{NAMESPACE_MANIFEST_SCHEMA}`)",
                manifest.schema,
                ns_bound.bound_path.display()
            ),
        ));
    }

    let mut namespace_updates: Vec<NamespaceDiff> = Vec::new();
    for (name, binding) in &mut manifest.bindings {
        let cur_norm = binding
            .hash
            .trim()
            .strip_prefix('#')
            .unwrap_or(binding.hash.trim())
            .to_ascii_lowercase();
        if cur_norm.bytes().all(|b| b.is_ascii_hexdigit()) {
            if cur_norm.len() == 64 {
                if cur_norm == from_hex && cur_norm != to_hex {
                    let old_hash = binding.hash.clone();
                    let had_prefix = old_hash.trim().starts_with('#');
                    let new_hash = if had_prefix {
                        format!("#{to_hex}")
                    } else {
                        to_hex.clone()
                    };
                    binding.history.push(old_hash.clone());
                    binding.hash = new_hash.clone();
                    namespace_updates.push(NamespaceDiff {
                        name: name.clone(),
                        old_hash,
                        new_hash,
                        history_len_after: binding.history.len(),
                    });
                }
            } else if (8..64).contains(&cur_norm.len()) && from_hex.starts_with(&cur_norm) {
                return Err(RefinementError::new(
                    E_PROPAGATE_ABBREVIATED_HASH,
                    format!(
                        "namespace binding `{name}` uses abbreviated hash `{}` ({} hex chars) matching prefix of --from `{from_hex}`; refusing to guess whether it aliases --from or another function",
                        binding.hash,
                        cur_norm.len()
                    ),
                ));
            }
        }
    }

    let nssa_files = collect_nssa_files_sorted(&root_canon, args.apply)?;
    let mut file_diffs: Vec<FileDiff> = Vec::new();
    let mut pending_writes: Vec<PendingSourceWrite> = Vec::new();

    // R46-P2-3 & R47-P2-5: Confine source reads in BOTH `--dry-run` AND `--apply` modes via
    // `open_bound_regular_file_no_symlink` (`verify_safe_parent_dir_chain` + `O_NOFOLLOW` +
    // `(dev, ino)` verification BEFORE reading bytes) and enforce strictly injective canonical
    // relative receipt paths!
    for file_path in &nssa_files {
        let bound = open_bound_regular_file_no_symlink(file_path, Some(&root_canon), Some(my_uid))?;
        let rel_path = canonical_relative_receipt_path(&root_canon, &bound.bound_path)?;
        let orig = String::from_utf8(bound.bytes.clone()).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!(
                    "source file {} is not valid UTF-8: {e}",
                    bound.bound_path.display()
                ),
            )
        })?;
        let (rewritten, replacements, modified_lines) =
            rewrite_nssa_source(&orig, &from_hex, &to_hex)?;
        if !replacements.is_empty() {
            let old_blake3 = blake3_domain("noble-nssa-file/v1", orig.as_bytes());
            let new_blake3 = blake3_domain("noble-nssa-file/v1", rewritten.as_bytes());
            let orig_dest_blake3 = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes);
            let rewritten_dest_blake3 =
                blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, rewritten.as_bytes());
            file_diffs.push(FileDiff {
                path: rel_path,
                old_blake3,
                new_blake3,
                replacements,
                modified_lines,
            });
            pending_writes.push(PendingSourceWrite {
                bound,
                orig,
                orig_dest_blake3,
                rewritten,
                rewritten_dest_blake3,
            });
        }
    }

    let total_site_replacements: usize = file_diffs.iter().map(|f| f.replacements.len()).sum();
    let total_changes = namespace_updates.len() + total_site_replacements;

    if args.apply && total_changes > 0 {
        // R43-P2-4, R45-P1-1, R46-P1-1, R47-P1-1, R47-P1-2, R47-P2-1, R48-P1-1, R50-P1-1:
        // While holding `_workspace_lock`, preflight ALL bound source targets AND the bound
        // namespace manifest (owner UID, non-group/world-writable, non-setgid parent dir chain,
        // and strictly owner-only `(mode & 0o077) == 0` target mode) BEFORE modifying ANY file!
        for pending in &pending_writes {
            if pending.bound.parent_canon.join(&pending.bound.file_name) != pending.bound.bound_path
            {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "bound source path {} disagrees with canonical parent/basename",
                        pending.bound.bound_path.display()
                    ),
                ));
            }
            verify_no_symlink_components_under_root(&root_canon, &pending.bound.bound_path)?;
            #[cfg(unix)]
            {
                verify_safe_parent_dir_chain(
                    &pending.bound.parent_canon,
                    Some(&root_canon),
                    Some(my_uid),
                )?;
                verify_regular_file_mode_and_owner_safe(
                    &pending.bound.bound_path,
                    pending.bound.uid,
                    pending.bound.mode,
                    my_uid,
                )?;
            }
        }
        let rendered_manifest = if !namespace_updates.is_empty() {
            if ns_bound.parent_canon.join(&ns_bound.file_name) != ns_bound.bound_path {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "bound namespace path {} disagrees with canonical parent/basename",
                        ns_bound.bound_path.display()
                    ),
                ));
            }
            verify_no_symlink_components_under_root(&ns_bound.parent_canon, &ns_bound.bound_path)?;
            #[cfg(unix)]
            {
                verify_safe_parent_dir_chain(
                    &ns_bound.parent_canon,
                    Some(&ns_bound.parent_canon),
                    Some(my_uid),
                )?;
                verify_regular_file_mode_and_owner_safe(
                    &ns_bound.bound_path,
                    ns_bound.uid,
                    ns_bound.mode,
                    my_uid,
                )?;
            }
            let mut rendered = serde_json::to_string_pretty(&manifest).map_err(|e| {
                RefinementError::new(
                    "E_IO",
                    format!("failed serializing namespace manifest: {e}"),
                )
            })?;
            rendered.push('\n');
            Some(rendered)
        } else {
            None
        };

        let mut written_sources: Vec<WrittenSourceRollback<'_>> =
            Vec::with_capacity(pending_writes.len());
        for pending in &pending_writes {
            #[cfg(unix)]
            let expected_id = Some((pending.bound.dev, pending.bound.ino));
            #[cfg(not(unix))]
            let expected_id = None;
            #[cfg(unix)]
            let expected_mode = Some(pending.bound.mode & 0o7777);
            #[cfg(not(unix))]
            let expected_mode = None;
            match write_regular_file_atomic_no_symlink(
                &pending.bound.bound_path,
                Some(&root_canon),
                pending.rewritten.as_bytes(),
                Some(&pending.bound.perms),
                expected_id,
                expected_mode,
                Some(pending.orig_dest_blake3.as_str()),
            ) {
                Ok(outcome) => {
                    written_sources.push(WrittenSourceRollback {
                        bound: &pending.bound,
                        orig_bytes: pending.orig.as_bytes(),
                        orig_perms: outcome.orig_perms,
                        new_identity: outcome.new_identity,
                        #[cfg(unix)]
                        expected_mode: pending.bound.mode & 0o7777,
                        written_dest_blake3: pending.rewritten_dest_blake3.as_str(),
                    });
                }
                Err(err) => {
                    return Err(rollback_written_sources(&written_sources, &root_canon, err));
                }
            }
        }

        if let Some(rendered_ns) = rendered_manifest {
            #[cfg(unix)]
            let ns_expected_id = Some((ns_bound.dev, ns_bound.ino));
            #[cfg(not(unix))]
            let ns_expected_id = None;
            #[cfg(unix)]
            let ns_expected_mode = Some(ns_bound.mode & 0o7777);
            #[cfg(not(unix))]
            let ns_expected_mode = None;
            if let Err(err) = write_regular_file_atomic_no_symlink(
                &ns_bound.bound_path,
                Some(&ns_bound.parent_canon),
                rendered_ns.as_bytes(),
                Some(&ns_bound.perms),
                ns_expected_id,
                ns_expected_mode,
                Some(ns_orig_dest_blake3.as_str()),
            ) {
                return Err(rollback_written_sources(&written_sources, &root_canon, err));
            }
        }
    }
    drop(_workspace_lock);

    // Deterministic BLAKE3 propagation receipt (identical between dry-run and `--apply`!)
    let receipt_payload = json!({
        "schema": PROPAGATION_RECEIPT_SCHEMA,
        "from_hash": from_hex,
        "to_hash": to_hex,
        "namespace_updates": namespace_updates,
        "file_diffs": file_diffs,
    });
    let receipt_bytes = serde_json::to_vec(&receipt_payload).unwrap_or_default();
    let propagation_blake3 = blake3_domain(PROPAGATION_RECEIPT_DOMAIN, &receipt_bytes);

    Ok(json!({
        "status": "ok",
        "schema": PROPAGATION_RECEIPT_SCHEMA,
        "confinement_model": PROPAGATE_CONFINEMENT_MODEL,
        "writer_serialization": PROPAGATE_WRITER_SERIALIZATION,
        "mode": if args.apply { "apply" } else { "dry-run" },
        "applied": args.apply && total_changes > 0,
        "idempotent_noop": total_changes == 0,
        "from_hash": from_hex,
        "to_hash": to_hex,
        "files_scanned": nssa_files.len(),
        "files_modified": file_diffs.len(),
        "namespace_updates_count": namespace_updates.len(),
        "site_replacements_count": total_site_replacements,
        "total_changes": total_changes,
        "namespace_updates": namespace_updates,
        "file_diffs": file_diffs,
        "propagation_blake3": propagation_blake3,
    }))
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

