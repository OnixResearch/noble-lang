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
use noble_pcc_legacy::refinement_store::RefinementError;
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
    current_effective_uid().map_err(|e| {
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

#[cfg(test)]
mod tests {
    use super::*;

    static TEST_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

    struct TempDirGuard {
        path: PathBuf,
    }

    impl TempDirGuard {
        fn new(prefix: &str) -> Result<Self, RefinementError> {
            let base = std::env::temp_dir();
            let pid = std::process::id();
            for _ in 0..64 {
                let seq = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
                let nanos = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_nanos();
                let dir = base.join(format!("{prefix}_{pid}_{seq}_{nanos}"));
                let mut builder = std::fs::DirBuilder::new();
                #[cfg(unix)]
                {
                    use std::os::unix::fs::DirBuilderExt as _;
                    builder.mode(0o700);
                }
                match builder.create(&dir) {
                    Ok(()) => return Ok(Self { path: dir }),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        return Err(RefinementError::new(
                            "E_IO",
                            format!("failed creating private temp dir {}: {e}", dir.display()),
                        ));
                    }
                }
            }
            Err(RefinementError::new(
                "E_IO",
                "exhausted attempts creating private test temp dir",
            ))
        }
    }

    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }

    fn to_args(slice: &[&str]) -> Vec<String> {
        slice.iter().map(|s| (*s).to_string()).collect()
    }

    fn set_mode_0600(path: &Path) {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600)).unwrap();
        }
        #[cfg(not(unix))]
        {
            let _ = path;
        }
    }

    #[test]
    fn propagate_hash_dry_run_apply_history_and_idempotency() {
        let tmp = TempDirGuard::new("noble_prop_unit").unwrap();
        let h_old = "11223344556677889900aabbccddeeff11223344556677889900aabbccddeeff";
        let h_new = "ffeeddccbbaa00998877665544332211ffeeddccbbaa00998877665544332211";

        let ns_path = tmp.path.join("noble-ns.json");
        let ns_json = json!({
            "schema": NAMESPACE_MANIFEST_SCHEMA,
            "bindings": {
                "rwkv_poly": {
                    "hash": h_old,
                    "history": []
                }
            }
        });
        std::fs::write(&ns_path, serde_json::to_string_pretty(&ns_json).unwrap()).unwrap();

        let f1 = tmp.path.join("caller_a.nssa");
        let f2 = tmp.path.join("caller_b.nssa");
        std::fs::write(
            &f1,
            format!(
                "# comment mentioning #{h_old} must stay untouched\n\
fn caller_a(%a: i64, %b: i64) -> i64 {{\n\
  %r = call #{h_old}(%a, %b) // inline comment #{h_old}\n\
  ret %r\n\
}}\n"
            ),
        )
        .unwrap();
        std::fs::write(
            &f2,
            format!(
                "fn caller_b(%x: i64, %y: i64) -> i64 {{\n\
  %r = call #{h_old}(%x, %y)\n\
  ret %r\n\
}}\n"
            ),
        )
        .unwrap();

        // Dry-run must NOT modify files (and works on default 0o644 repo files!)
        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: tmp.path.clone(),
            apply: false,
        })
        .unwrap();
        assert_eq!(dry["mode"], "dry-run");
        assert_eq!(dry["applied"], false);
        assert_eq!(dry["namespace_updates_count"], 1);
        assert_eq!(dry["site_replacements_count"], 2);
        assert!(std::fs::read_to_string(&f1)
            .unwrap()
            .contains(&format!("call #{h_old}")));

        // R47-P1-1: `--apply` requires strictly owner-only permissions (`0o600`).
        set_mode_0600(&ns_path);
        set_mode_0600(&f1);
        set_mode_0600(&f2);

        #[cfg(unix)]
        {
            // Apply must match dry-run receipt bit-for-bit and update files + history[]
            let applied = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: tmp.path.clone(),
                apply: true,
            })
            .unwrap();
            assert_eq!(applied["mode"], "apply");
            assert_eq!(applied["applied"], true);
            assert_eq!(dry["propagation_blake3"], applied["propagation_blake3"]);

            let f1_after = std::fs::read_to_string(&f1).unwrap();
            assert!(f1_after.contains(&format!("call #{h_new}(%a, %b)")));
            assert!(f1_after.contains(&format!("# comment mentioning #{h_old}")));
            assert!(f1_after.contains(&format!("// inline comment #{h_old}")));

            let f2_after = std::fs::read_to_string(&f2).unwrap();
            assert!(f2_after.contains(&format!("call #{h_new}(%x, %y)")));

            let ns_after: NamespaceManifest =
                serde_json::from_str(&std::fs::read_to_string(&ns_path).unwrap()).unwrap();
            assert_eq!(ns_after.bindings["rwkv_poly"].hash, h_new);
            assert_eq!(
                ns_after.bindings["rwkv_poly"].history,
                vec![h_old.to_string()]
            );

            // Re-running MUST be idempotent (0 diffs)
            let rerun = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: tmp.path.clone(),
                apply: true,
            })
            .unwrap();
            assert_eq!(rerun["total_changes"], 0);
            assert_eq!(rerun["idempotent_noop"], true);
        }
        #[cfg(not(unix))]
        {
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: tmp.path.clone(),
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[cfg(unix)]
    #[test]
    fn r43_p2_d_propagate_hash_apply_confined_to_src_dir_no_symlink_escape() {
        use std::os::unix::fs::symlink;

        let tmp = TempDirGuard::new("noble_r43_p2_d_confined").unwrap();
        let src_dir = tmp.path.join("src");
        let outside_dir = tmp.path.join("outside");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::create_dir_all(&outside_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        let ns_json = json!({
            "schema": NAMESPACE_MANIFEST_SCHEMA,
            "bindings": {
                "target_fn": { "hash": h_old, "history": [] }
            }
        });
        std::fs::write(&ns_path, serde_json::to_string_pretty(&ns_json).unwrap()).unwrap();
        set_mode_0600(&ns_path);

        // In-tree regular file (with UTF-8 comment too!) MUST be updated cleanly.
        let in_tree_file = src_dir.join("in_tree.nssa");
        let in_tree_orig = format!(
            "// UTF-8 comment λ∀∃🚀\nfn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n"
        );
        std::fs::write(&in_tree_file, &in_tree_orig).unwrap();
        set_mode_0600(&in_tree_file);

        // Outside files referenced via (a) symlinked `.nssa` file AND (b) symlinked subdirectory!
        let outside_file = outside_dir.join("secret_outside.nssa");
        let outside_sub_dir = outside_dir.join("sub");
        std::fs::create_dir_all(&outside_sub_dir).unwrap();
        let outside_sub_file = outside_sub_dir.join("nested_outside.nssa");
        let outside_orig = format!("fn ext(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&outside_file, &outside_orig).unwrap();
        std::fs::write(&outside_sub_file, &outside_orig).unwrap();

        symlink(&outside_file, src_dir.join("escape_file.nssa")).unwrap();
        symlink(&outside_sub_dir, src_dir.join("escape_dir")).unwrap();

        let res = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect("propagate-hash --apply must succeed on in-tree files while skipping symlinks");
        assert_eq!(res["applied"], true);
        assert_eq!(res["site_replacements_count"], 1);
        assert_eq!(res["files_modified"], 1);
        assert_eq!(res["files_scanned"], 1);

        // In-tree regular file updated!
        let in_tree_after = std::fs::read_to_string(&in_tree_file).unwrap();
        assert!(in_tree_after.contains(&format!("call #{h_new}(%x)")));

        // BOTH outside files (symlinked file AND symlinked directory target) MUST be 100% UNMODIFIED!
        assert_eq!(
            std::fs::read_to_string(&outside_file).unwrap(),
            outside_orig,
            "symlinked outside .nssa file MUST NOT be modified"
        );
        assert_eq!(
            std::fs::read_to_string(&outside_sub_file).unwrap(),
            outside_orig,
            "outside .nssa file inside symlinked subdirectory MUST NOT be modified"
        );

        // Symlinked `--ns` target inside workspace MUST fail closed with `E_PROPAGATE_SYMLINK_FORBIDDEN`!
        let outside_ns = outside_dir.join("outside-ns.json");
        std::fs::write(&outside_ns, serde_json::to_string_pretty(&ns_json).unwrap()).unwrap();
        let sym_ns = src_dir.join("sym-ns.json");
        symlink(&outside_ns, &sym_ns).unwrap();
        let err_ns = run_propagate_hash(&PropagateHashArgs {
            ns_path: sym_ns,
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect_err("symlinked --ns manifest MUST fail closed");
        assert_eq!(err_ns.code, E_PROPAGATE_SYMLINK_FORBIDDEN);
    }

    #[cfg(unix)]
    #[test]
    fn r44_p2_4_propagate_hash_source_first_rollback_and_confinement_model() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r44_p2_4_prop_rollback").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1111111111111111111111111111111111111111111111111111111111111111";
        let h_new = "2222222222222222222222222222222222222222222222222222222222222222";

        let ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_orig).unwrap();
        set_mode_0600(&ns_path);

        let sub_dir = src_dir.join("z_sub");
        std::fs::create_dir_all(&sub_dir).unwrap();
        let file_a = src_dir.join("a.nssa");
        let file_b = sub_dir.join("b.nssa");
        let orig_a = format!("fn a(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        let orig_b = format!("fn b(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&file_a, &orig_a).unwrap();
        std::fs::write(&file_b, &orig_b).unwrap();
        set_mode_0600(&file_a);
        set_mode_0600(&file_b);

        // 1. Dry-run exposes honest confinement_model + writer_serialization!
        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .unwrap();
        assert_eq!(dry["confinement_model"], PROPAGATE_CONFINEMENT_MODEL);
        assert_eq!(dry["writer_serialization"], PROPAGATE_WRITER_SERIALIZATION);

        // 2. Make `z_sub` read-only (0o555) so `a.nssa` writes FIRST while holding the advisory
        //    manifest lock, then `z_sub/b.nssa` temp-file creation fails -> `a.nssa` MUST roll
        //    back cleanly to `orig_a` and `noble-ns.json` MUST remain untouched!
        std::fs::set_permissions(&sub_dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        let res_fail = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        });
        // Restore permissions immediately so TempDirGuard cleans up cleanly even on assertion failure!
        std::fs::set_permissions(&sub_dir, std::fs::Permissions::from_mode(0o755)).unwrap();

        let err = res_fail.expect_err("read-only source subdir MUST fail apply and roll back");
        assert_eq!(err.code, "E_IO");
        assert_eq!(
            std::fs::read_to_string(&file_a).unwrap(),
            orig_a,
            "a.nssa MUST be rolled back when later source write fails"
        );
        assert_eq!(
            std::fs::read_to_string(&file_b).unwrap(),
            orig_b,
            "z_sub/b.nssa MUST remain untouched on failure"
        );
        assert_eq!(
            std::fs::read_to_string(&ns_path).unwrap(),
            ns_orig,
            "noble-ns.json MUST remain untouched on failure"
        );

        // 3. With writable `z_sub`, `--apply` succeeds and exposes `confinement_model` +
        //    `writer_serialization`!
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .unwrap();
        assert_eq!(ok["applied"], true);
        assert_eq!(ok["confinement_model"], PROPAGATE_CONFINEMENT_MODEL);
        assert_eq!(ok["writer_serialization"], PROPAGATE_WRITER_SERIALIZATION);
        assert!(std::fs::read_to_string(&file_a).unwrap().contains(h_new));
        assert!(std::fs::read_to_string(&file_b).unwrap().contains(h_new));
        assert!(std::fs::read_to_string(&ns_path).unwrap().contains(h_new));
    }

    #[cfg(unix)]
    #[test]
    fn r45_p2_5_propagate_hash_preserves_0600_file_permissions() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r45_p2_5_perms").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "secret_fn": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_orig).unwrap();
        std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();

        let f = src_dir.join("a_secret.nssa");
        let orig_src = format!(
            "fn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n"
        );
        std::fs::write(&f, &orig_src).unwrap();
        std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o600)).unwrap();
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o600
        );

        let ro_sub = src_dir.join("z_ro_sub");
        std::fs::create_dir_all(&ro_sub).unwrap();
        let f_sub = ro_sub.join("b.nssa");
        std::fs::write(&f_sub, &orig_src).unwrap();
        std::fs::set_permissions(&f_sub, std::fs::Permissions::from_mode(0o600)).unwrap();

        // 1. Rollback path (read-only `z_ro_sub` fails AFTER `a_secret.nssa` is written while
        //    holding the manifest lock) MUST restore BOTH original bytes AND `0o600` mode!
        std::fs::set_permissions(&ro_sub, std::fs::Permissions::from_mode(0o555)).unwrap();
        let err = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect_err("read-only z_ro_sub MUST trigger rollback");
        std::fs::set_permissions(&ro_sub, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(err.code, "E_IO");
        assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o600,
            "rolled-back .nssa file MUST preserve 0o600 permissions"
        );

        // 2. Successful `propagate-hash --apply` MUST preserve `0o600` permissions on BOTH `.nssa`
        //    and `noble-ns.json`!
        let applied = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .unwrap();
        assert_eq!(applied["applied"], true);
        assert!(std::fs::read_to_string(&f).unwrap().contains(h_new));
        assert!(std::fs::read_to_string(&ns_path).unwrap().contains(h_new));
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o600,
            "propagate-hash --apply MUST preserve 0o600 permissions on .nssa file"
        );
        assert_eq!(
            std::fs::symlink_metadata(&ns_path)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o600,
            "propagate-hash --apply MUST preserve 0o600 permissions on noble-ns.json"
        );
    }

    #[cfg(unix)]
    #[test]
    fn r46_p1_1_propagate_hash_refuses_group_or_world_writable_parent_dir() {
        use std::os::unix::fs::PermissionsExt as _;

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        for unsafe_mode in [0o777u32, 0o775u32] {
            let tmp = TempDirGuard::new("noble_r46_p1_1_unsafe_dir").unwrap();
            let dir = tmp.path.join("shared");
            std::fs::create_dir_all(&dir).unwrap();

            let ns_path = dir.join("noble-ns.json");
            let ns_orig = format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            );
            std::fs::write(&ns_path, &ns_orig).unwrap();
            std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();

            let nssa_path = dir.join("caller.nssa");
            let nssa_orig = format!(
                "fn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n"
            );
            std::fs::write(&nssa_path, &nssa_orig).unwrap();
            std::fs::set_permissions(&nssa_path, std::fs::Permissions::from_mode(0o600)).unwrap();

            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(unsafe_mode)).unwrap();

            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: dir.clone(),
                apply: true,
            })
            .expect_err("group/world-writable parent directory MUST fail closed on apply");

            // Restore safe permissions before assertions so TempDirGuard always cleans up cleanly.
            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();

            assert_eq!(
                err.code, E_PROPAGATE_UNSAFE_PARENT_DIR,
                "mode {:04o} MUST fail closed with E_PROPAGATE_UNSAFE_PARENT_DIR",
                unsafe_mode
            );
            assert_eq!(
                std::fs::read_to_string(&nssa_path).unwrap(),
                nssa_orig,
                "caller.nssa MUST remain unmodified when parent dir is unsafe"
            );
            assert_eq!(
                std::fs::read_to_string(&ns_path).unwrap(),
                ns_orig,
                "noble-ns.json MUST remain unmodified when parent dir is unsafe"
            );
            assert_eq!(
                std::fs::symlink_metadata(&nssa_path)
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o600,
                "caller.nssa permissions MUST remain unmodified"
            );
            assert_eq!(
                std::fs::symlink_metadata(&ns_path)
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o600,
                "noble-ns.json permissions MUST remain unmodified"
            );
        }

        // Also verify direct `write_regular_file_atomic_no_symlink` (used on rollback as well as
        // apply) refuses a `0o775` / `0o777` parent directory AND a non-sticky `0o777` ancestor!
        let tmp = TempDirGuard::new("noble_r46_p1_1_ancestor").unwrap();
        let outer = tmp.path.join("outer_writable");
        let inner = outer.join("inner_private");
        std::fs::create_dir_all(&inner).unwrap();
        let f = inner.join("a.nssa");
        std::fs::write(&f, "orig\n").unwrap();
        set_mode_0600(&f);
        std::fs::set_permissions(&inner, std::fs::Permissions::from_mode(0o700)).unwrap();
        std::fs::set_permissions(&outer, std::fs::Permissions::from_mode(0o777)).unwrap();

        let err_anc =
            write_regular_file_atomic_no_symlink(&f, Some(&inner), b"new\n", None, None, Some(0o600), None)
                .unwrap_err();
        std::fs::set_permissions(&outer, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(err_anc.code, E_PROPAGATE_UNSAFE_PARENT_DIR);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), "orig\n");
    }

    #[test]
    fn r46_p2_3_propagate_hash_never_rewrites_quoted_nominal_salt_or_comments() {
        let tmp = TempDirGuard::new("noble_r46_p2_3_quotes").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "target_fn": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        let salt_line = format!(
            "type Tag = \" call #{h_old} |> #{h_old} slice.map #{h_old} \\\" call #{h_old} \\\" \" i64"
        );
        let slash_comment_line = format!("// call #{h_old} |> #{h_old}");
        let hash_comment_line = format!("  # call #{h_old} |> #{h_old}");
        let call_line_before = format!("  %r = call #{h_old}(%x) // call #{h_old}");
        let call_line_after = format!("  %r = call #{h_new}(%x) // call #{h_old}");

        let orig_src = format!(
            "{salt_line}\n{slash_comment_line}\n{hash_comment_line}\nfn caller(%x: i64) -> i64 {{\n{call_line_before}\n  ret %r\n}}\n"
        );
        let expected_src = format!(
            "{salt_line}\n{slash_comment_line}\n{hash_comment_line}\nfn caller(%x: i64) -> i64 {{\n{call_line_after}\n  ret %r\n}}\n"
        );

        let f = src_dir.join("nominal.nssa");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("propagate-hash dry-run must succeed");
        assert_eq!(dry["applied"], false);
        assert_eq!(
            dry["site_replacements_count"], 1,
            "ONLY the single real unquoted call site MUST be rewritten"
        );
        assert_eq!(
            dry["file_diffs"][0]["modified_lines"][0]["new_line"],
            call_line_after
        );
        assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);

        #[cfg(unix)]
        {
            let res = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect("propagate-hash --apply must succeed");

            assert_eq!(res["applied"], true);
            assert_eq!(
                res["site_replacements_count"], 1,
                "ONLY the single real unquoted call site MUST be rewritten"
            );
            assert_eq!(
                std::fs::read_to_string(&f).unwrap(),
                expected_src,
                "quoted nominal type salt and // / # comments MUST be preserved byte-for-byte"
            );
        }
        #[cfg(not(unix))]
        {
            let _ = expected_src;
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[cfg(unix)]
    #[test]
    fn r47_p1_1_propagate_hash_binds_ns_once_and_rejects_dest_identity_change() {
        use std::os::unix::fs::{symlink, MetadataExt as _, PermissionsExt as _};

        let tmp = TempDirGuard::new("noble_r47_p1_1_bind").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let real_ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&real_ns_path, &ns_orig).unwrap();
        std::fs::set_permissions(&real_ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();

        let src_file = src_dir.join("a.nssa");
        let orig_src =
            format!("fn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&src_file, &orig_src).unwrap();
        std::fs::set_permissions(&src_file, std::fs::Permissions::from_mode(0o600)).unwrap();

        let my_uid = current_propagate_effective_uid().unwrap();

        // 1. `open_bound_regular_file_no_symlink` binds canonical parent, basename, `(dev, ino)`,
        //    and reads bytes from the single `O_NOFOLLOW` descriptor; symlink target fails closed!
        let bound = open_bound_regular_file_no_symlink(&src_file, Some(&src_dir), Some(my_uid))
            .expect("binding regular in-tree file must succeed");
        assert_eq!(bound.bound_path, bound.parent_canon.join(&bound.file_name));
        assert_eq!(bound.bytes, orig_src.as_bytes());
        assert_eq!(bound.uid, my_uid);

        let sym_file = src_dir.join("sym.nssa");
        symlink(&src_file, &sym_file).unwrap();
        let err_sym = open_bound_regular_file_no_symlink(&sym_file, Some(&src_dir), Some(my_uid))
            .expect_err("symlinked file MUST fail closed with E_PROPAGATE_SYMLINK_FORBIDDEN");
        assert_eq!(err_sym.code, E_PROPAGATE_SYMLINK_FORBIDDEN);
        std::fs::remove_file(&sym_file).unwrap();

        // 2. Swapping destination inode before atomic replacement MUST fail closed with
        //    `E_PROPAGATE_DEST_IDENTITY_CHANGED` without modifying the swapped file!
        let swap_tmp = src_dir.join("a_swapped.tmp");
        std::fs::write(&swap_tmp, "swapped-content\n").unwrap();
        std::fs::set_permissions(&swap_tmp, std::fs::Permissions::from_mode(0o600)).unwrap();
        std::fs::rename(&swap_tmp, &src_file).unwrap();
        let new_meta = std::fs::symlink_metadata(&src_file).unwrap();
        assert_ne!((new_meta.dev(), new_meta.ino()), (bound.dev, bound.ino));

        let err_id = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            b"should-not-overwrite\n",
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes)),
        )
        .expect_err("swapped destination inode MUST fail closed");
        assert_eq!(err_id.code, E_PROPAGATE_DEST_IDENTITY_CHANGED);
        assert_eq!(
            std::fs::read_to_string(&src_file).unwrap(),
            "swapped-content\n",
            "swapped destination file MUST remain untouched"
        );

        // Restore `src_file` and verify symlinked parent to `--ns` binds once to canonical
        // workspace `src_dir` and updates cleanly!
        std::fs::write(&src_file, &orig_src).unwrap();
        std::fs::set_permissions(&src_file, std::fs::Permissions::from_mode(0o600)).unwrap();
        let sym_ns_dir = tmp.path.join("link_ns");
        symlink(&src_dir, &sym_ns_dir).unwrap();
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: sym_ns_dir.join("noble-ns.json"),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect("bound namespace parent MUST succeed");
        assert_eq!(ok["applied"], true);
        assert!(std::fs::read_to_string(&real_ns_path)
            .unwrap()
            .contains(h_new));
    }

    #[cfg(unix)]
    #[test]
    fn r47_p1_2_propagate_hash_rejects_group_exclusive_0640_and_setgid_dir() {
        use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        // 1. Unit check of `verify_regular_file_mode_and_owner_safe`:
        let p = Path::new("/tmp/check.nssa");
        // Rejects mismatched owner UID and special bits (`0o7000`) with
        // `E_PROPAGATE_GROUP_ACCESS_WIDENING`.
        for (uid, mode, exp_uid) in [
            (1001, 0o600, 1000),
            (1000, 0o4600, 1000),
            (1000, 0o2644, 1000),
            (1000, 0o1644, 1000),
        ] {
            let err = verify_regular_file_mode_and_owner_safe(p, uid, mode, exp_uid)
                .expect_err("unsafe owner/special mode MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_GROUP_ACCESS_WIDENING);
        }
        // R47-P1-1: Rejects ALL non-owner-accessible modes (`(mode & 0o077) != 0`, including
        // `0o644`, `0o640`, `0o664`, `0o666`, `0o646`, `0o750`, `0o755`, `0o604`) with
        // `E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN`!
        for mode in [0o644u32, 0o640, 0o664, 0o666, 0o646, 0o750, 0o755, 0o604] {
            let err = verify_regular_file_mode_and_owner_safe(p, 1000, mode, 1000)
                .expect_err("non-owner-accessible mode MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN);
        }
        // Allows strictly owner-only modes (`0o600`, `0o400`, `0o700`).
        for mode in [0o600u32, 0o400, 0o700] {
            verify_regular_file_mode_and_owner_safe(p, 1000, mode, 1000).unwrap();
        }

        // 2. Both `0o640` AND `0o644` `.nssa` / `noble-ns.json` files MUST fail closed with
        //    `E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN` in preflight BEFORE modifying ANY file!
        let tmp = TempDirGuard::new("noble_r47_p1_2_0640").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_orig).unwrap();
        std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();

        let f_ok = src_dir.join("a_owner_only.nssa");
        let f_bad = src_dir.join("b_non_owner.nssa");
        let orig_a = format!("fn a(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        let orig_b = format!("fn b(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f_ok, &orig_a).unwrap();
        std::fs::write(&f_bad, &orig_b).unwrap();
        std::fs::set_permissions(&f_ok, std::fs::Permissions::from_mode(0o600)).unwrap();

        for bad_mode in [0o640u32, 0o644] {
            std::fs::set_permissions(&f_bad, std::fs::Permissions::from_mode(bad_mode)).unwrap();
            let err_bad = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("non-owner .nssa file MUST fail closed before touching any file");
            assert_eq!(err_bad.code, E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN);
            assert_eq!(std::fs::read_to_string(&f_ok).unwrap(), orig_a);
            assert_eq!(std::fs::read_to_string(&f_bad).unwrap(), orig_b);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_orig);
        }

        // Also test `0o640` and `0o644` on `noble-ns.json` itself!
        std::fs::set_permissions(&f_bad, std::fs::Permissions::from_mode(0o600)).unwrap();
        for bad_mode in [0o640u32, 0o644] {
            std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(bad_mode)).unwrap();
            let err_ns = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("non-owner noble-ns.json MUST fail closed before touching any .nssa file");
            assert_eq!(err_ns.code, E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN);
            assert_eq!(std::fs::read_to_string(&f_ok).unwrap(), orig_a);
            assert_eq!(std::fs::read_to_string(&f_bad).unwrap(), orig_b);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_orig);
        }

        // 3. A `0o2755` (setgid) parent directory MUST fail closed BEFORE touching any file!
        std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();
        std::fs::set_permissions(&src_dir, std::fs::Permissions::from_mode(0o2755)).unwrap();
        let dir_mode = std::fs::symlink_metadata(&src_dir).unwrap().mode() & 0o7777;
        assert_eq!(
            dir_mode, 0o2755,
            "test precondition: setgid bit 0o2000 must be set on src_dir"
        );
        let err_setgid = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect_err("2755 setgid parent dir MUST fail closed");
        std::fs::set_permissions(&src_dir, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(err_setgid.code, E_PROPAGATE_UNSAFE_PARENT_DIR);
        assert_eq!(std::fs::read_to_string(&f_ok).unwrap(), orig_a);
        assert_eq!(std::fs::read_to_string(&f_bad).unwrap(), orig_b);
        assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_orig);

        // 4. Strictly owner-only (`0o600` and `0o400`) regular files in an owner-only `0o755`/`0o700`
        //    directory MUST succeed and preserve their exact modes!
        std::fs::set_permissions(&f_bad, std::fs::Permissions::from_mode(0o400)).unwrap();
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect("0o600 and 0o400 owner-only files in safe dirs MUST succeed");
        assert_eq!(ok["applied"], true);
        assert_eq!(
            std::fs::symlink_metadata(&f_ok)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o600
        );
        assert_eq!(
            std::fs::symlink_metadata(&f_bad)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o400
        );
        assert_eq!(
            std::fs::symlink_metadata(&ns_path)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o600
        );
    }

    #[cfg(unix)]
    #[test]
    fn r47_p2_1_propagate_hash_surfaces_rollback_status_and_failures() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r47_p2_1_rollback").unwrap();
        let src_dir = tmp.path.join("src");
        let ro_sub = src_dir.join("z_ro_sub");
        std::fs::create_dir_all(&ro_sub).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        let f = src_dir.join("a.nssa");
        let f_sub = ro_sub.join("b.nssa");
        let orig = format!("fn a(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &orig).unwrap();
        std::fs::write(&f_sub, &orig).unwrap();
        set_mode_0600(&f);
        set_mode_0600(&f_sub);

        // 1. Clean rollback (triggered when `z_ro_sub` is `0o555` AFTER `a.nssa` is written while
        //    holding the advisory manifest lock) surfaces `rollback_attempted: true`,
        //    `rollback_succeeded: true`, `rollback_errors: []` in structured error details.
        std::fs::set_permissions(&ro_sub, std::fs::Permissions::from_mode(0o555)).unwrap();
        let err_ok_rb = run_propagate_hash(&PropagateHashArgs {
            ns_path,
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect_err("read-only z_ro_sub MUST trigger rollback");
        std::fs::set_permissions(&ro_sub, std::fs::Permissions::from_mode(0o755)).unwrap();
        let details = err_ok_rb
            .details
            .as_ref()
            .expect("rollback error MUST attach structured details");
        assert_eq!(details["rollback_attempted"], true);
        assert_eq!(details["rollback_succeeded"], true);
        assert_eq!(details["rollback_errors"], json!([]));

        // 2. Failed rollback (e.g. destination inode swapped or parent became read-only) MUST
        //    NEVER be silently discarded: surfaces `rollback_succeeded: false`, non-empty
        //    `rollback_errors`, and explicit `"ROLLBACK FAILED"` summary in `err.message`!
        let my_uid = current_propagate_effective_uid().unwrap();
        let bound = open_bound_regular_file_no_symlink(&f, Some(&src_dir), Some(my_uid)).unwrap();
        let orig_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes);
        let updated_bytes = b"updated\n";
        let updated_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, updated_bytes);
        let outcome = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            updated_bytes,
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&orig_digest),
        )
        .unwrap();

        // Swap the inode so rollback fails closed with `E_PROPAGATE_DEST_IDENTITY_CHANGED`!
        let swapped = src_dir.join("swap.tmp");
        std::fs::write(&swapped, "external-write\n").unwrap();
        set_mode_0600(&swapped);
        std::fs::rename(&swapped, &f).unwrap();

        let written = vec![WrittenSourceRollback {
            bound: &bound,
            orig_bytes: orig.as_bytes(),
            orig_perms: outcome.orig_perms,
            new_identity: outcome.new_identity,
            expected_mode: bound.mode & 0o7777,
            written_dest_blake3: &updated_digest,
        }];
        let err_failed_rb = rollback_written_sources(
            &written,
            &src_dir,
            RefinementError::new("E_IO", "simulated manifest publish failure"),
        );
        assert!(
            err_failed_rb.message.contains("ROLLBACK FAILED"),
            "failed rollback MUST summarize failure in error message: {}",
            err_failed_rb.message
        );
        let rb_details = err_failed_rb.details.as_ref().unwrap();
        assert_eq!(rb_details["rollback_attempted"], true);
        assert_eq!(rb_details["rollback_succeeded"], false);
        let rb_errs = rb_details["rollback_errors"].as_array().unwrap();
        assert_eq!(rb_errs.len(), 1);
        assert!(
            rb_errs[0]
                .as_str()
                .unwrap()
                .contains(E_PROPAGATE_DEST_IDENTITY_CHANGED),
            "rollback_errors MUST surface the exact rollback error code: {:?}",
            rb_errs
        );
    }

    #[test]
    fn r47_p2_2_inline_hash_comment_after_call_is_never_rewritten() {
        let tmp = TempDirGuard::new("noble_r47_p2_2_inline_hash").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "target_fn": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        // Astra's exact example (`fn call # note: call #<old_hash>`) plus additional non-hex
        // inline `#` comment forms (`#note:`, `#deadbeef_foo`, `#dead!`, `|> # note:`,
        // `slice.map # note:`) alongside ONE real `call #<old_hash>(%x)`!
        let line_astra = format!("fn call # note: call #{h_old}");
        let line_nonhex = format!("  %a = call #note: call #{h_old}(%x)");
        let line_underscore = format!("  %b = call #deadbeef_note: call #{h_old}(%x)");
        let line_punct = format!("  %c = call #dead! call #{h_old}(%x)");
        let line_pipe_comment = format!("  %d = %x |> # note: |> #{h_old}");
        let line_map_comment = format!("  %e = slice.map # note: slice.map #{h_old}");
        let line_real_before = format!("  %r = call #{h_old}(%x) # trailing call #{h_old}");
        let line_real_after = format!("  %r = call #{h_new}(%x) # trailing call #{h_old}");

        let orig_src = format!(
            "{line_astra}\n{line_nonhex}\n{line_underscore}\n{line_punct}\n{line_pipe_comment}\n{line_map_comment}\n{line_real_before}\n  ret %r\n}}\n"
        );
        let expected_src = format!(
            "{line_astra}\n{line_nonhex}\n{line_underscore}\n{line_punct}\n{line_pipe_comment}\n{line_map_comment}\n{line_real_after}\n  ret %r\n}}\n"
        );

        let f = src_dir.join("inline_hash.nssa");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("propagate-hash dry-run must succeed");
        assert_eq!(dry["applied"], false);
        assert_eq!(
            dry["site_replacements_count"], 1,
            "ONLY the single real unquoted call site MUST be rewritten"
        );
        assert_eq!(
            dry["file_diffs"][0]["modified_lines"][0]["new_line"],
            line_real_after
        );
        assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);

        #[cfg(unix)]
        {
            let res = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect("propagate-hash --apply must succeed");

            assert_eq!(res["applied"], true);
            assert_eq!(
                res["site_replacements_count"], 1,
                "ONLY the single real unquoted call site MUST be rewritten"
            );
            assert_eq!(
                std::fs::read_to_string(&f).unwrap(),
                expected_src,
                "inline `# note: call #<old_hash>` and all non-hex `#` comments MUST be preserved verbatim"
            );
        }
        #[cfg(not(unix))]
        {
            let _ = expected_src;
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[cfg(unix)]
    #[test]
    fn r47_p2_3_dry_run_confines_source_reads_and_rejects_unsafe_parent_or_symlink() {
        use std::os::unix::fs::{symlink, PermissionsExt as _};

        let tmp = TempDirGuard::new("noble_r47_p2_3_dry_run").unwrap();
        let src_dir = tmp.path.join("src");
        let sub_dir = src_dir.join("unsafe_sub");
        std::fs::create_dir_all(&sub_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = tmp.path.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();

        let nested_file = sub_dir.join("nested.nssa");
        let orig = format!("fn f(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&nested_file, &orig).unwrap();

        // 1. Dry-run MUST reject a group/world-writable or setgid source subdirectory!
        for unsafe_mode in [0o775u32, 0o777u32, 0o2755u32] {
            std::fs::set_permissions(&sub_dir, std::fs::Permissions::from_mode(unsafe_mode))
                .unwrap();
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: false,
            })
            .expect_err("dry-run MUST fail closed on unsafe source subdirectory");
            std::fs::set_permissions(&sub_dir, std::fs::Permissions::from_mode(0o755)).unwrap();
            assert_eq!(
                err.code, E_PROPAGATE_UNSAFE_PARENT_DIR,
                "dry-run mode {:04o} MUST return E_PROPAGATE_UNSAFE_PARENT_DIR",
                unsafe_mode
            );
        }

        // 2. Dry-run MUST reject a symlinked `--ns` manifest!
        let sym_ns = tmp.path.join("sym-ns.json");
        symlink(&ns_path, &sym_ns).unwrap();
        let err_sym_ns = run_propagate_hash(&PropagateHashArgs {
            ns_path: sym_ns,
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect_err("dry-run MUST reject symlinked --ns");
        assert_eq!(err_sym_ns.code, E_PROPAGATE_SYMLINK_FORBIDDEN);

        // 3. Direct `open_bound_regular_file_no_symlink` rejects symlinked subdirectory beneath root!
        let my_uid = current_propagate_effective_uid().unwrap();
        let sym_sub = src_dir.join("sym_sub");
        symlink(&sub_dir, &sym_sub).unwrap();
        let err_sym_sub = open_bound_regular_file_no_symlink(
            &sym_sub.join("nested.nssa"),
            Some(&src_dir),
            Some(my_uid),
        )
        .expect_err("file reached through symlinked subdirectory under root MUST fail closed");
        assert_eq!(err_sym_sub.code, E_PROPAGATE_SYMLINK_FORBIDDEN);
    }

    #[cfg(unix)]
    #[test]
    fn r48_p1_1_propagate_hash_rejects_non_owner_0644_and_0640_modes() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r48_p1_1_owner_only").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_orig).unwrap();

        let f_src = src_dir.join("caller.nssa");
        let orig_src = format!("fn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f_src, &orig_src).unwrap();

        // 1. `--dry-run` STILL succeeds on normal `0o644` files (no file replacement!).
        std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o644)).unwrap();
        std::fs::set_permissions(&f_src, std::fs::Permissions::from_mode(0o644)).unwrap();
        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("dry-run on 0o644 repo files must succeed");
        assert_eq!(dry["applied"], false);
        assert_eq!(dry["site_replacements_count"], 1);

        // 2. `--apply` MUST fail closed with `E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN` on BOTH
        //    `0o644` AND `0o640` (and `0o664`, `0o755`) before touching ANY file!
        set_mode_0600(&ns_path);
        for forbidden_mode in [0o644u32, 0o640, 0o664, 0o755] {
            std::fs::set_permissions(&f_src, std::fs::Permissions::from_mode(forbidden_mode))
                .unwrap();
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("non-owner target mode MUST fail closed on apply");
            assert_eq!(
                err.code, E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN,
                "mode {:04o} MUST return E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN",
                forbidden_mode
            );
            assert_eq!(std::fs::read_to_string(&f_src).unwrap(), orig_src);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_orig);
        }

        // 3. Restricting to `0o600` succeeds and stays `0o600`!
        set_mode_0600(&f_src);
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect("0o600 owner-only targets MUST succeed on apply");
        assert_eq!(ok["applied"], true);
        assert_eq!(
            std::fs::symlink_metadata(&f_src).unwrap().permissions().mode() & 0o777,
            0o600
        );
        assert_eq!(
            std::fs::symlink_metadata(&ns_path).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }

    #[cfg(unix)]
    #[test]
    fn r48_p1_2_propagate_hash_rejects_destination_permission_drift() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r48_p1_2_perm_drift").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let f = src_dir.join("a.nssa");
        let orig = "fn a(%x: i64) -> i64 { ret %x }\n";
        std::fs::write(&f, orig).unwrap();
        set_mode_0600(&f);

        let my_uid = current_propagate_effective_uid().unwrap();
        let bound = open_bound_regular_file_no_symlink(&f, Some(&src_dir), Some(my_uid)).unwrap();
        let orig_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes);

        // 1. Tighten destination inode from `0o600` to `0o400` between bind and apply ->
        //    MUST fail closed with `E_PROPAGATE_DEST_PERMS_CHANGED` leaving `0o400` file untouched!
        std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o400)).unwrap();
        let err_drift = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            b"overwritten\n",
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&orig_digest),
        )
        .expect_err("destination mode drift 0o600 -> 0o400 MUST fail closed");
        assert_eq!(err_drift.code, E_PROPAGATE_DEST_PERMS_CHANGED);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), orig);
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o400,
            "tightened 0o400 permissions MUST remain untouched"
        );

        // 2. Rollback permission drift: apply succeeds at `0o600`, then destination is tightened
        //    to `0o400` before rollback -> rollback MUST fail closed with
        //    `E_PROPAGATE_DEST_PERMS_CHANGED` instead of widening back to `0o600`!
        set_mode_0600(&f);
        let new_bytes = b"updated-apply\n";
        let new_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, new_bytes);
        let outcome = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            new_bytes,
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&orig_digest),
        )
        .expect("matching 0o600 apply must succeed");

        std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o400)).unwrap();
        let written = vec![WrittenSourceRollback {
            bound: &bound,
            orig_bytes: orig.as_bytes(),
            orig_perms: outcome.orig_perms,
            new_identity: outcome.new_identity,
            expected_mode: bound.mode & 0o7777,
            written_dest_blake3: &new_digest,
        }];
        let rb_err = rollback_written_sources(
            &written,
            &src_dir,
            RefinementError::new("E_IO", "simulated failure"),
        );
        let details = rb_err.details.as_ref().unwrap();
        assert_eq!(details["rollback_succeeded"], false);
        let rb_errs = details["rollback_errors"].as_array().unwrap();
        assert!(
            rb_errs[0]
                .as_str()
                .unwrap()
                .contains(E_PROPAGATE_DEST_PERMS_CHANGED),
            "rollback MUST fail closed on permission drift: {:?}",
            rb_errs
        );
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o400
        );
        assert_eq!(std::fs::read(&f).unwrap(), new_bytes);
    }

    #[cfg(unix)]
    #[test]
    fn r48_p2_1_propagate_hash_advisory_lock_content_digest_and_serialization_disclosure() {
        let tmp = TempDirGuard::new("noble_r48_p2_1_lock_digest").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        let f = src_dir.join("a.nssa");
        let orig = format!("fn a(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &orig).unwrap();
        set_mode_0600(&f);

        // 1. In-place edit (SAME inode `(dev, ino)` AND SAME `0o600` mode!) between bind and
        //    staging MUST fail closed with `E_PROPAGATE_DEST_CONTENT_CHANGED`!
        let my_uid = current_propagate_effective_uid().unwrap();
        let bound = open_bound_regular_file_no_symlink(&f, Some(&src_dir), Some(my_uid)).unwrap();
        let orig_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes);

        // Truncate/overwrite IN PLACE (preserves dev/ino and mode!).
        let edited_in_place = "fn a(%x: i64) -> i64 { /* concurrent edit */ ret %x }\n";
        std::fs::write(&f, edited_in_place).unwrap();
        let err_content = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            b"stale-plan-output\n",
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&orig_digest),
        )
        .expect_err("in-place content edit MUST fail closed with E_PROPAGATE_DEST_CONTENT_CHANGED");
        assert_eq!(err_content.code, E_PROPAGATE_DEST_CONTENT_CHANGED);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), edited_in_place);

        // Restore `f` and verify cooperating writers serialize via canonical workspace lock and
        // disclose `writer_serialization` honestly in the receipt JSON!
        std::fs::write(&f, &orig).unwrap();
        let lock = acquire_propagate_workspace_lock(&src_dir, 5, Duration::from_millis(10))
            .expect("acquiring workspace lock in test");
        let ns_clone = ns_path.clone();
        let dir_clone = src_dir.clone();
        let handle = std::thread::spawn(move || {
            run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_clone,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: dir_clone,
                apply: true,
            })
        });
        // Hold the lock briefly so `run_propagate_hash` observes contention, then release!
        std::thread::sleep(Duration::from_millis(80));
        drop(lock);
        let res = handle
            .join()
            .expect("worker thread must not panic")
            .expect("apply must succeed once manifest lock is released");
        assert_eq!(res["applied"], true);
        assert_eq!(res["writer_serialization"], PROPAGATE_WRITER_SERIALIZATION);
    }

    #[cfg(unix)]
    #[test]
    fn r48_p2_2_nofollow_none_fails_closed() {
        let err = unix_o_nofollow_from_opt(None)
            .expect_err("missing O_NOFOLLOW constant MUST fail closed");
        assert_eq!(err.code, E_PROPAGATE_NOFOLLOW_UNSUPPORTED);
        match UNIX_O_NOFOLLOW {
            Some(expected_flag) => {
                let flag = unix_o_nofollow_required()
                    .expect("supported Unix target must provide non-zero O_NOFOLLOW");
                assert_eq!(flag, expected_flag);
                assert_ne!(flag, 0);
            }
            None => {
                let err = unix_o_nofollow_required()
                    .expect_err("unsupported Unix target without O_NOFOLLOW MUST fail closed");
                assert_eq!(err.code, E_PROPAGATE_NOFOLLOW_UNSUPPORTED);
            }
        }
    }

    #[test]
    fn r48_p2_4_overlong_65_hex_token_is_not_rewritten() {
        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";
        let h_overlong = format!("{h_old}a"); // 65 hex chars — invalid hash token!
        assert_eq!(h_overlong.len(), 65);
        let h_short7 = &h_old[..7]; // 7 hex chars — below 8-char minimum!

        let src = format!(
            "fn caller(%x: i64) -> i64 {{\n\
  %bad1 = call #{h_overlong}(%x)\n\
  %bad2 = %x |> #{h_overlong}\n\
  %bad3 = slice.map #{h_overlong}(%x)\n\
  %bad4 = call #{h_short7}(%x)\n\
  %ok1 = call #{h_old}(%x)\n\
  %ok2 = %ok1 |> #{h_old}\n\
  ret %ok2\n\
}}\n"
        );
        let (rewritten, diffs, mod_lines) =
            rewrite_nssa_source(&src, h_old, h_new).expect("exact 64-hex rewrite must succeed");
        assert_eq!(diffs.len(), 2, "ONLY exact 64-hex sites may be rewritten");
        assert_eq!(mod_lines.len(), 2);
        assert!(rewritten.contains(&format!("call #{h_overlong}(%x)")));
        assert!(rewritten.contains(&format!("|> #{h_overlong}")));
        assert!(rewritten.contains(&format!("slice.map #{h_overlong}(%x)")));
        assert!(rewritten.contains(&format!("call #{h_short7}(%x)")));
        assert!(rewritten.contains(&format!("call #{h_new}(%x)")));
        assert!(rewritten.contains(&format!("|> #{h_new}")));
    }

    #[cfg(unix)]
    #[test]
    fn r48_p2_5_rejects_ambiguous_backslash_and_non_utf8_paths() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt as _;

        let tmp = TempDirGuard::new("noble_r48_p2_5_ambiguous_path").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        // 1. Literal backslash inside a Unix filename (`foo\bar.nssa`) MUST fail closed with
        //    `E_PROPAGATE_AMBIGUOUS_PATH` so it can NEVER collide with `foo/bar.nssa`!
        let bs_file = src_dir.join(r"foo\bar.nssa");
        std::fs::write(
            &bs_file,
            format!("fn f(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n"),
        )
        .unwrap();
        set_mode_0600(&bs_file);

        for apply in [false, true] {
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply,
            })
            .expect_err("literal backslash in filename MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_AMBIGUOUS_PATH);
        }

        // 2. Non-UTF-8 filename component MUST fail closed with `E_PROPAGATE_AMBIGUOUS_PATH`!
        let non_utf8_path = src_dir.join(OsStr::from_bytes(b"bad_\xff.nssa"));
        let err_utf8 = canonical_relative_receipt_path(&src_dir, &non_utf8_path)
            .expect_err("non-UTF-8 path component MUST fail closed");
        assert_eq!(err_utf8.code, E_PROPAGATE_AMBIGUOUS_PATH);

        // 3. Valid nested UTF-8 path maps cleanly to `/`-delimited canonical relative path.
        let valid_nested = src_dir.join("sub").join("ok.nssa");
        assert_eq!(
            canonical_relative_receipt_path(&src_dir, &valid_nested).unwrap(),
            "sub/ok.nssa"
        );
    }

    #[test]
    fn r48_p2_6_linear_diff_storage_stores_each_modified_line_once() {
        let tmp = TempDirGuard::new("noble_r48_p2_6_linear_diff").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        // Build ONE physical line containing 50 `call #<h_old>(%x)` sites!
        let many_calls: String = (0..50)
            .map(|idx| format!("%r{idx} = call #{h_old}(%x);"))
            .collect::<Vec<_>>()
            .join(" ");
        let single_line_len = many_calls.len();
        let orig_src = format!("fn dense(%x: i64) -> i64 {{\n  {many_calls}\n  ret %r0\n}}\n");

        let f = src_dir.join("dense.nssa");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let check_linear_receipt = |res: &Value| {
            assert_eq!(res["site_replacements_count"], 50);
            let file_diffs = res["file_diffs"].as_array().unwrap();
            assert_eq!(file_diffs.len(), 1);
            let replacements = file_diffs[0]["replacements"].as_array().unwrap();
            let modified_lines = file_diffs[0]["modified_lines"].as_array().unwrap();
            assert_eq!(replacements.len(), 50);
            assert_eq!(
                modified_lines.len(),
                1,
                "modified line text MUST be stored EXACTLY ONCE (O(L + k), NOT 50 copies!)"
            );
            assert_eq!(modified_lines[0]["site_count"], 50);
            assert_eq!(modified_lines[0]["columns"].as_array().unwrap().len(), 50);
            assert_eq!(modified_lines[0]["line"], 2);
            // Individual site entries MUST NOT duplicate `old_line` / `new_line`!
            for site in replacements {
                assert!(site.get("old_line").is_none());
                assert!(site.get("new_line").is_none());
            }
            // Receipt JSON size MUST be linear O(L + k) (far smaller than quadratic 50 * 2 * L)!
            let serialized = serde_json::to_string(res).unwrap();
            assert!(
                serialized.len() < single_line_len * 8,
                "serialized receipt size {} MUST be linear in line length {} (not quadratic O(kL))",
                serialized.len(),
                single_line_len
            );
        };

        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("50-site single-line dry-run propagation must succeed");
        check_linear_receipt(&dry);

        #[cfg(unix)]
        {
            let res = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect("50-site single-line apply propagation must succeed");
            check_linear_receipt(&res);
            assert_eq!(res["propagation_blake3"], dry["propagation_blake3"]);
        }
        #[cfg(not(unix))]
        {
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[cfg(unix)]
    #[test]
    fn r49_p1_1_propagate_hash_apply_acquires_lock_before_reading_or_planning() {
        let tmp = TempDirGuard::new("noble_r49_p1_1_lock_before_plan").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_x = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_y = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        let h_z = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";

        let ns_path = src_dir.join("noble-ns.json");
        let invalid_ns = "{ invalid json that must NOT be parsed while workspace lock is held";
        std::fs::write(&ns_path, invalid_ns).unwrap();
        set_mode_0600(&ns_path);

        let f = src_dir.join("caller.nssa");
        let src_x = format!("fn c(%x: i64) -> i64 {{\n  %r = call #{h_x}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &src_x).unwrap();
        set_mode_0600(&f);

        // 1. Hold workspace lock BEFORE calling `run_propagate_hash(..., apply: true)`.
        //    Even though `noble-ns.json` contains invalid JSON (which would fail with
        //    `E_NAMESPACE_INVALID` if read first), `--apply` MUST fail closed on lock contention
        //    (`E_PCC_MANIFEST_LOCK_BUSY`) BEFORE reading the manifest or scanning/modifying files!
        let lock = acquire_propagate_workspace_lock(&src_dir, 5, Duration::from_millis(10))
            .expect("test workspace lock acquisition must succeed");
        let err_busy = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_x.to_string(),
            to_hash: h_y.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect_err("propagate-hash --apply MUST fail on lock contention before reading/planning");
        assert_eq!(
            err_busy.code, "E_PCC_MANIFEST_LOCK_BUSY",
            "expected lock contention BEFORE manifest read/parse, got: {}: {}",
            err_busy.code, err_busy.message
        );
        assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), invalid_ns);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), src_x);
        drop(lock);

        // 2. Concurrent `X->Y` + `Y->Z` race serialization:
        //    Writer A holds the lock while files are still at `X`. Writer B (`Y->Z`, `apply: true`)
        //    starts while the lock is held and MUST block BEFORE reading `X`. Once Writer A
        //    publishes `Y` and drops the lock, Writer B reads authoritative `Y` and transitions
        //    BOTH manifest AND source to `Z` (never torn `Y`/`Z` or stale no-op!).
        let ns_x = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_x, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_x).unwrap();
        set_mode_0600(&ns_path);

        let writer_a_lock =
            acquire_propagate_workspace_lock(&src_dir, 5, Duration::from_millis(10))
                .expect("writer A workspace lock acquisition must succeed");
        let ns_b = ns_path.clone();
        let dir_b = src_dir.clone();
        let writer_b = std::thread::spawn(move || {
            run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_b,
                from_hash: h_y.to_string(),
                to_hash: h_z.to_string(),
                dir_path: dir_b,
                apply: true,
            })
        });

        // Give Writer B time to enter `run_propagate_hash` and block on workspace lock acquisition.
        std::thread::sleep(Duration::from_millis(80));
        let ns_y = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_y, "history": [h_x] } }
            }))
            .unwrap()
        );
        let src_y = format!("fn c(%x: i64) -> i64 {{\n  %r = call #{h_y}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &src_y).unwrap();
        set_mode_0600(&f);
        std::fs::write(&ns_path, &ns_y).unwrap();
        set_mode_0600(&ns_path);
        drop(writer_a_lock);

        let res_b = writer_b
            .join()
            .expect("writer B thread must not panic")
            .expect("writer B must succeed after writer A releases lock");
        assert_eq!(res_b["applied"], true);
        assert_eq!(res_b["namespace_updates_count"], 1);
        assert_eq!(res_b["site_replacements_count"], 1);
        let ns_final: NamespaceManifest =
            serde_json::from_str(&std::fs::read_to_string(&ns_path).unwrap()).unwrap();
        assert_eq!(ns_final.bindings["k"].hash, h_z);
        assert_eq!(
            ns_final.bindings["k"].history,
            vec![h_x.to_string(), h_y.to_string()]
        );
        assert!(std::fs::read_to_string(&f)
            .unwrap()
            .contains(&format!("call #{h_z}(%x)")));
    }

    #[test]
    fn r49_p1_2_propagate_hash_requires_exact_64hex_and_rejects_prefix_ambiguity() {
        let tmp = TempDirGuard::new("noble_r49_p1_2_exact_64hex").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let shared_prefix_32 = "abcdef0123456789abcdef0123456789";
        let h_from = format!("{shared_prefix_32}00000000000000000000000000000001");
        let h_sibling = format!("{shared_prefix_32}ffffffffffffffffffffffffffffffff");
        let h_to = "1111111122222222333333334444444455555555666666667777777788888888";
        assert_eq!(h_from.len(), 64);
        assert_eq!(h_sibling.len(), 64);
        assert_eq!(h_to.len(), 64);
        assert_ne!(h_from, h_sibling);

        let ns_path = src_dir.join("noble-ns.json");
        let ns_valid = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": {
                    "fn_target": { "hash": h_from, "history": [] },
                    "fn_sibling": { "hash": h_sibling, "history": [] }
                }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_valid).unwrap();
        set_mode_0600(&ns_path);

        let f = src_dir.join("caller.nssa");
        let src_both = format!(
            "fn caller(%x: i64) -> i64 {{\n\
  %a = call #{h_from}(%x)\n\
  %b = call #{h_sibling}(%a)\n\
  %c = %b |> #{h_from}\n\
  %d = slice.map #{h_sibling}(%c)\n\
  ret %d\n\
}}\n"
        );
        std::fs::write(&f, &src_both).unwrap();
        set_mode_0600(&f);

        // 1. Abbreviated 8-hex and 16-hex `--from` or `--to` MUST fail closed with
        //    `E_PROPAGATE_ABBREVIATED_HASH` on ALL platforms (checked before platform apply gate)
        //    without touching any file!
        for (bad_from, bad_to) in [
            (&h_from[..8], h_to),
            (&h_from[..16], h_to),
            (h_from.as_str(), &h_to[..8]),
            (h_from.as_str(), &h_to[..16]),
        ] {
            for apply in [false, true] {
                let err = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: bad_from.to_string(),
                    to_hash: bad_to.to_string(),
                    dir_path: src_dir.clone(),
                    apply,
                })
                .expect_err("abbreviated --from/--to MUST fail closed");
                assert_eq!(err.code, E_PROPAGATE_ABBREVIATED_HASH);
            }
        }
        assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_valid);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), src_both);

        // 2. Abbreviated `#<16-hex>` call/pipe/slice.map site matching prefix of `--from` MUST
        //    fail closed with `E_PROPAGATE_ABBREVIATED_HASH` without modifying any file!
        for abbrev_site in [
            format!("  %r = call #{}(%x)\n", &h_from[..16]),
            format!("  %r = %x |> #{}\n", &h_from[..16]),
            format!("  %r = slice.map #{}(%x)\n", &h_from[..16]),
        ] {
            let src_abbrev = format!("fn c(%x: i64) -> i64 {{\n{abbrev_site}  ret %r\n}}\n");
            std::fs::write(&f, &src_abbrev).unwrap();
            set_mode_0600(&f);
            let err_dry = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_from.clone(),
                to_hash: h_to.to_string(),
                dir_path: src_dir.clone(),
                apply: false,
            })
            .expect_err("abbreviated source call-site prefix match MUST fail closed in dry-run");
            assert_eq!(err_dry.code, E_PROPAGATE_ABBREVIATED_HASH);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_valid);
            assert_eq!(std::fs::read_to_string(&f).unwrap(), src_abbrev);

            #[cfg(unix)]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_from.clone(),
                    to_hash: h_to.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err("abbreviated source call-site prefix match MUST fail closed in apply");
                assert_eq!(err_apply.code, E_PROPAGATE_ABBREVIATED_HASH);
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_valid);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), src_abbrev);
            }
            #[cfg(not(unix))]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_from.clone(),
                    to_hash: h_to.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err("non-Unix --apply MUST fail closed");
                assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
            }
        }

        // 3. Abbreviated `<16-hex>` manifest binding matching prefix of `--from` MUST fail closed
        //    with `E_PROPAGATE_ABBREVIATED_HASH` without modifying any file!
        std::fs::write(&f, &src_both).unwrap();
        set_mode_0600(&f);
        let ns_abbrev = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": {
                    "fn_abbrev": { "hash": &h_from[..16], "history": [] }
                }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_abbrev).unwrap();
        set_mode_0600(&ns_path);
        let err_dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_from.clone(),
            to_hash: h_to.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect_err("abbreviated manifest binding matching --from prefix MUST fail closed in dry-run");
        assert_eq!(err_dry.code, E_PROPAGATE_ABBREVIATED_HASH);
        assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_abbrev);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), src_both);

        #[cfg(unix)]
        {
            let err_apply = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_from.clone(),
                to_hash: h_to.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("abbreviated manifest binding matching --from prefix MUST fail closed in apply");
            assert_eq!(err_apply.code, E_PROPAGATE_ABBREVIATED_HASH);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_abbrev);
            assert_eq!(std::fs::read_to_string(&f).unwrap(), src_both);
        }
        #[cfg(not(unix))]
        {
            let err_apply = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_from.clone(),
                to_hash: h_to.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }

        // 4. Two distinct 64-hex hashes sharing their first 32 hex chars:
        //    ONLY exact `h_from` is rewritten to `h_to`; `h_sibling` is 100% UNTOUCHED in BOTH
        //    `noble-ns.json` AND `.nssa`!
        std::fs::write(&ns_path, &ns_valid).unwrap();
        set_mode_0600(&ns_path);
        let dry_ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_from.clone(),
            to_hash: h_to.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("exact 64-hex dry-run propagation with 32-char-shared sibling MUST succeed");
        assert_eq!(dry_ok["applied"], false);
        assert_eq!(dry_ok["namespace_updates_count"], 1);
        assert_eq!(dry_ok["site_replacements_count"], 2);

        #[cfg(unix)]
        {
            let applied = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_from.clone(),
                to_hash: h_to.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect("exact 64-hex propagation with 32-char-shared sibling MUST succeed");
            assert_eq!(applied["applied"], true);
            assert_eq!(applied["namespace_updates_count"], 1);
            assert_eq!(applied["site_replacements_count"], 2);

            let ns_after: NamespaceManifest =
                serde_json::from_str(&std::fs::read_to_string(&ns_path).unwrap()).unwrap();
            assert_eq!(ns_after.bindings["fn_target"].hash, h_to);
            assert_eq!(ns_after.bindings["fn_target"].history, vec![h_from.clone()]);
            assert_eq!(
                ns_after.bindings["fn_sibling"].hash, h_sibling,
                "distinct 64-hex sibling sharing 32-char prefix MUST remain 100% untouched"
            );
            assert!(ns_after.bindings["fn_sibling"].history.is_empty());

            let src_after = std::fs::read_to_string(&f).unwrap();
            assert!(src_after.contains(&format!("call #{h_to}(%x)")));
            assert!(src_after.contains(&format!("|> #{h_to}")));
            assert!(src_after.contains(&format!("call #{h_sibling}(%a)")));
            assert!(src_after.contains(&format!("slice.map #{h_sibling}(%c)")));
            assert!(!src_after.contains(&h_from));
        }
        #[cfg(not(unix))]
        {
            let err_apply = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_from,
                to_hash: h_to.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[test]
    fn r49_p2_1_namespace_manifest_rejects_unknown_fields_and_wrong_schema() {
        let tmp = TempDirGuard::new("noble_r49_p2_1_ns_schema").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let f = src_dir.join("caller.nssa");
        let orig_src = format!("fn c(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let ns_path = src_dir.join("noble-ns.json");

        let assert_rejected = |raw_ns: &str, expected_code: &str, desc: &str| {
            std::fs::write(&ns_path, raw_ns).unwrap();
            set_mode_0600(&ns_path);

            let err_dry = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: false,
            })
            .expect_err(desc);
            assert_eq!(err_dry.code, expected_code, "dry-run: {desc}");
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
            assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);

            #[cfg(unix)]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_old.to_string(),
                    to_hash: h_new.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err(desc);
                assert_eq!(err_apply.code, expected_code, "unix apply: {desc}");
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
            }
            #[cfg(not(unix))]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_old.to_string(),
                    to_hash: h_new.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err("non-Unix --apply MUST fail closed");
                assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
            }
        };

        // 1. Unknown top-level field MUST fail closed with `E_NAMESPACE_INVALID`.
        let unknown_top = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } },
                "unexpected_top_field": true
            }))
            .unwrap()
        );
        assert_rejected(
            &unknown_top,
            "E_NAMESPACE_INVALID",
            "unknown top-level field in noble-ns.json MUST fail closed",
        );

        // 2. Unknown field inside `NamespaceBinding` MUST fail closed with `E_NAMESPACE_INVALID`.
        let unknown_binding = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": {
                    "k": { "hash": h_old, "history": [], "unexpected_binding_field": 42 }
                }
            }))
            .unwrap()
        );
        assert_rejected(
            &unknown_binding,
            "E_NAMESPACE_INVALID",
            "unknown binding field in noble-ns.json MUST fail closed",
        );

        // 3. Missing `schema` MUST fail closed with `E_NAMESPACE_INVALID`.
        let missing_schema = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        assert_rejected(
            &missing_schema,
            "E_NAMESPACE_INVALID",
            "missing schema in noble-ns.json MUST fail closed",
        );

        // 4. Wrong/unsupported `schema` MUST fail closed with `E_NS_SCHEMA_UNSUPPORTED`.
        for bad_schema in ["noble-namespace/v2", "noble-namespace/v0", ""] {
            let wrong_schema = format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": bad_schema,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            );
            assert_rejected(
                &wrong_schema,
                E_NS_SCHEMA_UNSUPPORTED,
                "unsupported namespace manifest schema MUST fail closed",
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn r50_p1_1_workspace_lock_blocks_distinct_manifests_and_overlapping_subtrees() {
        let tmp = TempDirGuard::new("noble_r50_p1_1_ws_lock").unwrap();
        let ws = tmp.path.join("ws");
        let sub = ws.join("sub");
        let deep = sub.join("deep");
        let outside_dir = tmp.path.join("outside");
        std::fs::create_dir_all(&deep).unwrap();
        std::fs::create_dir_all(&outside_dir).unwrap();

        let ws_canon = std::fs::canonicalize(&ws).unwrap();
        let sub_canon = std::fs::canonicalize(&sub).unwrap();
        let deep_canon = std::fs::canonicalize(&deep).unwrap();

        // Confirm `PROPAGATE_WORKSPACE_LOCK_SENTINEL` maps via `canonical_store_lock_path` to the
        // EXACT `PROPAGATE_WORKSPACE_LOCK_FILENAME` used by Dekker's overlap checks!
        let (_, derived_lock_path) = noble_ssa::nssa_call_ir::canonical_store_lock_path(
            &ws_canon.join(PROPAGATE_WORKSPACE_LOCK_SENTINEL),
        )
        .unwrap();
        assert_eq!(
            derived_lock_path,
            ws_canon.join(PROPAGATE_WORKSPACE_LOCK_FILENAME)
        );

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let make_ns = |path: &Path| {
            let content = format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            );
            std::fs::write(path, &content).unwrap();
            set_mode_0600(path);
            content
        };
        let make_src = |path: &Path| {
            let content =
                format!("fn f(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
            std::fs::write(path, &content).unwrap();
            set_mode_0600(path);
            content
        };

        let ns_a = ws.join("a.json");
        let ns_b = ws.join("b.json");
        let ns_sub = sub.join("noble-ns.json");
        let ns_outside = outside_dir.join("outside-ns.json");
        let ns_parent = tmp.path.join("parent-ns.json");
        let ns_a_orig = make_ns(&ns_a);
        let ns_b_orig = make_ns(&ns_b);
        let ns_sub_orig = make_ns(&ns_sub);
        let _ = make_ns(&ns_outside);
        let _ = make_ns(&ns_parent);

        let src_ws = ws.join("root_caller.nssa");
        let src_sub = sub.join("sub_caller.nssa");
        let src_ws_orig = make_src(&src_ws);
        let src_sub_orig = make_src(&src_sub);

        // 1. Manifest outside `--dir` (sibling dir, parent dir, or child dir) MUST fail closed
        //    with `E_PROPAGATE_NS_OUTSIDE_WORKSPACE` on `--apply`!
        for outside_ns in [&ns_outside, &ns_parent, &ns_sub] {
            let err_out = run_propagate_hash(&PropagateHashArgs {
                ns_path: outside_ns.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: ws.clone(),
                apply: true,
            })
            .expect_err("manifest outside --dir MUST fail closed on --apply");
            assert_eq!(err_out.code, E_PROPAGATE_NS_OUTSIDE_WORKSPACE);
        }
        assert_eq!(std::fs::read_to_string(&src_ws).unwrap(), src_ws_orig);
        assert_eq!(std::fs::read_to_string(&src_sub).unwrap(), src_sub_orig);

        // 2. Two distinct manifests (`a.json` and `b.json`) targeting the SAME `--dir` serialize
        //    on the SINGLE canonical workspace lock (`ws/.noble-propagate-workspace.noble-store.lock`):
        //    while the workspace lock is held (simulating `a.json`'s active apply), an apply
        //    invocation naming `b.json` MUST fail closed with `E_PCC_MANIFEST_LOCK_BUSY`!
        let ws_lock = acquire_propagate_workspace_lock(&ws_canon, 5, Duration::from_millis(10))
            .expect("acquiring workspace lock on ws must succeed");
        let err_distinct_ns = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_b.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: ws.clone(),
            apply: true,
        })
        .expect_err("distinct manifest b.json on locked --dir MUST fail closed with lock contention");
        assert_eq!(err_distinct_ns.code, "E_PCC_MANIFEST_LOCK_BUSY");
        assert_eq!(std::fs::read_to_string(&ns_a).unwrap(), ns_a_orig);
        assert_eq!(std::fs::read_to_string(&ns_b).unwrap(), ns_b_orig);
        assert_eq!(std::fs::read_to_string(&src_ws).unwrap(), src_ws_orig);

        // 3. Ancestor overlap (Dekker): while `ws` holds its workspace lock, `--apply` targeting
        //    descendant `ws/sub` MUST fail closed with `E_PROPAGATE_OVERLAPPING_WORKSPACE` AND
        //    clean up `ws/sub`'s lockfile on unwind!
        let err_anc = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_sub.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: sub.clone(),
            apply: true,
        })
        .expect_err("descendant --apply while ancestor workspace is locked MUST fail closed");
        assert_eq!(err_anc.code, E_PROPAGATE_OVERLAPPING_WORKSPACE);
        assert!(
            std::fs::symlink_metadata(sub_canon.join(PROPAGATE_WORKSPACE_LOCK_FILENAME)).is_err(),
            "aborted descendant apply MUST release its own workspace lock"
        );
        assert_eq!(std::fs::read_to_string(&ns_sub).unwrap(), ns_sub_orig);
        assert_eq!(std::fs::read_to_string(&src_sub).unwrap(), src_sub_orig);
        drop(ws_lock);

        // 4. Descendant overlap (Dekker): while direct child `ws/sub` OR nested grandchild
        //    `ws/sub/deep` holds a workspace lock, `--apply` targeting ancestor `ws` MUST fail
        //    closed with `E_PROPAGATE_OVERLAPPING_WORKSPACE` AND clean up `ws`'s lockfile!
        for desc_dir in [&sub_canon, &deep_canon] {
            let desc_lock =
                acquire_propagate_workspace_lock(desc_dir, 5, Duration::from_millis(10))
                    .expect("acquiring descendant workspace lock must succeed");
            let err_desc = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_a.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: ws.clone(),
                apply: true,
            })
            .expect_err("ancestor --apply while descendant workspace is locked MUST fail closed");
            assert_eq!(err_desc.code, E_PROPAGATE_OVERLAPPING_WORKSPACE);
            assert!(
                std::fs::symlink_metadata(ws_canon.join(PROPAGATE_WORKSPACE_LOCK_FILENAME))
                    .is_err(),
                "aborted ancestor apply MUST release its own workspace lock"
            );
            assert_eq!(std::fs::read_to_string(&ns_a).unwrap(), ns_a_orig);
            assert_eq!(std::fs::read_to_string(&src_ws).unwrap(), src_ws_orig);
            assert_eq!(std::fs::read_to_string(&src_sub).unwrap(), src_sub_orig);
            drop(desc_lock);
        }

        // 5. Once no overlapping locks exist, `--apply` on `ws` with `a.json` succeeds cleanly and
        //    releases its workspace lock!
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_a.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: ws,
            apply: true,
        })
        .expect("uncontended workspace --apply must succeed");
        assert_eq!(ok["applied"], true);
        assert_eq!(ok["namespace_updates_count"], 1);
        assert_eq!(ok["site_replacements_count"], 2);
        assert!(
            std::fs::symlink_metadata(ws_canon.join(PROPAGATE_WORKSPACE_LOCK_FILENAME)).is_err(),
            "completed workspace apply MUST release its workspace lock"
        );
    }

    #[test]
    fn r50_p1_2_and_p2_3_namespace_rejects_duplicate_binding_keys_and_positional_arrays() {
        let tmp = TempDirGuard::new("noble_r50_p1_2_p2_3_strict_ns").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";
        let h_old_prefix16 = &h_old[..16];

        let f = src_dir.join("caller.nssa");
        let orig_src = format!("fn c(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let ns_path = src_dir.join("noble-ns.json");

        let assert_ns_rejected = |raw_ns: &str, expected_code: &str, desc: &str| {
            std::fs::write(&ns_path, raw_ns).unwrap();
            set_mode_0600(&ns_path);

            let err_dry = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: false,
            })
            .expect_err(desc);
            assert_eq!(err_dry.code, expected_code, "dry-run: {desc}");
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
            assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);

            #[cfg(unix)]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_old.to_string(),
                    to_hash: h_new.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err(desc);
                assert_eq!(err_apply.code, expected_code, "unix apply: {desc}");
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
            }
            #[cfg(not(unix))]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_old.to_string(),
                    to_hash: h_new.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err("non-Unix --apply MUST fail closed");
                assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
            }
        };

        // 1. Duplicate binding key where earlier entry has abbreviated prefix and later entry has
        //    exact 64-hex `--from` -> MUST fail closed with `E_PCC_DUPLICATE_JSON_KEY` (zero
        //    history erased, zero prefix refusal bypassed!).
        let dup_binding_raw = format!(
            "{{\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"f\":{{\"hash\":\"{h_old_prefix16}\",\"history\":[\"0000000000000000000000000000000000000000000000000000000000000000\"]}},\"f\":{{\"hash\":\"{h_old}\",\"history\":[]}}}}}}\n"
        );
        assert_ns_rejected(
            &dup_binding_raw,
            "E_PCC_DUPLICATE_JSON_KEY",
            "duplicate binding key MUST fail closed with E_PCC_DUPLICATE_JSON_KEY",
        );

        // 2. Duplicate top-level key (`"schema"` duplicated) -> `E_PCC_DUPLICATE_JSON_KEY`.
        let dup_top_raw = format!(
            "{{\"schema\":\"noble-namespace/v0\",\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"f\":{{\"hash\":\"{h_old}\",\"history\":[]}}}}}}\n"
        );
        assert_ns_rejected(
            &dup_top_raw,
            "E_PCC_DUPLICATE_JSON_KEY",
            "duplicate top-level key MUST fail closed with E_PCC_DUPLICATE_JSON_KEY",
        );

        // 3. Duplicate key inside a binding (`"hash"` duplicated) -> `E_PCC_DUPLICATE_JSON_KEY`.
        let dup_inner_raw = format!(
            "{{\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"f\":{{\"hash\":\"{h_old_prefix16}\",\"hash\":\"{h_old}\",\"history\":[]}}}}}}\n"
        );
        assert_ns_rejected(
            &dup_inner_raw,
            "E_PCC_DUPLICATE_JSON_KEY",
            "duplicate key inside binding MUST fail closed with E_PCC_DUPLICATE_JSON_KEY",
        );

        // 4. Positional JSON array manifest `["noble-namespace/v1", {}]` -> `E_NAMESPACE_INVALID`.
        let positional_manifest = format!("[\"{NAMESPACE_MANIFEST_SCHEMA}\", {{}}]\n");
        assert_ns_rejected(
            &positional_manifest,
            "E_NAMESPACE_INVALID",
            "positional JSON array manifest MUST fail closed with E_NAMESPACE_INVALID",
        );

        // 5. Positional JSON array binding `{"schema":"noble-namespace/v1","bindings":{"f":["<64hex>",[]]}}` -> `E_NAMESPACE_INVALID`.
        let positional_binding = format!(
            "{{\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"f\":[\"{h_old}\",[]]}}}}\n"
        );
        assert_ns_rejected(
            &positional_binding,
            "E_NAMESPACE_INVALID",
            "positional JSON array binding MUST fail closed with E_NAMESPACE_INVALID",
        );
    }

    #[cfg(not(unix))]
    #[test]
    fn r50_p2_2_non_unix_propagate_hash_apply_fails_closed() {
        let tmp = TempDirGuard::new("noble_r50_p2_2_non_unix").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();
        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{{\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"k\":{{\"hash\":\"{h_old}\",\"history\":[]}}}}}}\n"
            ),
        )
        .unwrap();
        let err = run_propagate_hash(&PropagateHashArgs {
            ns_path,
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect_err("non-Unix propagate-hash --apply MUST fail closed");
        assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
    }

    #[test]
    fn r48_p2_3_cli_propagate_hash_rejects_apply_with_dry_run() {
        let h_old = "11".repeat(32);
        let h_new = "22".repeat(32);
        let base = [
            "--ns",
            "/tmp/noble-ns.json",
            "--from",
            h_old.as_str(),
            "--to",
            h_new.as_str(),
            "--dir",
            "/tmp/src",
        ];

        // 1. Default (neither flag), explicit `--dry-run`, and explicit `--apply` all parse cleanly.
        let p_default = parse_propagate_hash_args(&to_args(&base)).expect("default dry-run parses");
        assert!(!p_default.apply);

        let mut with_dry = base.to_vec();
        with_dry.push("--dry-run");
        let p_dry = parse_propagate_hash_args(&to_args(&with_dry)).expect("--dry-run parses");
        assert!(!p_dry.apply);

        let mut with_apply = base.to_vec();
        with_apply.push("--apply");
        let p_apply = parse_propagate_hash_args(&to_args(&with_apply)).expect("--apply parses");
        assert!(p_apply.apply);

        // 2. Contradictory `--apply --dry-run` (in either order), duplicate boolean flags, and
        //    unknown flags MUST fail closed with `E_USAGE`!
        for bad_extra in [
            vec!["--apply", "--dry-run"],
            vec!["--dry-run", "--apply"],
            vec!["--apply", "--apply"],
            vec!["--dry-run", "--dry-run"],
            vec!["--unknown-flag"],
            vec!["stray-positional"],
        ] {
            let mut full = base.to_vec();
            full.extend_from_slice(&bad_extra);
            let err = parse_propagate_hash_args(&to_args(&full))
                .expect_err("contradictory/duplicate/unknown propagate-hash flags MUST fail closed");
            assert_eq!(
                err.code, "E_USAGE",
                "expected E_USAGE for extra args {bad_extra:?}, got {:?}",
                err
            );
        }
    }
}
