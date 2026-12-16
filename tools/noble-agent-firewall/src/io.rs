#![forbid(unsafe_code)]
//! Single-read safe Unix file I/O enforcing `O_NOFOLLOW | O_NONBLOCK`, regular-file-only
//! checks, and strict byte-length caps with zero `unsafe`.

use std::io::{Read as _, Write as _};
use std::os::unix::fs::OpenOptionsExt as _;

use crate::audit::AuditChainEntry;
use crate::error::{
    FirewallError, E_AUDIT_CHAIN_TAMPERED, E_FILE_TOO_LARGE, E_IO, E_NOT_REGULAR_FILE,
    E_SYMLINK_REJECTED, E_USAGE,
};

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const O_NOFOLLOW_FLAG: i32 = 0o100_000;

#[cfg(all(target_os = "linux", not(target_arch = "aarch64")))]
const O_NOFOLLOW_FLAG: i32 = 0o400_000;

#[cfg(target_os = "linux")]
const O_NONBLOCK_FLAG: i32 = 0o4_000;

#[cfg(target_os = "linux")]
const ELOOP_ERRNO: i32 = 40;

/// Open a regular file once with `O_NOFOLLOW | O_NONBLOCK`, verify regular-file `fstat`,
/// and read at most `max_bytes`.
pub fn read_regular_file_bounded(
    path: &std::path::Path,
    max_bytes: u64,
    label: &str,
) -> Result<Vec<u8>, FirewallError> {
    if path.as_os_str().is_empty() {
        return Err(FirewallError::new(E_USAGE, format!("{label} path must be non-empty")));
    }
    let file = open_regular_nofollow(path, label)?;
    let meta = file.metadata().map_err(|e| {
        FirewallError::new(E_IO, format!("fstat failed for {label} `{}`: {e}", path.display()))
    })?;
    if !meta.file_type().is_file() {
        return Err(FirewallError::new(
            E_NOT_REGULAR_FILE,
            format!("{label} `{}` is not a regular file", path.display()),
        ));
    }
    if meta.len() > max_bytes {
        return Err(FirewallError::new(
            E_FILE_TOO_LARGE,
            format!(
                "{label} `{}` size {} B exceeds {max_bytes}-byte cap",
                path.display(),
                meta.len()
            ),
        ));
    }
    let cap = max_bytes.saturating_add(1);
    let initial_cap = usize::try_from(meta.len().min(1024 * 1024))
        .map_err(|_| FirewallError::new(E_FILE_TOO_LARGE, "file size exceeds usize"))?;
    let mut bytes = Vec::with_capacity(initial_cap);
    file.take(cap).read_to_end(&mut bytes).map_err(|e| {
        FirewallError::new(E_IO, format!("failed reading {label} `{}`: {e}", path.display()))
    })?;
    let actual_u64 = u64::try_from(bytes.len())
        .map_err(|_| FirewallError::new(E_FILE_TOO_LARGE, "read length exceeds u64"))?;
    if actual_u64 > max_bytes {
        return Err(FirewallError::new(
            E_FILE_TOO_LARGE,
            format!(
                "{label} `{}` grew past {max_bytes}-byte cap during read",
                path.display()
            ),
        ));
    }
    Ok(bytes)
}

fn open_regular_nofollow(path: &std::path::Path, label: &str) -> Result<std::fs::File, FirewallError> {
    let mut opts = std::fs::OpenOptions::new();
    opts.read(true);
    #[cfg(target_os = "linux")]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG | O_NONBLOCK_FLAG);
    }
    opts.open(path).map_err(|e| {
        #[cfg(target_os = "linux")]
        if e.raw_os_error() == Some(ELOOP_ERRNO) {
            return FirewallError::new(
                E_SYMLINK_REJECTED,
                format!("symlink refused for {label} `{}`", path.display()),
            );
        }
        FirewallError::new(E_IO, format!("cannot open {label} `{}`: {e}", path.display()))
    })
}

/// Append a single serialized [`AuditChainEntry`] line to a regular file with `0o600` mode,
/// `O_NOFOLLOW` symlink rejection, and genesis-fork refusal (`seq == 0` on non-empty file).
pub fn append_audit_entry_to_file(
    path: &std::path::Path,
    seq: u64,
    entry: &AuditChainEntry,
) -> Result<(), FirewallError> {
    let line = serde_json::to_string(entry)
        .map_err(|e| FirewallError::new(E_IO, format!("failed serializing audit entry: {e}")))?;
    let mut opts = std::fs::OpenOptions::new();
    opts.create(true).append(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
    }
    #[cfg(target_os = "linux")]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG | O_NONBLOCK_FLAG);
    }
    let mut file = opts.open(path).map_err(|e| {
        #[cfg(target_os = "linux")]
        if e.raw_os_error() == Some(ELOOP_ERRNO) {
            return FirewallError::new(
                E_SYMLINK_REJECTED,
                format!("refusing symlink audit sink `{}`", path.display()),
            );
        }
        FirewallError::new(
            E_IO,
            format!("failed opening audit sink `{}`: {e}", path.display()),
        )
    })?;
    let meta = file.metadata().map_err(|e| {
        FirewallError::new(
            E_IO,
            format!("fstat failed for audit sink `{}`: {e}", path.display()),
        )
    })?;
    if !meta.file_type().is_file() {
        return Err(FirewallError::new(
            E_NOT_REGULAR_FILE,
            format!("audit sink `{}` is not a regular file", path.display()),
        ));
    }
    if seq == 0 && meta.len() > 0 {
        return Err(FirewallError::new(
            E_AUDIT_CHAIN_TAMPERED,
            format!(
                "refusing to fork new genesis (seq=0) onto non-empty audit sink `{}` ({} B)",
                path.display(),
                meta.len()
            ),
        ));
    }
    writeln!(file, "{line}").map_err(|e| {
        FirewallError::new(
            E_IO,
            format!("failed writing audit sink `{}`: {e}", path.display()),
        )
    })?;
    file.flush().map_err(|e| {
        FirewallError::new(
            E_IO,
            format!("failed flushing audit sink `{}`: {e}", path.display()),
        )
    })?;
    file.sync_all().map_err(|e| {
        FirewallError::new(
            E_IO,
            format!("failed fsync on audit sink `{}`: {e}", path.display()),
        )
    })?;
    Ok(())
}
