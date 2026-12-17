#![forbid(unsafe_code)]
//! Single-read safe Unix file I/O enforcing `O_NOFOLLOW | O_NONBLOCK`, regular-file-only
//! checks, and strict byte-length caps with zero `unsafe`.

use std::io::Read as _;
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
use std::os::unix::io::AsRawFd as _;

// Exact OS/architecture `O_NOFOLLOW` bitmasks matching kernel UAPI headers:
// - Linux aarch64/arm/powerpc/powerpc64:      0o100_000 (0x8000)
// - Linux x86_64/x86/riscv/s390x/loongarch64: 0o400_000 (0x20000)
// - macOS/iOS/BSD family:                     0x0100
#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    )
))]
const O_NOFOLLOW_FLAG: i32 = 0o100_000;

#[cfg(all(
    target_os = "linux",
    not(any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    ))
))]
const O_NOFOLLOW_FLAG: i32 = 0o400_000;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const O_NOFOLLOW_FLAG: i32 = 0x0100;

#[cfg(not(any(
    target_os = "linux",
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
)))]
compile_error!(
    "O_NOFOLLOW_FLAG is not defined for this target OS; refusing to compile without O_NOFOLLOW"
);

/// OS-specific `O_NONBLOCK` flag — prevents blocking on FIFOs before `fstat`.
#[cfg(target_os = "linux")]
const O_NONBLOCK_FLAG: i32 = 0o4_000;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const O_NONBLOCK_FLAG: i32 = 0x0004;

/// OS-specific `ELOOP` errno returned by `open(2)` when `O_NOFOLLOW` rejects a symlink.
#[cfg(target_os = "linux")]
const ELOOP_ERRNO: i32 = 40;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const ELOOP_ERRNO: i32 = 62;

/// Return the compile-time target-specific `O_NOFOLLOW | O_NONBLOCK` open flags.
pub const fn nofollow_nonblock_flags() -> i32 {
    O_NOFOLLOW_FLAG | O_NONBLOCK_FLAG
}

/// Immutable inode metadata captured from the exact open descriptor that was read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileStatSnapshot {
    pub dev: u64,
    pub ino: u64,
    pub uid: u32,
    pub mode: u32,
    pub len: u64,
    pub mtime: i64,
    pub mtime_nsec: i64,
}

/// Result of a single bounded `O_NOFOLLOW` regular-file read.
#[derive(Clone, Debug)]
pub struct BoundedFileRead {
    pub bytes: Vec<u8>,
    pub stat: FileStatSnapshot,
}

/// Snapshot metadata directly from an already-open file descriptor (no path re-lookup).
pub fn snapshot_file_stat(
    file: &std::fs::File,
    label: &str,
) -> Result<FileStatSnapshot, crate::error::Failure> {
    let meta = file.metadata().map_err(|e| {
        crate::error::Failure::new(crate::error::E_IO, format!("fstat failed for {label}: {e}"))
    })?;
    if !meta.file_type().is_file() {
        return Err(crate::error::Failure::new(
            crate::error::E_NOT_REGULAR_FILE,
            format!("{label} is not a regular file"),
        ));
    }
    Ok(FileStatSnapshot {
        dev: meta.dev(),
        ino: meta.ino(),
        uid: meta.uid(),
        mode: meta.mode() & 0o7777,
        len: meta.len(),
        mtime: meta.mtime(),
        mtime_nsec: meta.mtime_nsec(),
    })
}

/// Open a regular file once with `O_NOFOLLOW | O_NONBLOCK`, verify regular-file `fstat`,
/// and read at most `max_bytes`.
pub fn read_regular_file_bounded(
    path: &std::path::Path,
    max_bytes: u64,
    label: &str,
    too_large_code: &'static str,
) -> Result<BoundedFileRead, crate::error::Failure> {
    if path.as_os_str().is_empty() {
        return Err(crate::error::Failure::new(
            crate::error::E_USAGE,
            format!("{label} path must be non-empty"),
        ));
    }
    let file = open_regular_nofollow(path, label)?;
    let stat = snapshot_file_stat(&file, label)?;
    read_open_regular_file_bounded(file, stat, path, max_bytes, label, too_large_code)
}

/// Read at most `min(max_bytes, stat.len)` from an already-opened `O_NOFOLLOW | O_NONBLOCK`
/// regular file while keeping the open `File` descriptor alive (enabling zero-TOCTOU `/proc/self/fd`
/// execution or post-read checks). Fails closed if the file grows past its reserved `stat.len` or
/// `max_bytes`.
pub fn read_open_regular_file_bounded_keeping_fd(
    file: &std::fs::File,
    stat: FileStatSnapshot,
    path: &std::path::Path,
    max_bytes: u64,
    label: &str,
    too_large_code: &'static str,
) -> Result<BoundedFileRead, crate::error::Failure> {
    if stat.len > max_bytes {
        return Err(crate::error::Failure::new(
            too_large_code,
            format!(
                "{label} `{}` size {} B exceeds {max_bytes}-byte cap",
                path.display(),
                stat.len
            ),
        ));
    }
    let effective_max = max_bytes.min(stat.len);
    let cap = effective_max.saturating_add(1);
    let initial_cap = usize::try_from(effective_max.min(1024 * 1024))
        .map_err(|_| crate::error::Failure::new(too_large_code, "file size exceeds usize"))?;
    let mut bytes = Vec::with_capacity(initial_cap);
    std::io::Read::take(file, cap)
        .read_to_end(&mut bytes)
        .map_err(|e| {
            crate::error::Failure::new(
                crate::error::E_IO,
                format!("failed reading {label} `{}`: {e}", path.display()),
            )
        })?;
    let actual_u64 = u64::try_from(bytes.len())
        .map_err(|_| crate::error::Failure::new(too_large_code, "read length exceeds u64"))?;
    if actual_u64 > effective_max {
        return Err(crate::error::Failure::new(
            too_large_code,
            format!(
                "{label} `{}` grew past reserved {effective_max}-byte cap during read",
                path.display()
            ),
        ));
    }
    Ok(BoundedFileRead { bytes, stat })
}

/// Read at most `min(max_bytes, stat.len)` from an already-opened `O_NOFOLLOW | O_NONBLOCK`
/// regular file whose `fstat` snapshot has already been validated (single-open, zero TOCTOU).
pub fn read_open_regular_file_bounded(
    file: std::fs::File,
    stat: FileStatSnapshot,
    path: &std::path::Path,
    max_bytes: u64,
    label: &str,
    too_large_code: &'static str,
) -> Result<BoundedFileRead, crate::error::Failure> {
    read_open_regular_file_bounded_keeping_fd(&file, stat, path, max_bytes, label, too_large_code)
}

/// Walk every component of an absolute path and reject any symlink component fail-closed.
pub fn verify_no_symlink_components(
    path: &std::path::Path,
    label: &str,
) -> Result<(), crate::error::Failure> {
    if path.as_os_str().is_empty()
        || !path.is_absolute()
        || path
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return Err(crate::error::Failure::new(
            crate::error::E_USAGE,
            format!("{label} `{}` must be an absolute path without `..`", path.display()),
        ));
    }
    let mut prefix = std::path::PathBuf::new();
    for comp in path.components() {
        prefix.push(comp);
        let meta = std::fs::symlink_metadata(&prefix).map_err(|e| {
            crate::error::Failure::new(
                crate::error::E_IO,
                format!("failed lstat {label} component `{}`: {e}", prefix.display()),
            )
        })?;
        if meta.file_type().is_symlink() {
            return Err(crate::error::Failure::new(
                crate::error::E_SYMLINK_REJECTED,
                format!(
                    "{label} component `{}` rejected: intermediate or leaf symlink not allowed",
                    prefix.display()
                ),
            ));
        }
    }
    Ok(())
}

/// Post-open TOCTOU defense (zero `unsafe`): query the kernel's authoritative open-fd path
/// via `/proc/self/fd/<fd>` on Linux and confirm the opened inode still resides strictly under
/// `allowed_roots` (when non-empty), has no symlink components, and matches `(dev, ino)`.
pub fn verify_open_fd_confined(
    file: &std::fs::File,
    stat: &FileStatSnapshot,
    allowed_roots: &[std::path::PathBuf],
    label: &str,
) -> Result<std::path::PathBuf, crate::error::Failure> {
    #[cfg(target_os = "linux")]
    {
        let fd_link = format!("/proc/self/fd/{}", file.as_raw_fd());
        let resolved = std::fs::read_link(&fd_link).map_err(|e| {
            crate::error::Failure::new(
                crate::error::E_IO,
                format!("failed resolving kernel open-fd path `{fd_link}` for {label}: {e}"),
            )
        })?;
        if !resolved.is_absolute()
            || resolved
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            return Err(crate::error::Failure::new(
                crate::error::E_PATH_NOT_ALLOWED,
                format!(
                    "open {label} fd resolved to invalid path `{}`",
                    resolved.display()
                ),
            ));
        }
        if !allowed_roots.is_empty()
            && !allowed_roots.iter().any(|root| resolved.starts_with(root))
        {
            return Err(crate::error::Failure::new(
                crate::error::E_PATH_NOT_ALLOWED,
                format!(
                    "open {label} fd resolved to `{}` outside configured allowed_npkg_roots",
                    resolved.display()
                ),
            ));
        }
        verify_no_symlink_components(&resolved, label)?;
        let path_meta = std::fs::symlink_metadata(&resolved).map_err(|e| {
            crate::error::Failure::new(
                crate::error::E_PATH_NOT_ALLOWED,
                format!(
                    "open {label} fd path `{}` disappeared or unlinked (TOCTOU): {e}",
                    resolved.display()
                ),
            )
        })?;
        if path_meta.dev() != stat.dev || path_meta.ino() != stat.ino {
            return Err(crate::error::Failure::new(
                crate::error::E_PATH_NOT_ALLOWED,
                format!(
                    "open {label} fd inode ({}:{}) disagrees with `{}` ({}:{})",
                    stat.dev,
                    stat.ino,
                    resolved.display(),
                    path_meta.dev(),
                    path_meta.ino()
                ),
            ));
        }
        Ok(resolved)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (file, stat, allowed_roots, label);
        Err(crate::error::Failure::new(
            crate::error::E_IO,
            "open-fd path confinement requires Linux /proc/self/fd",
        ))
    }
}

/// Open an existing regular file with `O_NOFOLLOW | O_NONBLOCK` and map `ELOOP` cleanly.
pub fn open_regular_nofollow(
    path: &std::path::Path,
    label: &str,
) -> Result<std::fs::File, crate::error::Failure> {
    let mut opts = std::fs::OpenOptions::new();
    opts.read(true);
    opts.custom_flags(nofollow_nonblock_flags());
    opts.open(path).map_err(|e| {
        if e.raw_os_error() == Some(ELOOP_ERRNO) {
            return crate::error::Failure::new(
                crate::error::E_SYMLINK_REJECTED,
                format!(
                    "{label} `{}` rejected: symlink not allowed (O_NOFOLLOW)",
                    path.display()
                ),
            );
        }
        crate::error::Failure::new(
            crate::error::E_IO,
            format!("failed opening {label} `{}`: {e}", path.display()),
        )
    })
}

/// Read a bounded UTF-8 file using `O_NOFOLLOW | O_NONBLOCK`.
pub fn read_regular_utf8_bounded(
    path: &std::path::Path,
    max_bytes: u64,
    label: &str,
    too_large_code: &'static str,
) -> Result<String, crate::error::Failure> {
    let read = read_regular_file_bounded(path, max_bytes, label, too_large_code)?;
    String::from_utf8(read.bytes).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_IO,
            format!("{label} `{}` is not valid UTF-8: {e}", path.display()),
        )
    })
}

/// Obtain the effective UID of the current process via `/proc/self` (zero `unsafe`).
pub fn current_process_uid() -> Result<u32, crate::error::Failure> {
    let meta = std::fs::metadata("/proc/self").map_err(|e| {
        crate::error::Failure::new(crate::error::E_IO, format!("failed reading /proc/self uid: {e}"))
    })?;
    Ok(meta.uid())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nofollow_nonblock_flags_include_both_bits() {
        let flags = nofollow_nonblock_flags();
        assert_ne!(flags & O_NOFOLLOW_FLAG, 0);
        assert_ne!(flags & O_NONBLOCK_FLAG, 0);
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            assert_eq!(O_NOFOLLOW_FLAG, 0o400_000);
            assert_eq!(O_NONBLOCK_FLAG, 0o4_000);
        }
        #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
        {
            assert_eq!(O_NOFOLLOW_FLAG, 0o100_000);
            assert_eq!(O_NONBLOCK_FLAG, 0o4_000);
        }
    }

    #[test]
    fn growing_file_past_reserved_stat_len_fails_closed() {
        use std::io::Write as _;
        let dir = std::env::temp_dir().join(format!(
            "noble-execd-io-grow-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let path = dir.join("growing.npkg");
        std::fs::write(&path, b"1234").expect("write initial 4 bytes");

        let file = open_regular_nofollow(&path, "npkg").expect("open");
        let stat = snapshot_file_stat(&file, "npkg").expect("stat");
        assert_eq!(stat.len, 4);

        // Simulate concurrent writer growing the file past its reserved 4-byte budget.
        let mut writer = std::fs::OpenOptions::new()
            .append(true)
            .open(&path)
            .expect("open append");
        writer.write_all(b"567890").expect("append bytes");
        writer.flush().expect("flush");

        let err = read_open_regular_file_bounded(
            file,
            stat,
            &path,
            1024 * 1024,
            "npkg",
            "E_NPKG_TOO_LARGE",
        )
        .expect_err("file growing past reserved stat.len MUST fail closed");
        assert_eq!(err.code(), "E_NPKG_TOO_LARGE");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn intermediate_symlink_component_rejected_and_fd_confinement_enforced() {
        let dir = std::env::temp_dir().join(format!(
            "noble-execd-io-sym-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let allowed = dir.join("allowed");
        let outside = dir.join("outside");
        std::fs::create_dir_all(&allowed).expect("mkdir allowed");
        std::fs::create_dir_all(&outside).expect("mkdir outside");
        let outside_file = outside.join("secret.npkg");
        std::fs::write(&outside_file, b"outside").expect("write outside");
        let sym_sub = allowed.join("sub");
        std::os::unix::fs::symlink(&outside, &sym_sub).expect("symlink sub -> outside");

        let via_symlink = sym_sub.join("secret.npkg");
        let err = verify_no_symlink_components(&via_symlink, "npkg")
            .expect_err("intermediate dir symlink MUST be rejected");
        assert_eq!(err.code(), crate::error::E_SYMLINK_REJECTED);

        // Even if opened directly via symlink, post-open fd confinement catches escape outside `allowed`.
        let opened = open_regular_nofollow(&outside_file, "npkg").expect("open outside");
        let st = snapshot_file_stat(&opened, "npkg").expect("stat");
        let canon_allowed = std::fs::canonicalize(&allowed).expect("canon allowed");
        let fd_err = verify_open_fd_confined(&opened, &st, &[canon_allowed.clone()], "npkg")
            .expect_err("open fd outside allowed root MUST fail closed");
        assert_eq!(fd_err.code(), crate::error::E_PATH_NOT_ALLOWED);

        let inside_file = canon_allowed.join("ok.npkg");
        std::fs::write(&inside_file, b"ok").expect("write inside");
        let opened_ok = open_regular_nofollow(&inside_file, "npkg").expect("open inside");
        let st_ok = snapshot_file_stat(&opened_ok, "npkg").expect("stat inside");
        let resolved = verify_open_fd_confined(&opened_ok, &st_ok, &[canon_allowed], "npkg")
            .expect("inside root fd must pass");
        assert_eq!(resolved, inside_file);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
