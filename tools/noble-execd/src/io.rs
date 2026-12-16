#![forbid(unsafe_code)]
//! Single-read safe Unix file I/O enforcing `O_NOFOLLOW | O_NONBLOCK`, regular-file-only
//! checks, and strict byte-length caps with zero `unsafe`.

use std::io::Read as _;
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};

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

/// Read at most `max_bytes` from an already-opened `O_NOFOLLOW | O_NONBLOCK` regular file
/// whose `fstat` snapshot has already been validated (single-open, zero TOCTOU).
pub fn read_open_regular_file_bounded(
    file: std::fs::File,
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
    let cap = max_bytes.saturating_add(1);
    let initial_cap = usize::try_from(stat.len.min(1024 * 1024))
        .map_err(|_| crate::error::Failure::new(too_large_code, "file size exceeds usize"))?;
    let mut bytes = Vec::with_capacity(initial_cap);
    file.take(cap).read_to_end(&mut bytes).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_IO,
            format!("failed reading {label} `{}`: {e}", path.display()),
        )
    })?;
    let actual_u64 = u64::try_from(bytes.len())
        .map_err(|_| crate::error::Failure::new(too_large_code, "read length exceeds u64"))?;
    if actual_u64 > max_bytes {
        return Err(crate::error::Failure::new(
            too_large_code,
            format!(
                "{label} `{}` grew past {max_bytes}-byte cap during read",
                path.display()
            ),
        ));
    }
    Ok(BoundedFileRead { bytes, stat })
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
}
