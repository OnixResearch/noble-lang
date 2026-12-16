#![forbid(unsafe_code)]
//! Content-addressed immutable ELF payload cache (`<cache-dir>/<artifact_blake3>.elf`).
//!
//! Atomic write-to-temp (`create_new`, `0o600`) -> `sync_all` -> `chmod 0o500` ->
//! optional `fsverity enable` -> atomic no-clobber `hard_link` + temp unlink.
//! Never overwrites a mismatched existing file.

use std::io::Write as _;
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _, PermissionsExt as _};

const CACHE_FILE_MODE: u32 = 0o500;
const TEMP_FILE_MODE: u32 = 0o600;
const CACHE_DIR_MODE: u32 = 0o755;
const STANDARD_FSVERITY_PATHS: &[&str] = &[
    "/usr/bin/fsverity",
    "/run/current-system/sw/bin/fsverity",
    "/usr/sbin/fsverity",
];

/// Policy for optional Linux `fs-verity` sealing of cached immutable payloads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FsVerityMode {
    Auto,
    Required,
    Off,
}

impl FsVerityMode {
    pub fn parse(raw: &str) -> Result<Self, crate::error::Failure> {
        match raw {
            "auto" => Ok(Self::Auto),
            "required" => Ok(Self::Required),
            "off" => Ok(Self::Off),
            other => Err(crate::error::Failure::new(
                crate::error::E_USAGE,
                format!("invalid --fsverity mode `{other}` (expected auto|required|off)"),
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Required => "required",
            Self::Off => "off",
        }
    }
}

/// Policy for validating a cached ELF file on warm hits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyMode {
    /// Re-hash the cached ELF via BLAKE3 unless `fs-verity` kernel sealing is active.
    Rehash,
    /// Trust daemon-owned `0o500` immutable file matching recorded `(dev, ino, len, mtime)`.
    TrustImmutable,
}

impl VerifyMode {
    pub fn parse(raw: &str) -> Result<Self, crate::error::Failure> {
        match raw {
            "rehash" => Ok(Self::Rehash),
            "trust-immutable" => Ok(Self::TrustImmutable),
            other => Err(crate::error::Failure::new(
                crate::error::E_USAGE,
                format!("invalid --cache-verify mode `{other}` (expected rehash|trust-immutable)"),
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rehash => "rehash",
            Self::TrustImmutable => "trust-immutable",
        }
    }
}

/// Immutable record of a materialized cache file at `<cache-dir>/<artifact_blake3>.elf`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadRecord {
    pub path: std::path::PathBuf,
    pub stat: crate::io::FileStatSnapshot,
    pub is_fsverity_enabled: bool,
}

struct TempCleanupGuard {
    path: std::path::PathBuf,
}

impl Drop for TempCleanupGuard {
    fn drop(&mut self) {
        if let Err(err) = std::fs::remove_file(&self.path) {
            if err.kind() != std::io::ErrorKind::NotFound {
                eprintln!("warning: failed removing temp cache file `{}`: {err}", self.path.display());
            }
        }
    }
}

/// Content-addressed ELF payload cache store.
pub struct PayloadStore {
    dir: std::path::PathBuf,
    daemon_uid: u32,
    fsverity_mode: FsVerityMode,
    fsverity_bin: Option<std::path::PathBuf>,
    verify_mode: VerifyMode,
    temp_seq: std::sync::atomic::AtomicU64,
}

fn validate_absolute_fsverity_bin(
    path: &std::path::Path,
) -> Result<std::path::PathBuf, crate::error::Failure> {
    if path.as_os_str().is_empty()
        || !path.is_absolute()
        || path
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return Err(crate::error::Failure::new(
            crate::error::E_USAGE,
            format!(
                "fsverity_bin `{}` must be an absolute path without `..` components (ambient $PATH lookup is forbidden)",
                path.display()
            ),
        ));
    }
    Ok(path.to_path_buf())
}

fn resolve_standard_fsverity_bin() -> Option<std::path::PathBuf> {
    for candidate in STANDARD_FSVERITY_PATHS {
        let p = std::path::Path::new(candidate);
        if let Ok(meta) = std::fs::metadata(p) {
            let mode = meta.mode();
            if meta.file_type().is_file() && (mode & 0o111) != 0 && (mode & 0o002) == 0 {
                return Some(p.to_path_buf());
            }
        }
    }
    None
}

impl PayloadStore {
    pub fn open(
        dir: std::path::PathBuf,
        fsverity_mode: FsVerityMode,
        fsverity_bin: Option<std::path::PathBuf>,
        verify_mode: VerifyMode,
    ) -> Result<Self, crate::error::Failure> {
        let resolved_fsverity_bin = match fsverity_bin {
            Some(explicit) => Some(validate_absolute_fsverity_bin(&explicit)?),
            None => match fsverity_mode {
                FsVerityMode::Off => None,
                FsVerityMode::Auto | FsVerityMode::Required => resolve_standard_fsverity_bin(),
            },
        };
        std::fs::create_dir_all(&dir).map_err(|e| io_err("creating cache dir", &dir, &e))?;
        let meta = std::fs::symlink_metadata(&dir).map_err(|e| io_err("stat cache dir", &dir, &e))?;
        if !meta.file_type().is_dir() {
            return Err(crate::error::Failure::new(
                crate::error::E_CACHE_CORRUPT,
                format!("cache dir `{}` is not a real directory", dir.display()),
            ));
        }
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(CACHE_DIR_MODE))
            .map_err(|e| io_err("chmod cache dir", &dir, &e))?;
        let daemon_uid = crate::io::current_process_uid()?;
        let canonical = std::fs::canonicalize(&dir).map_err(|e| io_err("canonicalizing cache dir", &dir, &e))?;
        Ok(Self {
            dir: canonical,
            daemon_uid,
            fsverity_mode,
            fsverity_bin: resolved_fsverity_bin,
            verify_mode,
            temp_seq: std::sync::atomic::AtomicU64::new(0),
        })
    }

    pub fn dir(&self) -> &std::path::Path { &self.dir }
    pub const fn fsverity_mode(&self) -> FsVerityMode { self.fsverity_mode }
    pub const fn verify_mode(&self) -> VerifyMode { self.verify_mode }

    pub fn artifact_path(
        &self,
        artifact_blake3_hex: &str,
    ) -> Result<std::path::PathBuf, crate::error::Failure> {
        if artifact_blake3_hex.len() != 64
            || !artifact_blake3_hex
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(crate::error::Failure::new(
                crate::error::E_CACHE_CORRUPT,
                format!("invalid artifact_blake3 hex `{artifact_blake3_hex}`"),
            ));
        }
        Ok(self.dir.join(format!("{artifact_blake3_hex}.elf")))
    }

    pub fn materialize_verified(
        &self,
        artifact_blake3_hex: &str,
        payload_bytes: &[u8],
    ) -> Result<PayloadRecord, crate::error::Failure> {
        let dst = self.artifact_path(artifact_blake3_hex)?;
        if std::fs::symlink_metadata(&dst).is_ok() {
            return self.validate_existing_file(&dst, artifact_blake3_hex, None);
        }
        let seq = self.temp_seq.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let tmp_path = self.dir.join(format!(".tmp.{artifact_blake3_hex}.{}.{seq}", std::process::id()));
        let guard = TempCleanupGuard { path: tmp_path.clone() };
        write_staged_temp(&tmp_path, payload_bytes)?;
        let is_fsverity_enabled = self.apply_fsverity(&tmp_path)?;
        match std::fs::hard_link(&tmp_path, &dst) {
            Ok(()) => {
                drop(guard);
                let file = crate::io::open_regular_nofollow(&dst, "cached elf")?;
                let stat = crate::io::snapshot_file_stat(&file, "cached elf")?;
                self.check_stat_perms(&stat, &dst)?;
                Ok(PayloadRecord { path: dst, stat, is_fsverity_enabled })
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                drop(guard);
                self.validate_existing_file(&dst, artifact_blake3_hex, None)
            }
            Err(e) => Err(crate::error::Failure::new(
                crate::error::E_IO,
                format!("atomic cache publish failed for `{}`: {e}", dst.display()),
            )),
        }
    }

    pub fn validate_warm_hit(
        &self,
        record: &PayloadRecord,
        artifact_blake3_hex: &str,
    ) -> Result<PayloadRecord, crate::error::Failure> {
        let should_rehash = match self.verify_mode {
            VerifyMode::Rehash => !record.is_fsverity_enabled,
            VerifyMode::TrustImmutable => false,
        };
        if should_rehash {
            return self.validate_existing_file(&record.path, artifact_blake3_hex, Some(record));
        }
        let file = crate::io::open_regular_nofollow(&record.path, "cached elf")?;
        let stat = crate::io::snapshot_file_stat(&file, "cached elf")?;
        self.check_stat_perms(&stat, &record.path)?;
        if stat != record.stat {
            return self.validate_existing_file(&record.path, artifact_blake3_hex, Some(record));
        }
        Ok(record.clone())
    }

    fn validate_existing_file(
        &self,
        path: &std::path::Path,
        artifact_blake3_hex: &str,
        prior: Option<&PayloadRecord>,
    ) -> Result<PayloadRecord, crate::error::Failure> {
        let read = crate::io::read_regular_file_bounded(
            path,
            noble_witness_check::npkg::NPKG_MAX_FILE_BYTES,
            "cached elf",
            crate::error::E_CACHE_CORRUPT,
        )?;
        let actual_hex = blake3::hash(&read.bytes).to_hex().to_string();
        if actual_hex != artifact_blake3_hex {
            return Err(crate::error::Failure::new(
                crate::error::E_CACHE_DIGEST_MISMATCH,
                format!(
                    "refusing to overwrite tampered cache file `{}` (found `{actual_hex}`, expected `{artifact_blake3_hex}`)",
                    path.display()
                ),
            ));
        }
        self.check_stat_perms(&read.stat, path)?;
        let is_fsverity_enabled = match prior {
            Some(p) if p.is_fsverity_enabled && p.stat == read.stat => true,
            _ => self.apply_fsverity(path)?,
        };
        Ok(PayloadRecord { path: path.to_path_buf(), stat: read.stat, is_fsverity_enabled })
    }

    fn check_stat_perms(
        &self,
        stat: &crate::io::FileStatSnapshot,
        path: &std::path::Path,
    ) -> Result<(), crate::error::Failure> {
        if stat.uid != self.daemon_uid {
            return Err(crate::error::Failure::new(
                crate::error::E_CACHE_PERMS,
                format!("cache file `{}` uid {} != daemon uid {}", path.display(), stat.uid, self.daemon_uid),
            ));
        }
        if (stat.mode & 0o222) != 0 || (stat.mode & 0o777) != CACHE_FILE_MODE {
            return Err(crate::error::Failure::new(
                crate::error::E_CACHE_PERMS,
                format!("cache file `{}` mode 0o{:03o} != required 0o{:03o}", path.display(), stat.mode, CACHE_FILE_MODE),
            ));
        }
        Ok(())
    }

    fn apply_fsverity(&self, path: &std::path::Path) -> Result<bool, crate::error::Failure> {
        if self.fsverity_mode == FsVerityMode::Off {
            return Ok(false);
        }
        let Some(ref bin) = self.fsverity_bin else {
            return match self.fsverity_mode {
                FsVerityMode::Required => Err(crate::error::Failure::new(
                    crate::error::E_FSVERITY_REQUIRED,
                    "fsverity binary not found at standard absolute system paths and no absolute --fsverity-bin provided",
                )),
                FsVerityMode::Auto | FsVerityMode::Off => Ok(false),
            };
        };
        let validated_bin = validate_absolute_fsverity_bin(bin)?;
        match std::process::Command::new(&validated_bin)
            .env_clear()
            .arg("enable")
            .arg(path)
            .output()
        {
            Ok(out) if out.status.success() => Ok(true),
            Ok(out) if self.fsverity_mode == FsVerityMode::Required => Err(crate::error::Failure::new(
                crate::error::E_FSVERITY_REQUIRED,
                format!("fsverity enable failed on `{}`: {}", path.display(), String::from_utf8_lossy(&out.stderr).trim()),
            )),
            Err(e) if self.fsverity_mode == FsVerityMode::Required => Err(crate::error::Failure::new(
                crate::error::E_FSVERITY_REQUIRED,
                format!("fsverity binary `{}` unavailable: {e}", validated_bin.display()),
            )),
            Ok(_) | Err(_) => Ok(false),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_relative_and_traversal_fsverity_bin_paths() {
        let dir = std::env::temp_dir().join(format!(
            "noble-execd-cache-fsverity-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        for bad in [
            std::path::PathBuf::from("fsverity"),
            std::path::PathBuf::from("./fsverity"),
            std::path::PathBuf::from("bin/fsverity"),
            std::path::PathBuf::from("/usr/bin/../bin/fsverity"),
        ] {
            let err = PayloadStore::open(
                dir.clone(),
                FsVerityMode::Auto,
                Some(bad.clone()),
                VerifyMode::Rehash,
            )
            .err()
            .expect("relative or traversal fsverity_bin MUST fail closed");
            assert_eq!(
                err.code(),
                crate::error::E_USAGE,
                "unexpected error code for `{}`: {err}",
                bad.display()
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

fn io_err(action: &str, path: &std::path::Path, err: &std::io::Error) -> crate::error::Failure {
    crate::error::Failure::new(crate::error::E_IO, format!("failed {action} `{}`: {err}", path.display()))
}

fn write_staged_temp(
    tmp_path: &std::path::Path,
    payload_bytes: &[u8],
) -> Result<(), crate::error::Failure> {
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(TEMP_FILE_MODE)
        .open(tmp_path)
        .map_err(|e| io_err("creating temp", tmp_path, &e))?;
    file.write_all(payload_bytes).map_err(|e| io_err("writing temp", tmp_path, &e))?;
    file.sync_all().map_err(|e| io_err("syncing temp", tmp_path, &e))?;
    file.set_permissions(std::fs::Permissions::from_mode(CACHE_FILE_MODE))
        .map_err(|e| io_err("chmod 0o500 temp", tmp_path, &e))?;
    Ok(())
}
