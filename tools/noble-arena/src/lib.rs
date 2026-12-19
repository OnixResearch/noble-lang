#![forbid(unsafe_code)]
//! Noble Arena — 100% Real, Zero-Mock, Zero-Rust-SQL-Engine E2E Backend.
//!
//! Combines:
//! - Real Pure `.nssa` SQLite `.npkg` v3 (`noble_sqlite` + `#![no_std]` `NoStdLeanKernel` CIC replay
//!   + SP 800-208 LMS authentication + `NpkgVfsRunner`),
//! - Real AMD Zen 5 head-to-head benchmarks against `libsqlite3` (`noble_sqlite_bench`),
//! - Real adversarial Red-Team admission testing (`attack_engine`),
//! - Real 2-node Iroh QUIC `MicroVmTeleportNode` cluster (`cluster`) supporting verified zero-downtime
//!   hot-swaps and sub-ms SQLite `World` teleports with `ERR_SIP_TRANSFERRED` split-brain proofs,
//! - Bounded HTTP/1.1 + SSE Mission Control server (`server`).

pub mod attack_engine;
pub mod cluster;
pub mod engine;
pub mod server;
pub mod types;

use std::fmt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Once;

static TOOLCHAIN_ENV_INIT: Once = Once::new();

/// Closed, structured error type for Noble Arena operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArenaError {
    Io(String),
    Toolchain(String),
    NpkgVerify { code: String, message: String },
    Sql { nssa_rc: Option<i64>, code: String, message: String },
    Teleport { code: String, message: String },
    Hotswap { code: String, message: String },
    Benchmark(String),
    InvalidInput(String),
    IntegrityFailed(String),
    Http(String),
}

impl ArenaError {
    pub fn code(&self) -> &str {
        match self {
            Self::Io(_) => "E_ARENA_IO",
            Self::Toolchain(_) => "E_ARENA_TOOLCHAIN",
            Self::NpkgVerify { code, message: _ } => code.as_str(),
            Self::Sql {
                nssa_rc: _,
                code,
                message: _,
            } => code.as_str(),
            Self::Teleport { code, message: _ } => code.as_str(),
            Self::Hotswap { code, message: _ } => code.as_str(),
            Self::Benchmark(_) => "E_ARENA_BENCHMARK",
            Self::InvalidInput(_) => "E_ARENA_INVALID_INPUT",
            Self::IntegrityFailed(_) => "E_ARENA_INTEGRITY_FAILED",
            Self::Http(_) => "E_ARENA_HTTP",
        }
    }
}

impl fmt::Display for ArenaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(m)
            | Self::Toolchain(m)
            | Self::Benchmark(m)
            | Self::InvalidInput(m)
            | Self::IntegrityFailed(m)
            | Self::Http(m) => write!(f, "{}: {m}", self.code()),
            Self::NpkgVerify { code, message }
            | Self::Teleport { code, message }
            | Self::Hotswap { code, message } => write!(f, "{code}: {message}"),
            Self::Sql {
                nssa_rc,
                code,
                message,
            } => match nssa_rc {
                Some(rc) => write!(f, "{code} (nssa_rc={rc}): {message}"),
                None => write!(f, "{code}: {message}"),
            },
        }
    }
}

impl std::error::Error for ArenaError {}

/// Resolve canonical repository root from `CARGO_MANIFEST_DIR` (`tools/noble-arena`).
pub fn default_repo_root() -> Result<PathBuf, ArenaError> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .map_err(|e| ArenaError::Io(format!("failed to resolve repo root: {e}")))
}

/// Normalize optional `NOBLE_*_BIN` environment variables into the canonical variables read by
/// `noble-sqlite` and `noble-sqlite-bench` (`NOBLE_LEAN_BIN_DIR`, `NOBLE_CLANG`) without ever
/// hardcoding host-specific store paths.
pub fn normalize_toolchain_env() {
    TOOLCHAIN_ENV_INIT.call_once(|| {
        if std::env::var_os("NOBLE_LEAN_BIN_DIR").is_none() {
            if let Ok(lean_bin) = std::env::var("NOBLE_LEAN_BIN") {
                let trimmed = lean_bin.trim();
                if !trimmed.is_empty() {
                    if let Some(parent) = Path::new(trimmed).parent() {
                        if !parent.as_os_str().is_empty() {
                            std::env::set_var("NOBLE_LEAN_BIN_DIR", parent);
                        }
                    }
                }
            } else if let Ok(le_bin) = std::env::var("NOBLE_LEANEXPORT_BIN") {
                let trimmed = le_bin.trim();
                if !trimmed.is_empty() {
                    if let Some(parent) = Path::new(trimmed).parent() {
                        if !parent.as_os_str().is_empty() {
                            std::env::set_var("NOBLE_LEAN_BIN_DIR", parent);
                        }
                    }
                }
            }
        }

        if std::env::var_os("NOBLE_CLANG").is_none() {
            if let Ok(clang_bin) = std::env::var("NOBLE_CLANG_BIN") {
                let trimmed = clang_bin.trim();
                if !trimmed.is_empty() {
                    std::env::set_var("NOBLE_CLANG", trimmed);
                }
            }
        }
    });
}

/// Probe the official `sqlite3` CLI dynamically via `NOBLE_SQLITE3_BIN` or `PATH`.
pub fn probe_sqlite3_bin() -> Result<String, ArenaError> {
    if let Ok(val) = std::env::var("NOBLE_SQLITE3_BIN") {
        let trimmed = val.trim();
        if !trimmed.is_empty() && Path::new(trimmed).is_file() {
            return Ok(trimmed.to_string());
        }
    }
    if Command::new("sqlite3").arg("--version").output().is_ok() {
        return Ok("sqlite3".to_string());
    }
    Err(ArenaError::Toolchain(
        "official `sqlite3` binary not found (set NOBLE_SQLITE3_BIN or add sqlite3 to PATH)"
            .to_string(),
    ))
}

/// Detect the official `sqlite3` version string dynamically.
pub fn probe_sqlite3_version() -> Result<String, ArenaError> {
    let bin = probe_sqlite3_bin()?;
    let out = Command::new(&bin)
        .arg("--version")
        .output()
        .map_err(|e| ArenaError::Toolchain(format!("invoke `{bin} --version`: {e}")))?;
    if !out.status.success() {
        return Err(ArenaError::Toolchain(format!(
            "`{bin} --version` exited with {:?}",
            out.status.code()
        )));
    }
    let raw = String::from_utf8_lossy(&out.stdout);
    let ver = raw
        .split_whitespace()
        .next()
        .unwrap_or("unknown")
        .to_string();
    Ok(ver)
}
