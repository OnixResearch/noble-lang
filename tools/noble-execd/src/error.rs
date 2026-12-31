#![forbid(unsafe_code)]
//! Fail-closed structured error codes for `noble-execd` and `noble-exec` (`#![no_std] + alloc`).

use alloc::string::String;
#[cfg(feature = "posix-host")]
use alloc::string::ToString;

pub const E_USAGE: &str = "E_EXECD_USAGE";
pub const E_UNAVAILABLE: &str = "E_EXECD_UNAVAILABLE";
pub const E_PROTOCOL: &str = "E_EXECD_PROTOCOL";
pub const E_IO: &str = "E_EXECD_IO";
pub const E_NOT_REGULAR_FILE: &str = "E_EXECD_NOT_REGULAR_FILE";
pub const E_SYMLINK_REJECTED: &str = "E_EXECD_SYMLINK_REJECTED";
pub const E_NOT_EXECUTABLE: &str = "E_NPKG_NOT_EXECUTABLE";
pub const E_PAYLOAD_SLICE: &str = "E_NPKG_PAYLOAD_SLICE";
pub const E_CACHE_CORRUPT: &str = "E_EXECD_CACHE_CORRUPT";
pub const E_CACHE_DIGEST_MISMATCH: &str = "E_EXECD_CACHE_DIGEST_MISMATCH";
pub const E_CACHE_PERMS: &str = "E_EXECD_CACHE_PERMS";
pub const E_FSVERITY_REQUIRED: &str = "E_EXECD_FSVERITY_REQUIRED";
pub const E_EXEC_FAILED: &str = "E_EXECD_EXEC_FAILED";
pub const E_CONCURRENCY_LIMIT: &str = "E_EXECD_CONCURRENCY_LIMIT";
pub const E_CACHE_CAPACITY: &str = "E_EXECD_CACHE_CAPACITY";
pub const E_PATH_NOT_ALLOWED: &str = "E_EXECD_PATH_NOT_ALLOWED";
pub const E_UNADMITTED_REJECTED: &str = "E_EXECD_UNADMITTED_REJECTED";
pub const E_SPEC_UNVERIFIED: &str = "E_EXECD_SPEC_UNVERIFIED";

/// Fail-closed structured error with stable machine-readable error code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    code: String,
    message: String,
}

impl Failure {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }

    #[cfg(feature = "posix-host")]
    pub fn from_witness(err: &noble_witness_check::WitnessCheckError) -> Self {
        Self {
            code: err.code.to_string(),
            message: err.message.clone(),
        }
    }

    pub fn from_core_npkg(err: &noble_verify_core::NpkgCoreError) -> Self {
        Self {
            code: String::from(err.code),
            message: err.message.clone(),
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

impl core::fmt::Display for Failure {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for Failure {}
