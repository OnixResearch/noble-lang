#![forbid(unsafe_code)]
//! Fail-closed structured error codes for `noble-execd` and `noble-exec`.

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

    pub fn from_witness(err: &noble_witness_check::WitnessCheckError) -> Self {
        Self {
            code: err.code.to_string(),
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

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for Failure {}
