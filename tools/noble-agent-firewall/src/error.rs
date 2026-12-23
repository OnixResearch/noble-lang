#![forbid(unsafe_code)]
//! Fail-closed structured error codes for `noble-agent-firewall`.

use alloc::{format, string::String};
use core::fmt;

pub const E_USAGE: &str = "E_FW_USAGE";
pub const E_IO: &str = "E_FW_IO";
pub const E_NOT_REGULAR_FILE: &str = "E_FW_NOT_REGULAR_FILE";
pub const E_SYMLINK_REJECTED: &str = "E_FW_SYMLINK_REJECTED";
pub const E_FILE_TOO_LARGE: &str = "E_FW_FILE_TOO_LARGE";
pub const E_POLICY_UNVERIFIED: &str = "E_FW_POLICY_UNVERIFIED";
pub const E_POLICY_INVALID: &str = "E_FW_POLICY_INVALID";
pub const E_NPKG_ADMISSION_FAILED: &str = "E_FW_NPKG_ADMISSION_FAILED";
pub const E_EXECD_DENIED: &str = "E_FW_EXECD_DENIED";
pub const E_EXECD_PROTOCOL: &str = "E_FW_EXECD_PROTOCOL";
pub const E_PAYLOAD_TOO_LARGE: &str = "E_FW_PAYLOAD_TOO_LARGE";
pub const E_DUPLICATE_JSON_KEY: &str = "E_FW_DUPLICATE_JSON_KEY";
pub const E_JSON_DEPTH_EXCEEDED: &str = "E_FW_JSON_DEPTH_EXCEEDED";
pub const E_JSON_SYNTAX: &str = "E_FW_JSON_SYNTAX";
pub const E_NON_OBJECT_ROOT: &str = "E_FW_NON_OBJECT_ROOT";
pub const E_INVALID_JSONRPC: &str = "E_FW_INVALID_JSONRPC";
pub const E_METHOD_DENIED: &str = "E_FW_METHOD_DENIED";
pub const E_TOOL_DENIED: &str = "E_FW_TOOL_DENIED";
pub const E_ARG_DENIED: &str = "E_FW_ARG_DENIED";
pub const E_PROMPT_INJECTION: &str = "E_FW_PROMPT_INJECTION";
pub const E_EGRESS_SECRET_BLOCKED: &str = "E_FW_EGRESS_SECRET_BLOCKED";
pub const E_EGRESS_PATH_BLOCKED: &str = "E_FW_EGRESS_PATH_BLOCKED";
pub const E_AUDIT_CHAIN_TAMPERED: &str = "E_FW_AUDIT_CHAIN_TAMPERED";
pub const E_AUDIT_CAPACITY: &str = "E_FW_AUDIT_CAPACITY";
pub const E_TRANSPORT: &str = "E_FW_TRANSPORT";
pub const E_NON_LOOPBACK_BIND: &str = "E_FW_NON_LOOPBACK_BIND";
pub const E_GATEKEEPER_DENIED: &str = "E_FW_GATEKEEPER_DENIED";

/// Fail-closed structured error with stable machine-readable code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FirewallError {
    code: &'static str,
    message: String,
}

impl FirewallError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    #[cfg(feature = "posix-host")]
    pub fn from_witness(err: &noble_witness_check::WitnessCheckError) -> Self {
        Self {
            code: E_NPKG_ADMISSION_FAILED,
            message: format!("{}: {}", err.code, err.message),
        }
    }

    pub fn from_verify_core(err: &noble_verify_core::NpkgCoreError) -> Self {
        Self {
            code: E_NPKG_ADMISSION_FAILED,
            message: format!("{}: {}", err.code, err.message),
        }
    }

    pub const fn code(&self) -> &'static str {
        self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for FirewallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for FirewallError {}
