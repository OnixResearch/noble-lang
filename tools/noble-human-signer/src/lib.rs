#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "posix-host"), no_std)]
//! Outside-TCB stateful 2-level NIST SP 800-208 HSS/LMS human-approval signer CLI.
//!
//! FCIS Hexagonal Architecture:
//! - Pure `#![no_std] + alloc` core (`SignerError`, `ports`, `ceremony` pure types/invariants/SP 800-208
//!   verification via `noble-verify-core`) compiles offline for bare-metal targets
//!   (`x86_64-unknown-none`, `aarch64-unknown-none`) with ZERO POSIX/std deps.
//! - POSIX host imperative shell (`cli`, `hss_signer`, `ceremony::{cli, ops, store}`) is gated
//!   behind `#[cfg(feature = "posix-host")]` (enabled by default).
//!
//! Strictly outside the Noble PCC Trusted Computing Base:
//! - Generates & holds private HSS/LMS signing keys strictly outside git repositories.
//! - Maintains crash-safe monotonic OTS leaf state (`0o600`, `O_NOFOLLOW`, `create_new`,
//!   `fsync` + atomic rename + directory `fsync`) advancing BEFORE emitting any signature.
//! - Emits detached 2-level HSS approvals verified directly by
//!   `noble_verify_core::pqc_lms::verify_hss_signature`.

extern crate alloc;
#[cfg(all(test, not(feature = "posix-host")))]
extern crate std;

use alloc::string::String;
use core::fmt;

/// Structured fail-closed error for `noble-human-signer` (`#![no_std] + alloc`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignerError {
    pub code: &'static str,
    pub message: String,
}

impl SignerError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for SignerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for SignerError {}

pub mod ceremony;
#[cfg(feature = "posix-host")]
pub mod cli;
#[cfg(feature = "posix-host")]
pub mod hss_signer;
pub mod ports;
#[cfg(feature = "posix-host")]
pub(crate) mod serde_lms;
