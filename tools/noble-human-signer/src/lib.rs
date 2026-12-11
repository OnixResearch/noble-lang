#![forbid(unsafe_code)]
//! Outside-TCB stateful 2-level NIST SP 800-208 HSS/LMS human-approval signer CLI.
//!
//! Strictly outside the Noble PCC Trusted Computing Base:
//! - Generates & holds private HSS/LMS signing keys strictly outside git repositories.
//! - Maintains crash-safe monotonic OTS leaf state (`0o600`, `O_NOFOLLOW`, `create_new`,
//!   `fsync` + atomic rename + directory `fsync`) advancing BEFORE emitting any signature.
//! - Emits detached 2-level HSS approvals verified directly by
//!   `noble_pcc::pqc_lms::verify_hss_signature`.

pub mod ceremony;
pub mod cli;
pub mod hss_signer;
