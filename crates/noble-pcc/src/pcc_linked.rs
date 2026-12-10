#![forbid(unsafe_code)]
//! Receipt schema constant for legacy linked-call verification (`noble-pcc`).
//!
//! All Option A linked-call Lean source generation and callee `.olean` custody live in
//! `noble-pcc-legacy::pcc_linked`.

pub const PCC_LINKED_RECEIPT_SCHEMA: &str = "noble-pcc-linked-verify/v1";
