#![forbid(unsafe_code)]
//! Shared StoreWorld receipt schema & independent-kernel timeout constants (`noble-pcc`).
//!
//! All Option A StoreWorld reflective Lean source emission and callee `.olean` custody live in
//! `noble-pcc-legacy::pcc_store_world`.

pub const PCC_STORE_WORLD_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-verify/v1";
pub const DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000;
