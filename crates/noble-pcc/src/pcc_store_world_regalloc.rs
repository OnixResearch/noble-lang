#![forbid(unsafe_code)]
//! Minimal StoreWorld v2 receipt schema constants (`noble-pcc`).
//!
//! All Option A regalloc Lean source generation, role policies, alloc-map validation, and
//! callee-store `.olean` custody live in `noble-pcc-legacy::pcc_store_world_regalloc`.

pub const PCC_REGALLOC_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-regalloc-verify/v1";
pub const PCC_SW_STORE_PORTABLE_SPEC_DOMAIN: &str = "noble-sw-store-portable-spec/v1";
pub const PCC_SW_STORE_CANONICAL_CONTRACT_NAME: &str = "noble-sw-store-canonical-contract/v1";
