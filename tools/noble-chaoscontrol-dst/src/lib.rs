#![forbid(unsafe_code)]
//! Deterministic Simulation Testing (DST) core and ChaosControl workload for
//! Noble's Verus-verified `noble-pcc-core` primitives and crash-safe dual-bank
//! VirtIO-Blk CAFS + Receipt-Gated Atomic Slot Table.
//!
//! Strictly outside Noble's Trusted Computing Base (TCB).

pub mod baremetal_dst_1000x;
pub mod cafs_disk;
pub mod pcc_core_model;
pub mod preflight_shrink;
pub mod pvh_dst;
pub mod sev_snp_attest;
pub mod slot_table;
pub mod workload;
