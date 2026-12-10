#![forbid(unsafe_code)]
//! Legacy pre-StoreWorld and Option A reflective PCC verifiers, Alive2 refinement store,
//! FFI ELF cert verifier, and R5 static-PVH admission extracted out of the core Option-B-only
//! `noble-pcc` TCB.
//!
//! Strict one-way dependency boundary: `noble-pcc-legacy` depends on `noble-pcc`,
//! NEVER the other way around.

pub mod bridge_audit;
pub mod cli;
pub mod composed_os_image;
pub mod linkset;
pub mod linkset_offline;
pub mod pcc_elf_btv;
pub mod pcc_leaf;
pub mod pcc_leaf_core;
pub mod pcc_legacy_runner;
pub mod pcc_linked;
pub mod pcc_linked_core;
pub mod pcc_mem;
pub mod pcc_mem_core;
pub mod pcc_regalloc_cli;
pub mod pcc_report;
pub mod pcc_store_world;
pub mod pcc_store_world_cli;
pub mod pcc_store_world_regalloc;
pub mod r5_loader_admission;
pub mod r5_release_profile;
pub mod refinement_store;
pub mod release;
pub mod verify_elf;

pub(crate) fn serde_default_none<T>() -> Option<T> { None }
pub(crate) fn serde_default_vec<T>() -> Vec<T> { Vec::new() }
pub(crate) fn serde_default_string() -> String { String::new() }
