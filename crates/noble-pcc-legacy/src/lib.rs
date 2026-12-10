#![forbid(unsafe_code)]
//! Legacy pre-StoreWorld PCC verifiers, Alive2 refinement store, FFI ELF cert verifier,
//! and scalar/mem BTV runners extracted out of the core `noble-pcc` TCB.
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
pub mod pcc_legacy_runner;
pub mod pcc_linked;
pub mod pcc_mem;
pub mod pcc_mem_core;
pub mod pcc_regalloc_cli;
pub mod pcc_report;
pub mod pcc_store_world_cli;
pub mod r5_release_profile;
pub mod refinement_store;
pub mod verify_elf;
