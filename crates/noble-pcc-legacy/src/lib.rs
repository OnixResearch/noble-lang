#![forbid(unsafe_code)]
//! Legacy pre-StoreWorld PCC verifiers, Alive2 refinement store, FFI ELF cert verifier,
//! and scalar/mem BTV runners extracted out of the core `noble-pcc` TCB.
//!
//! Strict one-way dependency boundary: `noble-pcc-legacy` depends on `noble-pcc`,
//! NEVER the other way around.

pub mod cli;
pub mod pcc_elf_btv;
pub mod pcc_mem;
pub mod refinement_store;
pub mod verify_elf;
