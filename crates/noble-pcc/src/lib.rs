#![forbid(unsafe_code)]
//! TRUSTED minimal Proof-Carrying Code consumer (`noble-pcc`).
//!
//! Strict one-way dependency boundary: `noble-pcc` depends ONLY on `noble-pcc-elf-core`
//! (Verus + Vermilion-audited `#![no_std]` zero-dependency ELF64/interval/extent
//! core), optional `noble-pcc-core` (behind feature `pvh-audit` for static-PVH page-table audit),
//! `noble-ssa-ast` (minimal zero-codegen AST/parser/Merkle/roles crate), `blake3`, `serde`, and
//! `serde_json` — **never** on untrusted `noble-lower` or full `noble-ssa`!
//!
//! Responsibilities:
//! - Zero-trust loader-view ELF64 extraction (`pcc_elf`, `verify_elf`)
//! - Content-addressed BLAKE3 proof/artifact store (`refinement_store`)
//! - Consumer-owned hash-pinned Lean 4.35 theorem binder and independent kernel re-check
//!   runner (`nanoda_bin` + `con-ron` + `leanchecker-paranoid --fresh`) (`release`, `pcc_store_world*`)

pub mod claim_registry;
pub mod cli;
pub mod loader_image;
pub mod pcc_elf;
pub mod pcc_leaf;
pub mod pcc_linked;
pub mod pcc_report;
pub mod pcc_store_world;
pub mod pcc_store_world_regalloc;
pub mod pqc_lms;
pub mod release;
pub mod strict_json;

