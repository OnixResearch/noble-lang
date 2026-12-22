#![forbid(unsafe_code)]
//! Pure bidirectional x86-64 / AVX2 / AVX-512 and AArch64 (`ARMv8-A`) Adapted LAP
//! (Lisp Assembly Program) instruction encoder, decoder, and symbolic assembler.
//!
//! This crate contains ONLY the ISA instruction sets, single-specification bidirectional
//! encode/decode tables, and symbolic assemblers:
//! - [`x86_typed`]: x86-64, AVX2, AVX-512BW, StoreWorld, RegAlloc, Superopt, and OS-bridge LAP
//! - [`aarch64_typed`]: AArch64 (`ARMv8-A`) LAP mirroring `Aarch64PureSem.A64Instr`
//!
//! Strictly decoupled from `noble-pcc`, `noble-research`, and OS/PVH/unikernel builders:
//! - `#![forbid(unsafe_code)]`
//! - Zero lint-suppression attributes
//! - Zero `Raw(...)` instruction constructors

pub mod aarch64_typed;
pub mod isa_spec;
pub mod rewrite_opt;
pub mod x86_typed;

