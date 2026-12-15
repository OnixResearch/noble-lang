#![forbid(unsafe_code)]
//! Thin compatibility re-export facade for [`noble_isa_lap::aarch64_typed`].
//!
//! The pure bidirectional AArch64 (`ARMv8-A`) Adapted LAP instruction encoder/decoder
//! lives in the standalone `noble-isa-lap` workspace crate.

pub use noble_isa_lap::aarch64_typed::*;
