#![forbid(unsafe_code)]
//! Thin compatibility re-export facade for [`noble_isa_lap::x86_typed`].
//!
//! The pure bidirectional x86-64 / AVX2 / AVX-512 Adapted LAP instruction encoder/decoder
//! lives in the standalone `noble-isa-lap` workspace crate.

pub use noble_isa_lap::x86_typed::*;
