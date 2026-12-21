#![forbid(unsafe_code)]
//! Unified Rust CLI & library for Noble's Lattice workflow stages and standalone NSSA tools.
//!
//! Strictly `#![forbid(unsafe_code)]`, zero lint suppressions, zero external crates beyond the
//! workspace baseline (`blake3`, `serde`, `serde_json`, `noble-spec-dossier`, `noble-verify-core`).

pub mod common;
pub mod ebpf;
pub mod ecp5_bench;
pub mod extract_bytes;
pub mod hints;
pub mod levenshtein;
pub mod nssa_to_rtl_spec;
pub mod proof_oracle;
pub mod rsi_factory;
pub mod rsi_foundry;
pub mod rtl;
pub mod rtl_lap;
pub mod sandbox;
pub mod self_rsi_loop;
pub mod ship;
pub mod specialize;
