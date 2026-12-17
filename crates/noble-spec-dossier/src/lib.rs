#![forbid(unsafe_code)]
//! Noble 4-Layer Content-Addressed Identity (`noble-canon-json/v1`), Dual-Spec Dossier
//! Verifier, Mutation Kill-Rate Harness, and Adversarial Spec-Breaker.
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), zero `#[allow(...)]`, minimal dependencies
//! (`blake3`, `serde`, `serde_json`).

pub mod canon;
pub mod dossier;
pub mod foundry_bridge;
pub mod harness;
pub mod identity;
pub mod lean_spec;
pub mod residual;
pub mod spec_breaker;
pub mod standards;
pub mod subsumption;
