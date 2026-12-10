#![forbid(unsafe_code)]
//! Zero-Trust Distributed Global Code/Proof Store Adapter over Iroh QUIC.
//!
//! Strictly outside Noble's Trusted Computing Base (`noble-pcc`, `noble-pcc-core`,
//! `noble-witness-check`, `noble-ssa`). Untrusted Iroh peers, relays, DHT nodes,
//! and doc indexes can never admit or hot-swap unverified code.

pub mod core;
pub mod fs_slot;
pub mod iroh_transport;
pub mod witness_adapter;
