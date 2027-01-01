#![forbid(unsafe_code)]
//! Zero-Trust Distributed Global Code/Proof Store Adapter over Iroh QUIC.
//!
//! Strictly outside Noble's Trusted Computing Base (`noble-pcc`, `noble-pcc-core`,
//! `noble-witness-check`, `noble-ssa`). Re-exports the offline-first `noble-store-core`
//! modules (`core`, `fs_slot`, `local_disk`) and adds Iroh QUIC networking, gossip,
//! and subprocess witness verification adapters.

pub use noble_store_core::core;
pub use noble_store_core::fs_slot;
pub use noble_store_core::local_disk;
pub use noble_store_core::mantle_adapter;
pub use noble_store_core::mantle_compat;
pub use noble_store_core::nsto_dag_linker;
pub use noble_store_core::nsto_subtype_edges;
pub use noble_store_core::ouroboros_store;
pub use noble_store_core::spec_market;
pub use noble_store_core::storage_port;
pub use noble_store_core::ucm_effects;
pub use noble_store_core::ucm_namespace;
pub use noble_store_core::ucm_proof_cache;
pub use noble_store_core::ucm_verified_cutoff;

pub mod bao_stream_verify;
pub mod blake3_foundry_kit;
pub mod dag_compose_cli;
pub mod disk_store;
pub mod fleet_registry;
pub mod foundry_daemon;
pub mod gossip_mesh;
pub mod iroh_transport;
pub mod mantle_native_bridge;
pub mod microvm_teleport;
pub mod rsi_market_loop;
pub mod spec_resolver;
pub mod standards_foundry_kit;
pub mod store_bridge;
pub mod subtype_edge_store;
pub mod superopt_market;
pub mod ucm_cache_sync;
pub mod ucm_multiplex;
pub mod ucm_remote_compute;
pub mod ucm_sync;
pub mod witness_adapter;
