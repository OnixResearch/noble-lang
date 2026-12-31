#![forbid(unsafe_code)]
//! Noble CI & Core Developer Tools (`noble-tools`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero new external dependencies)
//! porting:
//!   - `linkset`: AND-OR linkset solver, `check_locked`, `authorize_now`, and `noble-verify-core::linked_admission` checks
//!   - `json_lower`: strict AST equality & mutation fail-closed JSON lowerer
//!   - `wasm_uleb_check`: WASM 1.0 T2 decoder, symbolic validator & 5th-byte ULEB128/SLEB128 guard
//!   - `mcp_server`: untrusted JSON-RPC 2.0 stdio MCP server & 101+ assertion confinement self-test
//!   - `crypto_so` + `evidence_transport` + `lms_signer`: `libnoble_crypto.npkg`/`.so` builder, verifier & hot-swap
//!   - `release_bundle`: consumer release bundle stager (`libnoble_crypto.npkg`, `libnoble_parse.npkg`, 4-ISA fat `.npkg`)

pub mod crypto_so;
pub mod dag_cli;
pub mod evidence_transport;
pub mod evolve_cli;
pub mod json_lower;
pub mod linkset;
pub mod lms_signer;
pub mod mcp_server;
pub mod native_refine_cli;
pub mod nfd1_view;
pub mod option_b_sketch;
pub mod parallel_kernel;
pub mod release_bundle;
pub mod rsi_store_loop;
pub mod self_dogfood_gate;
pub mod show_export;
pub mod spec_guide;
pub mod stdlib_ffi_pack;
pub mod two_level_guard;
pub mod ucm_cache_cli;
pub mod ucm_cli;
pub mod ucm_cutoff_cli;
pub mod ucm_effects_cli;
pub mod ucm_lsp;
pub mod ucm_propagate_cli;
pub mod ucm_prove_test_cli;
pub mod valence_bridge;
pub mod view;
pub mod wasm_playground;
pub mod wasm_uleb_check;
pub mod workflow_cli;
pub mod z3_contract_oracle;
