#![forbid(unsafe_code)]
//! Offline-First Zero-Trust Code/Proof Store Core (`noble-store-core`).
//!
//! Zero `iroh`, zero `tokio`, zero networking dependencies.
//!
//! Structural guarantees:
//! - Slot admission (`VerifiedImplSlot::admit`) requires a sealed `AdmissionReceipt`
//!   constructed strictly from a Step 3 `noble_verify_core::evidence::AdmissionCapability`
//!   (private constructor, ZERO `Deserialize`, ZERO `..` wildcards in admission/digest/binding).
//! - Preserves all 6 hostile-store consumer-owned callee bindings (`entry_precondition`,
//!   `target_offset`, `callee_bytes_blake3`, `contract_id`, `exec_fn`, `peak_stack_fn` > 0)
//!   plus transitive dependency compatibility checks.
//! - Live `contract/` and `impl/` directory entries with text-hash candidate discovery
//!   followed by exact semantic matching (`sw_import_id`, `contract_id`, `abi_id`, `proof_context_id`).
//! - 3-step selection (Eligibility -> Preference via `compare_bounds` / explicit zero-proof
//!   `HeuristicBenchmark` -> Layout Binding + fresh artifact-bound receipt) enforced identically
//!   in both `InMemorySlotTable` and `AtomicFsSlotTable`.

pub mod core;
pub mod fs_slot;
pub mod local_disk;
