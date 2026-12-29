#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]
//! Zero-POSIX Offline-First Zero-Trust Code/Proof Store Core (`noble-store-core`).
//!
//! Compiles cleanly in `#![no_std]` + `alloc` for bare-metal targets (`x86_64-unknown-none`,
//! `aarch64-unknown-none`) with ZERO `libc`, ZERO `nix`, ZERO `rustix`, ZERO `iroh`, ZERO
//! `tokio`, and ZERO networking dependencies. Enable the optional `std` feature (enabled by
//! default) for host-filesystem persistence (`fs_slot` and `local_disk`).
//!
//! Structural guarantees:
//! - Slot admission (`VerifiedImplSlot::admit`) requires a sealed `AdmissionReceipt`
//!   constructed strictly from a Step 3 `noble_verify_core::evidence::AdmissionCapability`
//!   (private constructor, ZERO `Deserialize`, ZERO `..` wildcards in admission/digest/binding).
//! - Preserves all 6 hostile-store consumer-owned callee bindings (`entry_precondition`,
//!   `target_offset`, `callee_bytes_blake3`, `contract_id`, `exec_fn`, `peak_stack_fn` > 0)
//!   plus transitive dependency compatibility checks.
//! - Hexagonal `SlotStoragePort` strictly over typed keys (`ContractId`, `AbiId`, `Blake3Hex32`)
//!   with pure `#![no_std]` `InMemorySlotStorage` and `ZeroTrustSlotController<S>`.
//! - 3-step selection (Eligibility -> Preference via `compare_bounds` / explicit zero-proof
//!   `HeuristicBenchmark` -> Layout Binding + fresh artifact-bound receipt) enforced identically
//!   across `InMemorySlotTable`, `ZeroTrustSlotController`, and `AtomicFsSlotTable`.

extern crate alloc;

pub mod bao_stream;
pub mod core;
pub mod flat_dag_store;
pub mod mantle_compat;
pub mod merkle_world;
pub mod nsto_dag_linker;
pub mod nsto_subtype_edges;
pub mod ouroboros_store;
pub mod proof_commit_store;
pub mod reflective_ablation;
pub mod spec_market;
pub mod storage_port;
pub mod ucm_effects;
pub mod ucm_namespace;
pub mod ucm_proof_cache;
pub mod ucm_propagate;
pub mod ucm_verified_cutoff;

pub use flat_dag_store::{
    get_flat_dag, get_refined_type_dag, get_store_world_prog_dag, put_flat_dag,
    put_refined_type_dag, put_store_world_prog_dag, StoredFlatDagReceipt,
    E_FLAT_DAG_BLOB_NOT_FOUND, E_FLAT_DAG_ROOT_MISMATCH,
};

pub use ouroboros_store::{
    FourWayParityDigests, GenesisAnchor, OuroborosCanonicalNodeSpec, OuroborosDagSnapshot,
    OuroborosFixedPointReceipt, OuroborosHotSwapReceipt, OuroborosNodeEnvelopeInput,
    OuroborosNodeRole, OuroborosStoreError, OuroborosStoreErrorKind, OuroborosStoreNode,
    OUROBOROS_CANONICAL_NODES, OUROBOROS_STORE_TCB_NODE_COUNT,
};

pub use proof_commit_store::{
    reassemble_leanexport_chunks, split_newline_aligned_leanexport_chunks, FloatingNpkgTipState,
    LeanExportChunkManifest, LeanExportChunkPayload, LeanExportChunkRef, ProofCommitStore,
    ProofCommitStoreError, PublishedProofCommit, SplitLeanExportResult,
    DEFAULT_LEANEXPORT_CHUNK_TARGET_BYTES, LEANEXPORT_CHUNK_MANIFEST_SCHEMA_V1,
    MAX_LEANEXPORT_CHUNKS, MAX_LEANEXPORT_TOTAL_BYTES, MAX_PUBLISHED_PROOF_COMMITS,
    MAX_STORED_LEANEXPORT_CHUNKS,
};

pub use merkle_world::{
    check_dep_cut_unaffected, commit_world_root, decode_nmd1_any, decode_nmd1_node,
    diff_hamt_roots, encode_nmd1_node, equiv_edge_key, hamt_collect_reachable, hamt_get,
    hamt_insert, hamt_remove, index_flat_dag_subgraphs, insert_pareto_candidate,
    insert_pareto_candidate_unadmitted, load_pareto_frontier, load_world_root, lookup_equiv_edge,
    lookup_subgraph_proof,
    pareto_dominates, pareto_frontier_key, reconcile_world_from_peer,
    reconcile_world_from_peer_admitting, record_equiv_edge, resolve_pareto_optimal,
    world_collect_reachable, world_node_identity, AdmittedParetoCandidate, EquivEdgeReceipt,
    EquivEdgeRecord, MerkleDiffPlan, MerkleHamtIndex, ParetoAdmissionTier, ParetoCandidate,
    ParetoCandidateMetrics, ParetoCandidateReceipt, ParetoFrontierTable, ReconcileReceipt,
    SubgraphIndexReceipt, WorldNodeKind, WorldRootCommitInput, WorldRootSnapshot,
    E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH, E_MERKLE_WORLD_CORRUPT_PARETO,
    E_MERKLE_WORLD_EQUIV_CONFLICT, E_MERKLE_WORLD_INVALID_NPKG, E_MERKLE_WORLD_INVALID_PATH,
    E_MERKLE_WORLD_LIMIT_EXCEEDED, E_MERKLE_WORLD_MVCC_DIVERGED, E_MERKLE_WORLD_MVCC_DOWNGRADE,
    E_MERKLE_WORLD_UNADMITTED_CANDIDATE, MAX_HAMT_DEPTH, MAX_MVCC_ANCESTRY_STEPS,
    MAX_PARETO_CT_LEVEL, NMD1_MAGIC, NPKG_V3_MAGIC,
};

#[cfg(feature = "std")]
pub mod fleet_ca_store;
#[cfg(feature = "std")]
pub mod fs_slot;
#[cfg(feature = "std")]
pub mod local_disk;
#[cfg(feature = "std")]
pub mod mantle_adapter;
#[cfg(feature = "std")]
pub use local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
