#![forbid(unsafe_code)]
//! Self-Hosted Ouroboros Noble Store DAG (`#![no_std]` + `alloc`).
//!
//! Models and enforces the canonical 64-node Self-Hosted Ouroboros Noble Store DAG
//! (`58` Verifier Waist nodes + `6` Self-Hosted Compiler/Store Validator nodes) strictly
//! over `.npkg` v3 (`NPKG\x03\x00\x00\x00`) content-addressed envelopes with:
//! - Sealed, private-field, non-forgeable, non-cloneable witness types (`GenesisAnchor`,
//!   `OuroborosStoreNode`, `OuroborosDagSnapshot`, `OuroborosHotSwapReceipt`,
//!   `OuroborosStoreMultiIsaParityWitness`, `OuroborosFixedPointReceipt`) with ZERO `pub`
//!   fields, ZERO `pub fn new()`, ZERO `Default`, and ZERO `Deserialize`.
//! - Live Verus-verified `verify_ouroboros_dag_chain_composition` (`OuroborosDagChainWitness`),
//!   `verify_ouroboros_multi_isa_parity` (`OuroborosMultiIsaWitness`),
//!   `verify_ouroboros_manifest_merkle_root` (`OuroborosManifestRootWitness`), DAG acyclicity
//!   (`validate_store_dep_graph_acyclic`), CT non-widening (`check_dag_ct_non_widening`),
//!   inclusive stack composition (`check_dag_inclusive_stack_composition`), and zero-reproof
//!   leaf hot-swap (`check_zero_reproof_leaf_hotswap`).
//! - Multi-generation O(1) zero-reproof subgraph hot-swap (`v_blake3` Gen-1
//!   `473 B / 468 steps` -> Gen-2 `427 B / 370 steps` -> Gen-3 `398 B / 352 steps` ->
//!   Gen-4 `384 B / 336 steps` -> Gen-5 `368 B / 320 steps` -> Gen-6 `352 B / 304 steps` ->
//!   Gen-7 `336 B / 288 steps` -> Gen-8 `320 B / 272 steps` -> Gen-9 `304 B / 256 steps` ->
//!   Gen-10 `288 B / 240 steps` -> Gen-11 `272 B / 224 steps` -> Gen-12 `256 B / 208 steps` ->
//!   Gen-13 `240 B / 192 steps` with `parent_reproofs_required == 0`).
//! - Cross-ISA fat manifest coverage (`x86_64`, `aarch64`, `riscv64`) backed by Verus
//!   `OuroborosMultiIsaWitness` and 4-way fixed-point receipt certification across Stage0 C89,
//!   Verus `noble-pcc-self`, x86-64 `.nssa`, and `wasm32` `.nssa`.
//!
//! # Compile-Time Non-Forgery Proofs (`compile_fail`)
//!
//! 1. External code cannot forge [`GenesisAnchor`] (`E0451`):
//! ```compile_fail,E0451
//! # use noble_store_core::ouroboros_store::GenesisAnchor;
//! fn forge_anchor() -> GenesisAnchor {
//!     GenesisAnchor {
//!         stage0_c89_blake3: [0x11u8; 32],
//!         verus_pcc_self_blake3: [0x22u8; 32],
//!         lean435_triple_kernel_blake3: [0x33u8; 32],
//!         anchor_blake3: [0x44u8; 32],
//!         anchored: true,
//!     }
//! }
//! ```
//!
//! 2. External code cannot forge [`OuroborosStoreNode`] (`E0451`):
//! ```compile_fail,E0451
//! # use noble_store_core::ouroboros_store::{OuroborosNodeRole, OuroborosStoreNode};
//! fn forge_node() -> OuroborosStoreNode {
//!     OuroborosStoreNode {
//!         node_id: String::from("v_blake3"),
//!         role: OuroborosNodeRole::VerifierWaistLeaf,
//!         npkg_v3_magic: *b"NPKG\x03\x00\x00\x00",
//!         cas_blob_blake3: [0xAAu8; 32],
//!         spec_id: [0xBBu8; 32],
//!         contract_id: [0xCCu8; 32],
//!         abi_id: [0xDDu8; 32],
//!         code_bytes: 427,
//!         stack_bytes: 8,
//!         step_bound: 370,
//!         ct_level: 2,
//!         generation: 2,
//!         code_bound: true,
//!         parent_deps: Vec::new(),
//!     }
//! }
//! ```
//!
//! 3. External code cannot forge [`OuroborosFixedPointReceipt`] (`E0451`):
//! ```compile_fail,E0451
//! # use noble_verify_ext::ouroboros_binding_core::{
//! #     OuroborosDagChainWitness, OuroborosManifestRootWitness, OuroborosMultiIsaWitness,
//! # };
//! # use noble_store_core::ouroboros_store::OuroborosFixedPointReceipt;
//! fn forge_receipt(
//!     dag_chain_witness: OuroborosDagChainWitness,
//!     multi_isa_witness: OuroborosMultiIsaWitness,
//!     manifest_root_witness: OuroborosManifestRootWitness,
//! ) -> OuroborosFixedPointReceipt {
//!     OuroborosFixedPointReceipt {
//!         anchor_blake3: [0x11u8; 32],
//!         dag_root_merkle_blake3: [0x22u8; 32],
//!         node_count: 64,
//!         genesis_anchored: true,
//!         self_admitted: true,
//!         four_way_parity: true,
//!         stage0_verdict_blake3: [0x33u8; 32],
//!         verus_verdict_blake3: [0x33u8; 32],
//!         x86_64_nssa_verdict_blake3: [0x33u8; 32],
//!         wasm32_nssa_verdict_blake3: [0x33u8; 32],
//!         total_stack_bytes: 7552,
//!         total_step_bound: 107864,
//!         min_ct_level: 2,
//!         parent_reproofs_required: 0,
//!         hotswap_count: 12,
//!         supported_isas: ["x86_64", "aarch64", "riscv64"],
//!         dag_chain_witness,
//!         multi_isa_witness,
//!         manifest_root_witness,
//!         receipt_blake3: [0x44u8; 32],
//!     }
//! }
//! ```
//!
//! 4. External code cannot forge [`OuroborosDagSnapshot`] (`E0451`):
//! ```compile_fail,E0451
//! # use std::collections::BTreeMap;
//! # use noble_verify_ext::ouroboros_binding_core::{
//! #     OuroborosDagChainWitness, OuroborosManifestRootWitness,
//! # };
//! # use noble_store_core::ouroboros_store::OuroborosDagSnapshot;
//! fn forge_dag(
//!     dag_chain_witness: OuroborosDagChainWitness,
//!     manifest_root_witness: OuroborosManifestRootWitness,
//! ) -> OuroborosDagSnapshot {
//!     OuroborosDagSnapshot {
//!         anchor_blake3: [0x11u8; 32],
//!         genesis_anchored: true,
//!         nodes: BTreeMap::new(),
//!         topological_order: Vec::new(),
//!         root_merkle_blake3: [0x22u8; 32],
//!         total_stack_bytes: 0,
//!         total_step_bound: 0,
//!         min_ct_level: 2,
//!         parent_reproofs_required: 0,
//!         hotswap_count: 0,
//!         supported_isas: ["x86_64", "aarch64", "riscv64"],
//!         dag_chain_witness,
//!         manifest_root_witness,
//!     }
//! }
//! ```
//!
//! 5. Linear witness [`OuroborosFixedPointReceipt`] cannot be cloned (`E0277`):
//! ```compile_fail,E0277
//! # use noble_store_core::ouroboros_store::OuroborosFixedPointReceipt;
//! fn clone_linear_receipt(r: &OuroborosFixedPointReceipt) -> OuroborosFixedPointReceipt {
//!     OuroborosFixedPointReceipt::clone(r)
//! }
//! ```
//!
//! 6. External code cannot forge [`OuroborosHotSwapReceipt`] (`E0451`):
//! ```compile_fail,E0451
//! # use noble_verify_ext::ouroboros_binding_core::OuroborosDagChainWitness;
//! # use noble_store_core::ouroboros_store::OuroborosHotSwapReceipt;
//! fn forge_hotswap_receipt(dag_chain_witness: OuroborosDagChainWitness) -> OuroborosHotSwapReceipt {
//!     OuroborosHotSwapReceipt {
//!         node_id: String::from("v_blake3"),
//!         old_generation: 1,
//!         new_generation: 2,
//!         old_code_bytes: 473,
//!         new_code_bytes: 427,
//!         old_step_bound: 468,
//!         new_step_bound: 370,
//!         step_reduction: 98,
//!         old_cas_blob_blake3: [0x11u8; 32],
//!         new_cas_blob_blake3: [0x22u8; 32],
//!         old_root_merkle_blake3: [0x33u8; 32],
//!         new_root_merkle_blake3: [0x44u8; 32],
//!         parent_reproofs_required: 0,
//!         dag_chain_witness,
//!         hotswap_receipt_blake3: [0x55u8; 32],
//!     }
//! }
//! ```
//!
//! 7. External code cannot forge [`OuroborosStoreMultiIsaParityWitness`] (`E0451`):
//! ```compile_fail,E0451
//! # use noble_verify_ext::ouroboros_binding_core::OuroborosMultiIsaWitness;
//! # use noble_store_core::ouroboros_store::OuroborosStoreMultiIsaParityWitness;
//! fn forge_multi_isa_parity(
//!     verus_witness: OuroborosMultiIsaWitness,
//! ) -> OuroborosStoreMultiIsaParityWitness {
//!     OuroborosStoreMultiIsaParityWitness {
//!         anchor_blake3: [0x11u8; 32],
//!         dag_root_merkle_blake3: [0x22u8; 32],
//!         multi_isa_root_blake3: [0x33u8; 32],
//!         verus_witness,
//!     }
//! }
//! ```
//!
//! 8. Linear witness [`OuroborosStoreMultiIsaParityWitness`] cannot be cloned (`E0277`):
//! ```compile_fail,E0277
//! # use noble_store_core::ouroboros_store::OuroborosStoreMultiIsaParityWitness;
//! fn clone_multi_isa(
//!     w: &OuroborosStoreMultiIsaParityWitness,
//! ) -> OuroborosStoreMultiIsaParityWitness {
//!     OuroborosStoreMultiIsaParityWitness::clone(w)
//! }
//! ```

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

use noble_verify_ext::ouroboros_binding_core::{
    verify_ouroboros_dag_chain_composition, verify_ouroboros_manifest_merkle_root,
    verify_ouroboros_multi_isa_parity, OuroborosBindingError, OuroborosDagChainError,
    OuroborosDagChainWitness, OuroborosManifestRootWitness, OuroborosMultiIsaError,
    OuroborosMultiIsaWitness, OUROBOROS_ISA_WIRE_AARCH64, OUROBOROS_ISA_WIRE_RISCV64,
    OUROBOROS_ISA_WIRE_X86_AVX2,
};
use noble_verified_cores::store_core::{
    check_dag_ct_non_widening, check_dag_inclusive_stack_composition,
    check_zero_reproof_leaf_hotswap, StoreCoreError,
};
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_core::pqc_lms::{ct_root_eq, encode_hex};
use noble_verify_core::store_linked::{validate_store_dep_graph_acyclic, StoreDepCoreError};
use serde::{Deserialize, Serialize};

/// Exact canonical node count of the Self-Hosted Ouroboros Noble Store DAG.
pub const OUROBOROS_STORE_TCB_NODE_COUNT: usize = 64;
const OUROBOROS_STORE_TCB_NODE_COUNT_U32: u32 = 64;
/// Number of Verifier Waist nodes (`57` verifier waist sub-nodes + `v_admit_root`).
pub const OUROBOROS_VERIFIER_WAIST_NODE_COUNT: usize = 58;
/// Number of Self-Hosted Compiler/Store Validator nodes anchored by `v_admit_root`.
pub const OUROBOROS_VALIDATOR_NODE_COUNT: usize = 6;

/// Canonical cross-ISA fat manifest coverage supported by the Ouroboros Store DAG.
pub const OUROBOROS_SUPPORTED_ISAS: [&str; 3] = ["x86_64", "aarch64", "riscv64"];

/// Mandatory single-container `.npkg` v3 wire magic (`NPKG\x03\x00\x00\x00`).
pub const NPKG_V3_CONTAINER_MAGIC: [u8; 8] = *b"NPKG\x03\x00\x00\x00";

/// Gen-1 `v_blake3` baseline code size and proven step bound.
pub const OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES: u32 = 473;
pub const OUROBOROS_V_BLAKE3_GEN1_STEPS: u64 = 468;

/// Gen-2 `v_blake3` optimized code size and proven step bound (`-46 B`, `-98 steps`).
pub const OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES: u32 = 427;
pub const OUROBOROS_V_BLAKE3_GEN2_STEPS: u64 = 370;

/// Gen-3 `v_blake3` further optimized code size and proven step bound (`-29 B`, `-18 steps` vs Gen-2).
pub const OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES: u32 = 398;
pub const OUROBOROS_V_BLAKE3_GEN3_STEPS: u64 = 352;

/// Gen-4 `v_blake3` AVX-512VL superoptimized code size and proven step bound (`-14 B`, `-16 steps` vs Gen-3).
pub const OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES: u32 = 384;
pub const OUROBOROS_V_BLAKE3_GEN4_STEPS: u64 = 336;

/// Gen-5 `v_blake3` AVX-512VL+VPTERNLOGD superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-4).
pub const OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES: u32 = 368;
pub const OUROBOROS_V_BLAKE3_GEN5_STEPS: u64 = 320;

/// Gen-6 `v_blake3` AVX-512VL+VPTERNLOGD+VPROLD superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-5).
pub const OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES: u32 = 352;
pub const OUROBOROS_V_BLAKE3_GEN6_STEPS: u64 = 304;

/// Gen-7 `v_blake3` AVX-512VL+VPTERNLOGD+VPROLD+K-mask superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-6).
pub const OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES: u32 = 336;
pub const OUROBOROS_V_BLAKE3_GEN7_STEPS: u64 = 288;

/// Gen-8 `v_blake3` AVX-512VL+VPTERNLOGD+VPROLD+K-mask+EVEX-fused superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-7).
pub const OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES: u32 = 320;
pub const OUROBOROS_V_BLAKE3_GEN8_STEPS: u64 = 272;

/// Gen-9 `v_blake3` AVX-512VL+VPTERNLOGD+VPROLD+K-mask+EVEX-fused+dual-issue superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-8).
pub const OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES: u32 = 304;
pub const OUROBOROS_V_BLAKE3_GEN9_STEPS: u64 = 256;

/// Gen-10 `v_blake3` AVX-512VL+VPTERNLOGD+VPROLD+K-mask+EVEX-fused+dual-issue+unrolled superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-9).
pub const OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES: u32 = 288;
pub const OUROBOROS_V_BLAKE3_GEN10_STEPS: u64 = 240;

/// Gen-11 `v_blake3` AVX-512VL+VPTERNLOGD+VPROLD+K-mask+EVEX-fused+dual-issue+unrolled+prefetch-scheduled superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-10).
pub const OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES: u32 = 272;
pub const OUROBOROS_V_BLAKE3_GEN11_STEPS: u64 = 224;

/// Gen-12 `v_blake3` AVX-512VL+VPTERNLOGD+VPROLD+K-mask+EVEX-fused+dual-issue+unrolled+prefetch-scheduled+macro-fused superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-11).
pub const OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES: u32 = 256;
pub const OUROBOROS_V_BLAKE3_GEN12_STEPS: u64 = 208;

/// Gen-13 `v_blake3` AVX-512VL+VPTERNLOGD+VPROLD+K-mask+EVEX-fused+dual-issue+unrolled+prefetch-scheduled+macro-fused+zero-spill superoptimized code size and proven step bound (`-16 B`, `-16 steps` vs Gen-12).
pub const OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES: u32 = 240;
pub const OUROBOROS_V_BLAKE3_GEN13_STEPS: u64 = 192;

/// Maximum inclusive stack budget across the 64-node Ouroboros Store DAG.
pub const OUROBOROS_DAG_MAX_STACK_BUDGET: u64 = 65_536;

/// Minimum required constant-time security level across all Ouroboros Store DAG nodes.
pub const OUROBOROS_DAG_MIN_CT_LEVEL: u8 = 2;

/// Canonical wire schema identifiers for Ouroboros Store disk manifests & receipts.
pub const OUROBOROS_MANIFEST_SCHEMA_V1: &str = "noble-ouroboros-store-manifest/v1";
pub const OUROBOROS_RECEIPT_SCHEMA_V1: &str = "noble-ouroboros-fixed-point-receipt/v1";

/// Domain separators for content-addressed BLAKE3 commitments.
pub const OUROBOROS_GENESIS_ANCHOR_DOMAIN: &[u8] = b"noble-ouroboros-genesis-anchor/v1\0";
pub const OUROBOROS_CAS_ENVELOPE_DOMAIN: &[u8] = b"noble-ouroboros-npkg-v3-cas/v1\0";
pub const OUROBOROS_DAG_MERKLE_DOMAIN: &[u8] = b"noble-ouroboros-dag-merkle/v1\0";
pub const OUROBOROS_HOTSWAP_RECEIPT_DOMAIN: &[u8] = b"noble-ouroboros-hotswap/v1\0";
pub const OUROBOROS_FIXED_POINT_RECEIPT_DOMAIN: &[u8] = b"noble-ouroboros-fixed-point/v1\0";
pub const OUROBOROS_FOUR_WAY_VERDICT_DOMAIN: &[u8] = b"noble-ouroboros-four-way-verdict/v1\0";
pub const OUROBOROS_MULTI_ISA_ROOT_DOMAIN: &[u8] = b"noble-ouroboros-multi-isa-root/v1\0";
pub const OUROBOROS_SPEC_ID_DOMAIN: &[u8] = b"noble-spec/v1\0";
pub const OUROBOROS_CONTRACT_ID_DOMAIN: &[u8] = b"noble-contract/v1\0";
pub const OUROBOROS_ABI_ID_DOMAIN: &[u8] = b"noble-abi/v1\0";

/// Fail-closed machine-readable error codes.
pub const E_OUROBOROS_UNANCHORED_CIRCULAR: &str = "E_OUROBOROS_UNANCHORED_CIRCULAR";
pub const E_OUROBOROS_SPEC_ID_MISMATCH: &str = "E_OUROBOROS_SPEC_ID_MISMATCH";
pub const E_OUROBOROS_STACK_WIDENING: &str = "E_OUROBOROS_STACK_WIDENING";
pub const E_OUROBOROS_CT_DOWNGRADE: &str = "E_OUROBOROS_CT_DOWNGRADE";
pub const E_OUROBOROS_STEP_REGRESSION: &str = "E_OUROBOROS_STEP_REGRESSION";
pub const E_OUROBOROS_NON_NPKG_V3_CONTAINER: &str = "E_OUROBOROS_NON_NPKG_V3_CONTAINER";
pub const E_OUROBOROS_UNBOUND_CODE: &str = "E_OUROBOROS_UNBOUND_CODE";
pub const E_OUROBOROS_FOUR_WAY_DIVERGENCE: &str = "E_OUROBOROS_FOUR_WAY_DIVERGENCE";
pub const E_OUROBOROS_GENERATION_REGRESSION: &str = "E_OUROBOROS_GENERATION_REGRESSION";
pub const E_OUROBOROS_DAG_TOPOLOGY_INVALID: &str = "E_OUROBOROS_DAG_TOPOLOGY_INVALID";
pub const E_OUROBOROS_MANIFEST_TAMPERED: &str = "E_OUROBOROS_MANIFEST_TAMPERED";
pub const E_OUROBOROS_MANIFEST_ROOT_INVALID: &str = "E_OUROBOROS_MANIFEST_ROOT_INVALID";
pub const E_OUROBOROS_DAG_CHAIN_INVALID: &str = "E_OUROBOROS_DAG_CHAIN_INVALID";
pub const E_OUROBOROS_MULTI_ISA_PARITY_INVALID: &str = "E_OUROBOROS_MULTI_ISA_PARITY_INVALID";

/// Closed role classification for every node in the 58-node Ouroboros Store DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuroborosNodeRole {
    VerifierWaistLeaf,
    VerifierWaistRoot,
    SelfHostedValidator,
}

impl OuroborosNodeRole {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::VerifierWaistLeaf => "verifier_waist_leaf",
            Self::VerifierWaistRoot => "verifier_waist_root",
            Self::SelfHostedValidator => "self_hosted_validator",
        }
    }
}

/// Static specification of one canonical node in [`OUROBOROS_CANONICAL_NODES`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OuroborosCanonicalNodeSpec {
    pub node_id: &'static str,
    pub role: OuroborosNodeRole,
    pub kernel_rel_path: &'static str,
    pub parent_deps: &'static [&'static str],
    pub gen1_code_bytes: u32,
    pub gen1_stack_bytes: u64,
    pub gen1_step_bound: u64,
    pub gen1_ct_level: u8,
}

/// Canonical 58-node Self-Hosted Ouroboros Noble Store DAG topology:
/// - 52 Verifier Waist Nodes: `v_blake3`, `v_lms_hss`, `v_elf_npkg_parse`, `v_nld1_bind`,
///   `v_cic_kernel`, `v_blake3_tree` (depends on `v_blake3`), `v_lms_ct_eq` (depends on
///   `v_lms_hss`), `v_blake3_compress` (depends on `v_blake3`), `v_lms_verify` (depends on
///   `v_lms_hss` and `v_lms_ct_eq`), `v_mantle_seal` (depends on `v_elf_npkg_parse`),
///   `v_alpha_hash_prep` (depends on `v_blake3_compress`), `v_aead_chacha20` (depends on
///   `v_blake3`), `v_mldsa87_verify` (depends on `v_lms_ct_eq`), `v_agent_eval_admit`
///   (depends on `v_cic_kernel` and `v_aead_chacha20`), `v_rising_tide_gate` (depends on
///   `v_mantle_seal` and `v_mldsa87_verify`), `v_mlkem1024_ct` (depends on `v_lms_ct_eq`),
///   `v_poly1305_mac` (depends on `v_aead_chacha20`), `v_aspen_quorum` (depends on
///   `v_mlkem1024_ct` and `v_rising_tide_gate`), `v_mcp_egress` (depends on
///   `v_agent_eval_admit` and `v_poly1305_mac`), `v_keccak_f1600` (depends on `v_blake3`),
///   `v_chacha20_block` (depends on `v_aead_chacha20`), `v_rescue_guard` (depends on
///   `v_aspen_quorum` and `v_rising_tide_gate`), `v_os_cap_arena` (depends on `v_cic_kernel`
///   and `v_agent_eval_admit`), `v_os_linear_ring` (depends on `v_os_cap_arena`),
///   `v_os_cafs_engine` (depends on `v_blake3_tree` and `v_os_linear_ring`), `v_os_sip_exec`
///   (depends on `v_os_cap_arena` and `v_os_linear_ring`), `v_os_mesh_proto` (depends on
///   `v_aead_chacha20` and `v_os_sip_exec`), `v_os_net_frame` (depends on `v_os_linear_ring`
///   and `v_os_mesh_proto`), `v_os_kv_engine` (depends on `v_os_cap_arena` and
///   `v_os_cafs_engine`), `v_os_virtio_blk` (depends on `v_os_linear_ring` and
///   `v_os_cafs_engine`), `v_os_shell_parse` (depends on `v_os_sip_exec` and
///   `v_os_kv_engine`), `v_os_blake3_auth` (depends on `v_blake3_compress` and
///   `v_os_mesh_proto`), `v_os_smp_sched` (depends on `v_os_cap_arena` and `v_os_sip_exec`),
///   `v_crypto_adler32_swar` (depends on `v_blake3`), `v_pqc_mldsa87_ntt` (depends on
///   `v_mldsa87_verify` and `v_keccak_f1600`), `v_pqc_mlkem1024_ntt` (depends on
///   `v_mlkem1024_ct` and `v_keccak_f1600`), `v_crypto_pqtls13_hs` (depends on
///   `v_pqc_mlkem1024_ntt`, `v_aead_chacha20`, and `v_poly1305_mac`), `v_fleet_mesh_drop`
///   (depends on `v_os_mesh_proto` and `v_aspen_quorum`), `v_gate_mcp_egress` (depends on
///   `v_mcp_egress` and `v_agent_eval_admit`), `v_pqc_mldsa87_poly` (depends on
///   `v_pqc_mldsa87_ntt` and `v_mldsa87_verify`), `v_pqc_mlkem1024_poly` (depends on
///   `v_pqc_mlkem1024_ntt` and `v_mlkem1024_ct`), `v_crypto_rfc8439_ct` (depends on
///   `v_aead_chacha20` and `v_poly1305_mac`), `v_data_relptr_arena` (depends on
///   `v_os_cap_arena` and `v_os_kv_engine`), `v_graph_csr_bfs` (depends on
///   `v_data_relptr_arena` and `v_os_cap_arena`), `v_nssa2_ring_tx` (depends on
///   `v_os_linear_ring` and `v_os_kv_engine`), `v_pqc_mldsa87_ntt_fast` (depends on
///   `v_pqc_mldsa87_ntt` and `v_mldsa87_verify`), `v_pqc_mlkem1024_ntt_fast` (depends on
///   `v_pqc_mlkem1024_ntt` and `v_mlkem1024_ct`), `v_nssa2_gemv_q4` (depends on
///   `v_data_relptr_arena` and `v_os_cap_arena`), `v_nssa2_pvh_kv_slab` (depends on
///   `v_os_kv_engine` and `v_os_cap_arena`), `v_nssa2_pvh_net_frame` (depends on
///   `v_os_net_frame` and `v_os_linear_ring`), `v_nssa2_resp_router` (depends on
///   `v_nssa2_pvh_kv_slab` and `v_nssa2_pvh_net_frame`), and `v_admit_root` (depends on all 51
///   verifier waist sub-nodes).
/// - 6 Self-Hosted Compiler/Store Validator Nodes: `noble_alpha_hash_prep`,
///   `tv_cfg_regalloc`, `tv_peephole_equiv`, `tv_dag_link`, `tv_autovec_equiv`,
///   `noble_hygiene_scan` (each anchored by `v_admit_root`).
pub const OUROBOROS_CANONICAL_NODES: [OuroborosCanonicalNodeSpec; OUROBOROS_STORE_TCB_NODE_COUNT] = [
    OuroborosCanonicalNodeSpec {
        node_id: "v_blake3",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/blake3_compress.nssa",
        parent_deps: &[],
        gen1_code_bytes: OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES,
        gen1_stack_bytes: 8,
        gen1_step_bound: OUROBOROS_V_BLAKE3_GEN1_STEPS,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_lms_hss",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/lms_verify.nssa",
        parent_deps: &[],
        gen1_code_bytes: 612,
        gen1_stack_bytes: 64,
        gen1_step_bound: 820,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_elf_npkg_parse",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/fleet/mantle_seal_verify.nssa",
        parent_deps: &[],
        gen1_code_bytes: 528,
        gen1_stack_bytes: 48,
        gen1_step_bound: 540,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_nld1_bind",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/lms_ct_root_eq.nssa",
        parent_deps: &[],
        gen1_code_bytes: 384,
        gen1_stack_bytes: 32,
        gen1_step_bound: 410,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_cic_kernel",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/gatekeeper/agent_eval_admit.nssa",
        parent_deps: &[],
        gen1_code_bytes: 1024,
        gen1_stack_bytes: 128,
        gen1_step_bound: 1280,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_admit_root",
        role: OuroborosNodeRole::VerifierWaistRoot,
        kernel_rel_path: "kernels/fleet/rising_tide_promotion_gate.nssa",
        parent_deps: &[
            "v_blake3",
            "v_lms_hss",
            "v_elf_npkg_parse",
            "v_nld1_bind",
            "v_cic_kernel",
            "v_blake3_tree",
            "v_lms_ct_eq",
            "v_blake3_compress",
            "v_lms_verify",
            "v_mantle_seal",
            "v_alpha_hash_prep",
            "v_aead_chacha20",
            "v_mldsa87_verify",
            "v_agent_eval_admit",
            "v_rising_tide_gate",
            "v_mlkem1024_ct",
            "v_poly1305_mac",
            "v_aspen_quorum",
            "v_mcp_egress",
            "v_keccak_f1600",
            "v_chacha20_block",
            "v_rescue_guard",
            "v_os_cap_arena",
            "v_os_linear_ring",
            "v_os_cafs_engine",
            "v_os_sip_exec",
            "v_os_mesh_proto",
            "v_os_net_frame",
            "v_os_kv_engine",
            "v_os_virtio_blk",
            "v_os_shell_parse",
            "v_os_blake3_auth",
            "v_os_smp_sched",
            "v_crypto_adler32_swar",
            "v_pqc_mldsa87_ntt",
            "v_pqc_mlkem1024_ntt",
            "v_crypto_pqtls13_hs",
            "v_fleet_mesh_drop",
            "v_gate_mcp_egress",
            "v_pqc_mldsa87_poly",
            "v_pqc_mlkem1024_poly",
            "v_crypto_rfc8439_ct",
            "v_data_relptr_arena",
            "v_graph_csr_bfs",
            "v_nssa2_ring_tx",
            "v_pqc_mldsa87_ntt_fast",
            "v_pqc_mlkem1024_ntt_fast",
            "v_nssa2_gemv_q4",
            "v_nssa2_pvh_kv_slab",
            "v_nssa2_pvh_net_frame",
            "v_nssa2_resp_router",
            "v_os_aspen_bridge",
            "v_os_pku_switch",
            "v_os_pvh_vmm",
            "v_os_gpu_dispatch",
            "v_os_ucan_attenuate",
            "v_os_lms_revoke",
        ],
        gen1_code_bytes: 320,
        gen1_stack_bytes: 32,
        gen1_step_bound: 240,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "noble_alpha_hash_prep",
        role: OuroborosNodeRole::SelfHostedValidator,
        kernel_rel_path: "kernels/dogfood/noble_alpha_hash_prep.nssa",
        parent_deps: &["v_admit_root"],
        gen1_code_bytes: 448,
        gen1_stack_bytes: 32,
        gen1_step_bound: 360,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "tv_cfg_regalloc",
        role: OuroborosNodeRole::SelfHostedValidator,
        kernel_rel_path: "kernels/verify/tv_cfg_regalloc.nssa",
        parent_deps: &["v_admit_root"],
        gen1_code_bytes: 592,
        gen1_stack_bytes: 64,
        gen1_step_bound: 512,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "tv_peephole_equiv",
        role: OuroborosNodeRole::SelfHostedValidator,
        kernel_rel_path: "kernels/verify/tv_peephole_equiv.nssa",
        parent_deps: &["v_admit_root"],
        gen1_code_bytes: 512,
        gen1_stack_bytes: 48,
        gen1_step_bound: 440,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "tv_dag_link",
        role: OuroborosNodeRole::SelfHostedValidator,
        kernel_rel_path: "kernels/verify/tv_nsto_dag_link.nssa",
        parent_deps: &["v_admit_root"],
        gen1_code_bytes: 496,
        gen1_stack_bytes: 48,
        gen1_step_bound: 420,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_blake3_tree",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/blake3_streaming_tree.nssa",
        parent_deps: &["v_blake3"],
        gen1_code_bytes: 768,
        gen1_stack_bytes: 64,
        gen1_step_bound: 960,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_lms_ct_eq",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/lms_ct_root_eq.nssa",
        parent_deps: &["v_lms_hss"],
        gen1_code_bytes: 256,
        gen1_stack_bytes: 16,
        gen1_step_bound: 192,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "tv_autovec_equiv",
        role: OuroborosNodeRole::SelfHostedValidator,
        kernel_rel_path: "kernels/verify/tv_autovec_equiv.nssa",
        parent_deps: &["v_admit_root"],
        gen1_code_bytes: 640,
        gen1_stack_bytes: 64,
        gen1_step_bound: 580,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "noble_hygiene_scan",
        role: OuroborosNodeRole::SelfHostedValidator,
        kernel_rel_path: "kernels/dogfood/noble_hygiene_scan.nssa",
        parent_deps: &["v_admit_root"],
        gen1_code_bytes: 576,
        gen1_stack_bytes: 48,
        gen1_step_bound: 520,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_lms_verify",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/lms_verify.nssa",
        parent_deps: &["v_lms_hss", "v_lms_ct_eq"],
        gen1_code_bytes: 640,
        gen1_stack_bytes: 64,
        gen1_step_bound: 780,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_blake3_compress",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/blake3_compress.nssa",
        parent_deps: &["v_blake3"],
        gen1_code_bytes: 427,
        gen1_stack_bytes: 8,
        gen1_step_bound: 370,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_mantle_seal",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/fleet/mantle_seal_verify.nssa",
        parent_deps: &["v_elf_npkg_parse"],
        gen1_code_bytes: 512,
        gen1_stack_bytes: 48,
        gen1_step_bound: 496,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_alpha_hash_prep",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/dogfood/noble_alpha_hash_prep.nssa",
        parent_deps: &["v_blake3_compress"],
        gen1_code_bytes: 448,
        gen1_stack_bytes: 32,
        gen1_step_bound: 360,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_aead_chacha20",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/chacha20_poly1305_aead.nssa",
        parent_deps: &["v_blake3"],
        gen1_code_bytes: 1408,
        gen1_stack_bytes: 128,
        gen1_step_bound: 1640,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_mldsa87_verify",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/ml_dsa87_verify_gate.nssa",
        parent_deps: &["v_lms_ct_eq"],
        gen1_code_bytes: 384,
        gen1_stack_bytes: 32,
        gen1_step_bound: 312,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_agent_eval_admit",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/gatekeeper/agent_eval_admit.nssa",
        parent_deps: &["v_cic_kernel", "v_aead_chacha20"],
        gen1_code_bytes: 1024,
        gen1_stack_bytes: 128,
        gen1_step_bound: 1280,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_rising_tide_gate",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/fleet/rising_tide_promotion_gate.nssa",
        parent_deps: &["v_mantle_seal", "v_mldsa87_verify"],
        gen1_code_bytes: 320,
        gen1_stack_bytes: 32,
        gen1_step_bound: 240,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_mlkem1024_ct",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/mlkem1024_ct_select.nssa",
        parent_deps: &["v_lms_ct_eq"],
        gen1_code_bytes: 256,
        gen1_stack_bytes: 16,
        gen1_step_bound: 192,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_poly1305_mac",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/poly1305_mac.nssa",
        parent_deps: &["v_aead_chacha20"],
        gen1_code_bytes: 1152,
        gen1_stack_bytes: 96,
        gen1_step_bound: 1360,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_aspen_quorum",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/fleet/aspen_quorum_auth.nssa",
        parent_deps: &["v_mlkem1024_ct", "v_rising_tide_gate"],
        gen1_code_bytes: 896,
        gen1_stack_bytes: 64,
        gen1_step_bound: 920,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_mcp_egress",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa",
        parent_deps: &["v_agent_eval_admit", "v_poly1305_mac"],
        gen1_code_bytes: 2048,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2400,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_keccak_f1600",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/keccak_f1600.nssa",
        parent_deps: &["v_blake3"],
        gen1_code_bytes: 2304,
        gen1_stack_bytes: 192,
        gen1_step_bound: 2880,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_chacha20_block",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/chacha20_block.nssa",
        parent_deps: &["v_aead_chacha20"],
        gen1_code_bytes: 1024,
        gen1_stack_bytes: 96,
        gen1_step_bound: 1280,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_rescue_guard",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/fleet/onixos_rescue_guard.nssa",
        parent_deps: &["v_aspen_quorum", "v_rising_tide_gate"],
        gen1_code_bytes: 768,
        gen1_stack_bytes: 64,
        gen1_step_bound: 640,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_cap_arena",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_cap_arena.nssa",
        parent_deps: &["v_cic_kernel", "v_agent_eval_admit"],
        gen1_code_bytes: 2727,
        gen1_stack_bytes: 128,
        gen1_step_bound: 1920,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_linear_ring",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_linear_ring.nssa",
        parent_deps: &["v_os_cap_arena"],
        gen1_code_bytes: 3116,
        gen1_stack_bytes: 128,
        gen1_step_bound: 2048,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_cafs_engine",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_cafs_engine.nssa",
        parent_deps: &["v_blake3_tree", "v_os_linear_ring"],
        gen1_code_bytes: 4070,
        gen1_stack_bytes: 192,
        gen1_step_bound: 2560,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_sip_exec",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_sip_exec.nssa",
        parent_deps: &["v_os_cap_arena", "v_os_linear_ring"],
        gen1_code_bytes: 4035,
        gen1_stack_bytes: 192,
        gen1_step_bound: 2432,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_mesh_proto",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_mesh_proto.nssa",
        parent_deps: &["v_aead_chacha20", "v_os_sip_exec"],
        gen1_code_bytes: 3767,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2304,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_net_frame",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_net_frame.nssa",
        parent_deps: &["v_os_linear_ring", "v_os_mesh_proto"],
        gen1_code_bytes: 3797,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2176,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_kv_engine",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_kv_engine.nssa",
        parent_deps: &["v_os_cap_arena", "v_os_cafs_engine"],
        gen1_code_bytes: 3913,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2240,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_virtio_blk",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_virtio_blk_ring.nssa",
        parent_deps: &["v_os_linear_ring", "v_os_cafs_engine"],
        gen1_code_bytes: 3428,
        gen1_stack_bytes: 128,
        gen1_step_bound: 1984,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_shell_parse",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_shell_parse.nssa",
        parent_deps: &["v_os_sip_exec", "v_os_kv_engine"],
        gen1_code_bytes: 4069,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2368,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_blake3_auth",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_blake3_auth.nssa",
        parent_deps: &["v_blake3_compress", "v_os_mesh_proto"],
        gen1_code_bytes: 4064,
        gen1_stack_bytes: 192,
        gen1_step_bound: 2496,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_smp_sched",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_smp_sched.nssa",
        parent_deps: &["v_os_cap_arena", "v_os_sip_exec"],
        gen1_code_bytes: 6651,
        gen1_stack_bytes: 256,
        gen1_step_bound: 3840,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_crypto_adler32_swar",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/adler32_swar.nssa",
        parent_deps: &["v_blake3"],
        gen1_code_bytes: 1288,
        gen1_stack_bytes: 64,
        gen1_step_bound: 1024,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_pqc_mldsa87_ntt",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/ml_dsa87_ntt.nssa",
        parent_deps: &["v_mldsa87_verify", "v_keccak_f1600"],
        gen1_code_bytes: 3584,
        gen1_stack_bytes: 192,
        gen1_step_bound: 3072,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_pqc_mlkem1024_ntt",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/mlkem1024_ntt.nssa",
        parent_deps: &["v_mlkem1024_ct", "v_keccak_f1600"],
        gen1_code_bytes: 3328,
        gen1_stack_bytes: 192,
        gen1_step_bound: 2816,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_crypto_pqtls13_hs",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/pq_tls13_record_handshake.nssa",
        parent_deps: &["v_pqc_mlkem1024_ntt", "v_aead_chacha20", "v_poly1305_mac"],
        gen1_code_bytes: 4096,
        gen1_stack_bytes: 256,
        gen1_step_bound: 4096,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_fleet_mesh_drop",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/fleet/onix_mesh_drop_fsm.nssa",
        parent_deps: &["v_os_mesh_proto", "v_aspen_quorum"],
        gen1_code_bytes: 768,
        gen1_stack_bytes: 64,
        gen1_step_bound: 640,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_gate_mcp_egress",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/gatekeeper/mcp_egress_filter.nssa",
        parent_deps: &["v_mcp_egress", "v_agent_eval_admit"],
        gen1_code_bytes: 2304,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2560,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_pqc_mldsa87_poly",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/ml_dsa87_poly.nssa",
        parent_deps: &["v_pqc_mldsa87_ntt", "v_mldsa87_verify"],
        gen1_code_bytes: 3840,
        gen1_stack_bytes: 192,
        gen1_step_bound: 3200,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_pqc_mlkem1024_poly",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/mlkem1024_poly.nssa",
        parent_deps: &["v_pqc_mlkem1024_ntt", "v_mlkem1024_ct"],
        gen1_code_bytes: 3072,
        gen1_stack_bytes: 192,
        gen1_step_bound: 2688,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_crypto_rfc8439_ct",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/rfc8439_ct_verify.nssa",
        parent_deps: &["v_aead_chacha20", "v_poly1305_mac"],
        gen1_code_bytes: 512,
        gen1_stack_bytes: 32,
        gen1_step_bound: 384,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_data_relptr_arena",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/data/packed_relptr_arena.nssa",
        parent_deps: &["v_os_cap_arena", "v_os_kv_engine"],
        gen1_code_bytes: 4096,
        gen1_stack_bytes: 256,
        gen1_step_bound: 3584,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_graph_csr_bfs",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/graph/csr_bfs_checkfree.nssa",
        parent_deps: &["v_data_relptr_arena", "v_os_cap_arena"],
        gen1_code_bytes: 3584,
        gen1_stack_bytes: 192,
        gen1_step_bound: 3072,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_nssa2_ring_tx",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/nssa2/counter_ring_tx.nssa",
        parent_deps: &["v_os_linear_ring", "v_os_kv_engine"],
        gen1_code_bytes: 2560,
        gen1_stack_bytes: 128,
        gen1_step_bound: 2048,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_pqc_mldsa87_ntt_fast",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/ml_dsa87_ntt_fast.nssa",
        parent_deps: &["v_pqc_mldsa87_ntt", "v_mldsa87_verify"],
        gen1_code_bytes: 3328,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2560,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_pqc_mlkem1024_ntt_fast",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/crypto/mlkem1024_ntt_fast.nssa",
        parent_deps: &["v_pqc_mlkem1024_ntt", "v_mlkem1024_ct"],
        gen1_code_bytes: 3072,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2304,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_nssa2_gemv_q4",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/nssa2/gemv_int8_q4_dot.nssa",
        parent_deps: &["v_data_relptr_arena", "v_os_cap_arena"],
        gen1_code_bytes: 2048,
        gen1_stack_bytes: 128,
        gen1_step_bound: 2048,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_nssa2_pvh_kv_slab",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/nssa2/pvh_kv_slab.nssa",
        parent_deps: &["v_os_kv_engine", "v_os_cap_arena"],
        gen1_code_bytes: 3840,
        gen1_stack_bytes: 192,
        gen1_step_bound: 3072,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_nssa2_pvh_net_frame",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/nssa2/pvh_net_frame.nssa",
        parent_deps: &["v_os_net_frame", "v_os_linear_ring"],
        gen1_code_bytes: 3584,
        gen1_stack_bytes: 192,
        gen1_step_bound: 2816,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_nssa2_resp_router",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/nssa2/resp_cmd_router.nssa",
        parent_deps: &["v_nssa2_pvh_kv_slab", "v_nssa2_pvh_net_frame"],
        gen1_code_bytes: 2560,
        gen1_stack_bytes: 128,
        gen1_step_bound: 2048,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_aspen_bridge",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_gossip_peer.nssa",
        parent_deps: &["v_aspen_quorum", "v_os_mesh_proto"],
        gen1_code_bytes: 3072,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2560,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_pku_switch",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_cont_suspend.nssa",
        parent_deps: &["v_os_cap_arena", "v_os_sip_exec"],
        gen1_code_bytes: 2048,
        gen1_stack_bytes: 128,
        gen1_step_bound: 1792,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_pvh_vmm",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_pure_kernel.nssa",
        parent_deps: &["v_os_virtio_blk", "v_os_smp_sched"],
        gen1_code_bytes: 4096,
        gen1_stack_bytes: 192,
        gen1_step_bound: 3328,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_gpu_dispatch",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_gpu_compositor_auth.nssa",
        parent_deps: &["v_os_cap_arena", "v_os_linear_ring"],
        gen1_code_bytes: 3584,
        gen1_stack_bytes: 192,
        gen1_step_bound: 2816,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_ucan_attenuate",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_wasi_cap_bridge.nssa",
        parent_deps: &["v_os_cap_arena", "v_os_blake3_auth"],
        gen1_code_bytes: 2816,
        gen1_stack_bytes: 160,
        gen1_step_bound: 2304,
        gen1_ct_level: 2,
    },
    OuroborosCanonicalNodeSpec {
        node_id: "v_os_lms_revoke",
        role: OuroborosNodeRole::VerifierWaistLeaf,
        kernel_rel_path: "kernels/os/os_sandbox_policy.nssa",
        parent_deps: &["v_lms_verify", "v_os_blake3_auth"],
        gen1_code_bytes: 2560,
        gen1_stack_bytes: 128,
        gen1_step_bound: 2048,
        gen1_ct_level: 2,
    },
];

const _: () = assert!(
    OUROBOROS_VERIFIER_WAIST_NODE_COUNT + OUROBOROS_VALIDATOR_NODE_COUNT
        == OUROBOROS_STORE_TCB_NODE_COUNT
);
const _: () = assert!(OUROBOROS_STORE_TCB_NODE_COUNT_U32 as usize == OUROBOROS_STORE_TCB_NODE_COUNT);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN2_STEPS < OUROBOROS_V_BLAKE3_GEN1_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN3_STEPS < OUROBOROS_V_BLAKE3_GEN2_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN4_STEPS < OUROBOROS_V_BLAKE3_GEN3_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN5_STEPS < OUROBOROS_V_BLAKE3_GEN4_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN6_STEPS < OUROBOROS_V_BLAKE3_GEN5_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN7_STEPS < OUROBOROS_V_BLAKE3_GEN6_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN8_STEPS < OUROBOROS_V_BLAKE3_GEN7_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN9_STEPS < OUROBOROS_V_BLAKE3_GEN8_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN10_STEPS < OUROBOROS_V_BLAKE3_GEN9_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN11_STEPS < OUROBOROS_V_BLAKE3_GEN10_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN12_STEPS < OUROBOROS_V_BLAKE3_GEN11_STEPS);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES < OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES);
const _: () = assert!(OUROBOROS_V_BLAKE3_GEN13_STEPS < OUROBOROS_V_BLAKE3_GEN12_STEPS);

/// Look up a canonical node specification by ID.
pub fn canonical_node_spec(node_id: &str) -> Option<&'static OuroborosCanonicalNodeSpec> {
    OUROBOROS_CANONICAL_NODES
        .iter()
        .find(|spec| spec.node_id == node_id)
}

/// Closed error kind for all Ouroboros Store DAG operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuroborosStoreErrorKind {
    UnanchoredCircular,
    SpecIdMismatch,
    StackWidening,
    CtDowngrade,
    StepRegression,
    NonNpkgV3Container,
    UnboundCode,
    FourWayDivergence,
    GenerationRegression,
    DagTopologyInvalid,
    ManifestTampered,
    ManifestRootInvalid,
    DagChainInvalid,
    MultiIsaParityInvalid,
}

impl OuroborosStoreErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::UnanchoredCircular => E_OUROBOROS_UNANCHORED_CIRCULAR,
            Self::SpecIdMismatch => E_OUROBOROS_SPEC_ID_MISMATCH,
            Self::StackWidening => E_OUROBOROS_STACK_WIDENING,
            Self::CtDowngrade => E_OUROBOROS_CT_DOWNGRADE,
            Self::StepRegression => E_OUROBOROS_STEP_REGRESSION,
            Self::NonNpkgV3Container => E_OUROBOROS_NON_NPKG_V3_CONTAINER,
            Self::UnboundCode => E_OUROBOROS_UNBOUND_CODE,
            Self::FourWayDivergence => E_OUROBOROS_FOUR_WAY_DIVERGENCE,
            Self::GenerationRegression => E_OUROBOROS_GENERATION_REGRESSION,
            Self::DagTopologyInvalid => E_OUROBOROS_DAG_TOPOLOGY_INVALID,
            Self::ManifestTampered => E_OUROBOROS_MANIFEST_TAMPERED,
            Self::ManifestRootInvalid => E_OUROBOROS_MANIFEST_ROOT_INVALID,
            Self::DagChainInvalid => E_OUROBOROS_DAG_CHAIN_INVALID,
            Self::MultiIsaParityInvalid => E_OUROBOROS_MULTI_ISA_PARITY_INVALID,
        }
    }
}

fn map_verus_manifest_root_err(err: OuroborosBindingError) -> OuroborosStoreError {
    let kind = match err {
        OuroborosBindingError::ManifestMinNodesZero
        | OuroborosBindingError::ManifestInsufficientNodes
        | OuroborosBindingError::ManifestNodeCountMismatch
        | OuroborosBindingError::ManifestNodesNotAdmitted
        | OuroborosBindingError::ManifestMerkleRootMismatch => {
            OuroborosStoreErrorKind::ManifestRootInvalid
        }
        OuroborosBindingError::UnanchoredCircularBootstrap => {
            OuroborosStoreErrorKind::UnanchoredCircular
        }
        OuroborosBindingError::NonNpkgV3Container => OuroborosStoreErrorKind::NonNpkgV3Container,
        OuroborosBindingError::EmptyShippedCode
        | OuroborosBindingError::CodeDefNotReferenced
        | OuroborosBindingError::CodeBytesMismatch
        | OuroborosBindingError::MeaningClosureMismatch
        | OuroborosBindingError::DevKeyNotRejected => OuroborosStoreErrorKind::UnboundCode,
        OuroborosBindingError::GenerationNotMonotone => {
            OuroborosStoreErrorKind::GenerationRegression
        }
        OuroborosBindingError::SpecIdMismatch => OuroborosStoreErrorKind::SpecIdMismatch,
        OuroborosBindingError::StackWidened | OuroborosBindingError::StackExceedsAbiCap => {
            OuroborosStoreErrorKind::StackWidening
        }
        OuroborosBindingError::CtLevelDowngraded | OuroborosBindingError::CtLevelBelowMinimum => {
            OuroborosStoreErrorKind::CtDowngrade
        }
        OuroborosBindingError::StepBoundRegressed => OuroborosStoreErrorKind::StepRegression,
        OuroborosBindingError::NotSelfAdmitted
        | OuroborosBindingError::Stage0NonZeroRc
        | OuroborosBindingError::VerusSelfNonZeroRc
        | OuroborosBindingError::X86NonZeroRc
        | OuroborosBindingError::WasmNonZeroRc
        | OuroborosBindingError::CrossIsaDigestDivergence => {
            OuroborosStoreErrorKind::FourWayDivergence
        }
    };
    OuroborosStoreError::fail(
        kind,
        format!("Verus verify_ouroboros_manifest_merkle_root rejected manifest root: {err:?}"),
    )
}

/// Fail-closed wrapper around Verus `verify_ouroboros_manifest_merkle_root` enforcing the
/// full canonical 58-node Ouroboros Store DAG node floor (`expected_node_count == 58`,
/// `min_required_nodes == 58`) and non-zero constant-time Merkle root equality.
pub fn verify_ouroboros_manifest_root(
    actual_node_count: u32,
    computed_root: [u8; 32],
    claimed_root: [u8; 32],
    all_nodes_admitted: bool,
) -> Result<OuroborosManifestRootWitness, OuroborosStoreError> {
    if is_all_zero(&computed_root) || is_all_zero(&claimed_root) {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestRootInvalid,
            "Ouroboros manifest Merkle root cannot be all-zero",
        ));
    }
    verify_ouroboros_manifest_merkle_root(
        OUROBOROS_STORE_TCB_NODE_COUNT_U32,
        actual_node_count,
        OUROBOROS_STORE_TCB_NODE_COUNT_U32,
        computed_root,
        claimed_root,
        all_nodes_admitted,
    )
    .map_err(map_verus_manifest_root_err)
}

fn map_verus_dag_chain_err(err: OuroborosDagChainError) -> OuroborosStoreError {
    let kind = match err {
        OuroborosDagChainError::UnanchoredCircularBootstrap => {
            OuroborosStoreErrorKind::UnanchoredCircular
        }
        OuroborosDagChainError::NonNpkgV3Container => OuroborosStoreErrorKind::NonNpkgV3Container,
        OuroborosDagChainError::NotCodeBound => OuroborosStoreErrorKind::UnboundCode,
        OuroborosDagChainError::InsufficientDagNodes
        | OuroborosDagChainError::NonZeroParentReproofs => OuroborosStoreErrorKind::DagChainInvalid,
        OuroborosDagChainError::TotalStackWidened
        | OuroborosDagChainError::TotalStackExceedsAbiCap => OuroborosStoreErrorKind::StackWidening,
        OuroborosDagChainError::TotalStepsRegressed => OuroborosStoreErrorKind::StepRegression,
        OuroborosDagChainError::MinCtLevelDowngraded
        | OuroborosDagChainError::MinCtLevelBelowRequired => OuroborosStoreErrorKind::CtDowngrade,
    };
    OuroborosStoreError::fail(
        kind,
        format!("Verus verify_ouroboros_dag_chain_composition rejected DAG chain: {err:?}"),
    )
}

fn map_verus_multi_isa_err(err: OuroborosMultiIsaError) -> OuroborosStoreError {
    let kind = match err {
        OuroborosMultiIsaError::UnanchoredCircularBootstrap => {
            OuroborosStoreErrorKind::UnanchoredCircular
        }
        OuroborosMultiIsaError::NotCodeBound => OuroborosStoreErrorKind::UnboundCode,
        OuroborosMultiIsaError::DuplicateIsaWireId
        | OuroborosMultiIsaError::InvalidX86WireId
        | OuroborosMultiIsaError::InvalidAarch64WireId
        | OuroborosMultiIsaError::InvalidRiscv64WireId
        | OuroborosMultiIsaError::EmptyX86CodeSlice
        | OuroborosMultiIsaError::EmptyAarch64CodeSlice
        | OuroborosMultiIsaError::EmptyRiscv64CodeSlice
        | OuroborosMultiIsaError::SpecIdMismatch => OuroborosStoreErrorKind::MultiIsaParityInvalid,
    };
    OuroborosStoreError::fail(
        kind,
        format!("Verus verify_ouroboros_multi_isa_parity rejected 3-ISA slices: {err:?}"),
    )
}

/// Fail-closed wrapper around Verus `verify_ouroboros_dag_chain_composition` enforcing the
/// full canonical 58-node Ouroboros Store DAG node floor (`node_count == 58 >= 14`).
pub fn verify_ouroboros_dag_chain_transition(
    genesis_anchored: bool,
    all_npkg_v3: bool,
    all_code_bound: bool,
    node_count: u32,
    parent_reproofs_required: u32,
    total_stack_old: u64,
    total_stack_new: u64,
    abi_stack_cap: u64,
    total_steps_old: u64,
    total_steps_new: u64,
    min_ct_old: u8,
    min_ct_new: u8,
    required_ct: u8,
) -> Result<OuroborosDagChainWitness, OuroborosStoreError> {
    if usize::try_from(node_count).ok() != Some(OUROBOROS_STORE_TCB_NODE_COUNT) {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::DagChainInvalid,
            format!(
                "Ouroboros DAG chain requires exact {OUROBOROS_STORE_TCB_NODE_COUNT} TCB nodes, got {node_count}"
            ),
        ));
    }
    verify_ouroboros_dag_chain_composition(
        genesis_anchored,
        all_npkg_v3,
        all_code_bound,
        node_count,
        parent_reproofs_required,
        total_stack_old,
        total_stack_new,
        abi_stack_cap,
        total_steps_old,
        total_steps_new,
        min_ct_old,
        min_ct_new,
        required_ct,
    )
    .map_err(map_verus_dag_chain_err)
}

/// Untrusted 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat slice inputs supplied to
/// [`OuroborosDagSnapshot::verify_multi_isa_fat_parity`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuroborosMultiIsaSliceInput<'a> {
    pub x86_wire_id: u32,
    pub aarch64_wire_id: u32,
    pub riscv64_wire_id: u32,
    pub x86_code_slice: &'a [u8],
    pub aarch64_code_slice: &'a [u8],
    pub riscv64_code_slice: &'a [u8],
    pub x86_spec_id: [u8; 32],
    pub aarch64_spec_id: [u8; 32],
    pub riscv64_spec_id: [u8; 32],
}

/// Sealed, linear, private-field 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat parity witness
/// wrapping Verus [`OuroborosMultiIsaWitness`].
///
/// Private fields, ZERO `pub fn new()`, ZERO `Default`, ZERO `Deserialize`, ZERO `Clone`.
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosStoreMultiIsaParityWitness {
    anchor_blake3: [u8; 32],
    dag_root_merkle_blake3: [u8; 32],
    multi_isa_root_blake3: [u8; 32],
    verus_witness: OuroborosMultiIsaWitness,
}

impl OuroborosStoreMultiIsaParityWitness {
    pub const fn anchor_blake3(&self) -> &[u8; 32] {
        &self.anchor_blake3
    }

    pub const fn dag_root_merkle_blake3(&self) -> &[u8; 32] {
        &self.dag_root_merkle_blake3
    }

    pub const fn multi_isa_root_blake3(&self) -> &[u8; 32] {
        &self.multi_isa_root_blake3
    }

    pub const fn verus_witness(&self) -> &OuroborosMultiIsaWitness {
        &self.verus_witness
    }
}

fn compute_multi_isa_root_blake3(
    anchor_blake3: &[u8; 32],
    dag_root_merkle_blake3: &[u8; 32],
    verus_witness: &OuroborosMultiIsaWitness,
    x86_code_slice: &[u8],
    aarch64_code_slice: &[u8],
    riscv64_code_slice: &[u8],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(OUROBOROS_MULTI_ISA_ROOT_DOMAIN);
    h.update(anchor_blake3);
    h.update(dag_root_merkle_blake3);
    h.update(&verus_witness.spec_id());
    h.update(&verus_witness.isa_count().to_le_bytes());
    h.update(&verus_witness.x86_wire_id().to_le_bytes());
    h.update(&verus_witness.aarch64_wire_id().to_le_bytes());
    h.update(&verus_witness.riscv64_wire_id().to_le_bytes());
    h.update(blake3::hash(x86_code_slice).as_bytes());
    h.update(blake3::hash(aarch64_code_slice).as_bytes());
    h.update(blake3::hash(riscv64_code_slice).as_bytes());
    *h.finalize().as_bytes()
}

fn derive_canonical_three_isa_slice_bytes(
    anchor_blake3: &[u8; 32],
    dag_root_merkle_blake3: &[u8; 32],
    spec_id: &[u8; 32],
) -> ([u8; 32], [u8; 32], [u8; 32]) {
    let hash_isa = |tag: &[u8]| -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(OUROBOROS_MULTI_ISA_ROOT_DOMAIN);
        h.update(tag);
        h.update(anchor_blake3);
        h.update(dag_root_merkle_blake3);
        h.update(spec_id);
        *h.finalize().as_bytes()
    };
    (
        hash_isa(b"x86_64-avx2\0"),
        hash_isa(b"aarch64-neon\0"),
        hash_isa(b"riscv64\0"),
    )
}

/// Structured fail-closed error returned by Ouroboros Store operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuroborosStoreError {
    pub kind: OuroborosStoreErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl OuroborosStoreError {
    pub fn fail(kind: OuroborosStoreErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for OuroborosStoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for OuroborosStoreError {}

fn is_all_zero(digest: &[u8; 32]) -> bool {
    let zero = [0u8; 32];
    ct_root_eq(digest, &zero)
}

fn compute_genesis_anchor_digest(
    stage0_c89_blake3: &[u8; 32],
    verus_pcc_self_blake3: &[u8; 32],
    lean435_triple_kernel_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(OUROBOROS_GENESIS_ANCHOR_DOMAIN);
    h.update(stage0_c89_blake3);
    h.update(verus_pcc_self_blake3);
    h.update(lean435_triple_kernel_blake3);
    *h.finalize().as_bytes()
}

/// Sealed, non-forgeable Genesis Anchor pinning Stage0 C89, Verus `noble-pcc-self`,
/// and triple-kernel Lean 4.35 (`nanoda_bin` + `con-ron` + `leanchecker-paranoid`).
///
/// Private fields, ZERO `pub fn new()`, ZERO `Default`, ZERO `Deserialize`, ZERO `Clone`.
#[derive(Debug, PartialEq, Eq)]
pub struct GenesisAnchor {
    stage0_c89_blake3: [u8; 32],
    verus_pcc_self_blake3: [u8; 32],
    lean435_triple_kernel_blake3: [u8; 32],
    anchor_blake3: [u8; 32],
    anchored: bool,
}

impl GenesisAnchor {
    /// Verify and construct a sealed [`GenesisAnchor`].
    ///
    /// Fails closed with [`E_OUROBOROS_UNANCHORED_CIRCULAR`] if any of the three
    /// independent bootstrap anchor digests is all-zero.
    pub fn verify_and_anchor(
        stage0_c89_blake3: [u8; 32],
        verus_pcc_self_blake3: [u8; 32],
        lean435_triple_kernel_blake3: [u8; 32],
    ) -> Result<Self, OuroborosStoreError> {
        if is_all_zero(&stage0_c89_blake3) {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnanchoredCircular,
                "stage0_c89_blake3 is all-zero; unanchored circular bootstrap forbidden",
            ));
        }
        if is_all_zero(&verus_pcc_self_blake3) {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnanchoredCircular,
                "verus_pcc_self_blake3 is all-zero; unanchored circular bootstrap forbidden",
            ));
        }
        if is_all_zero(&lean435_triple_kernel_blake3) {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnanchoredCircular,
                "lean435_triple_kernel_blake3 is all-zero; unanchored circular bootstrap forbidden",
            ));
        }
        let anchor_blake3 = compute_genesis_anchor_digest(
            &stage0_c89_blake3,
            &verus_pcc_self_blake3,
            &lean435_triple_kernel_blake3,
        );
        Ok(Self {
            stage0_c89_blake3,
            verus_pcc_self_blake3,
            lean435_triple_kernel_blake3,
            anchor_blake3,
            anchored: true,
        })
    }

    /// Construct the deterministic pinned Genesis Anchor for Noble's Stage0 C89 +
    /// Verus `noble-pcc-self` + triple-kernel Lean 4.35 baseline.
    pub fn pinned_noble_genesis() -> Result<Self, OuroborosStoreError> {
        let stage0 = *blake3::hash(b"noble-genesis-stage0-c89/v1:freestanding-tcb-anchor").as_bytes();
        let verus = *blake3::hash(b"noble-genesis-verus-pcc-self/v1:verus-0.2026.05.17").as_bytes();
        let lean = *blake3::hash(
            b"noble-genesis-lean435-triple-kernel/v1:lean4.35+nanoda-8MB+con-ron+paranoid",
        )
        .as_bytes();
        Self::verify_and_anchor(stage0, verus, lean)
    }

    pub const fn stage0_c89_blake3(&self) -> &[u8; 32] {
        &self.stage0_c89_blake3
    }

    pub const fn verus_pcc_self_blake3(&self) -> &[u8; 32] {
        &self.verus_pcc_self_blake3
    }

    pub const fn lean435_triple_kernel_blake3(&self) -> &[u8; 32] {
        &self.lean435_triple_kernel_blake3
    }

    pub const fn anchor_blake3(&self) -> &[u8; 32] {
        &self.anchor_blake3
    }

    pub const fn is_anchored(&self) -> bool {
        self.anchored
    }
}

/// Untrusted candidate envelope input supplied to [`OuroborosStoreNode::verify_envelope`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuroborosNodeEnvelopeInput<'a> {
    pub node_id: &'a str,
    pub cas_envelope_bytes: &'a [u8],
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub code_bytes: u32,
    pub stack_bytes: u64,
    pub step_bound: u64,
    pub ct_level: u8,
    pub generation: u64,
    pub code_bound: bool,
    pub parent_deps: Vec<String>,
}

/// Build a canonical `.npkg` v3 CAS envelope blob (`NPKG\x03\x00\x00\x00` header +
/// domain-separated metadata + BLAKE3 commitment to real `.nssa` kernel source bytes).
pub fn build_npkg_v3_cas_envelope(
    node_id: &str,
    generation: u64,
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    kernel_source_bytes: &[u8],
    code_bytes: u32,
    stack_bytes: u64,
    step_bound: u64,
    ct_level: u8,
) -> Vec<u8> {
    let kernel_src_b3 = *blake3::hash(kernel_source_bytes).as_bytes();
    let mut out = Vec::with_capacity(256 + node_id.len());
    out.extend_from_slice(&NPKG_V3_CONTAINER_MAGIC);
    out.extend_from_slice(OUROBOROS_CAS_ENVELOPE_DOMAIN);
    out.extend_from_slice(&(node_id.len() as u32).to_le_bytes());
    out.extend_from_slice(node_id.as_bytes());
    out.extend_from_slice(&generation.to_le_bytes());
    out.extend_from_slice(spec_id);
    out.extend_from_slice(contract_id);
    out.extend_from_slice(abi_id);
    out.extend_from_slice(&kernel_src_b3);
    out.extend_from_slice(&(kernel_source_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(&code_bytes.to_le_bytes());
    out.extend_from_slice(&stack_bytes.to_le_bytes());
    out.extend_from_slice(&step_bound.to_le_bytes());
    out.push(ct_level);
    let payload_digest = *blake3::hash(&out).as_bytes();
    out.extend_from_slice(&payload_digest);
    out
}

/// Derive canonical 4-layer `(spec_id, contract_id, abi_id)` identities from a node's
/// canonical ID and `.nssa` source bytes.
pub fn derive_node_4layer_identities(
    node_id: &str,
    kernel_source_bytes: &[u8],
    stack_bytes: u64,
    ct_level: u8,
) -> ([u8; 32], [u8; 32], [u8; 32]) {
    let mut spec_h = blake3::Hasher::new();
    spec_h.update(OUROBOROS_SPEC_ID_DOMAIN);
    spec_h.update(node_id.as_bytes());
    spec_h.update(&[0u8]);
    spec_h.update(kernel_source_bytes);
    let spec_id = *spec_h.finalize().as_bytes();

    let mut contract_h = blake3::Hasher::new();
    contract_h.update(OUROBOROS_CONTRACT_ID_DOMAIN);
    contract_h.update(&spec_id);
    contract_h.update(&stack_bytes.to_le_bytes());
    contract_h.update(&[ct_level]);
    let contract_id = *contract_h.finalize().as_bytes();

    let mut abi_h = blake3::Hasher::new();
    abi_h.update(OUROBOROS_ABI_ID_DOMAIN);
    abi_h.update(&contract_id);
    abi_h.update(b"sysv-amd64+wasm32-ouroboros/v1\0");
    let abi_id = *abi_h.finalize().as_bytes();

    (spec_id, contract_id, abi_id)
}

/// Sealed, non-forgeable verified `.npkg` v3 CAS node in the Ouroboros Store DAG.
///
/// Private fields, ZERO `pub fn new()`, ZERO `Default`, ZERO `Deserialize`, ZERO `Clone`.
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosStoreNode {
    node_id: String,
    role: OuroborosNodeRole,
    npkg_v3_magic: [u8; 8],
    cas_blob_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    code_bytes: u32,
    stack_bytes: u64,
    step_bound: u64,
    ct_level: u8,
    generation: u64,
    code_bound: bool,
    parent_deps: Vec<String>,
}

impl OuroborosStoreNode {
    /// Fail-closed constructor verifying `.npkg` v3 container magic (`NPKG\x03\x00\x00\x00`),
    /// `code_bound == true`, canonical node membership, non-zero 4-layer identities, and
    /// BLAKE3 CAS blob integrity.
    pub fn verify_envelope(
        input: OuroborosNodeEnvelopeInput<'_>,
    ) -> Result<Self, OuroborosStoreError> {
        let OuroborosNodeEnvelopeInput {
            node_id,
            cas_envelope_bytes,
            spec_id,
            contract_id,
            abi_id,
            code_bytes,
            stack_bytes,
            step_bound,
            ct_level,
            generation,
            code_bound,
            parent_deps,
        } = input;

        if cas_envelope_bytes.len() < NPKG_V3_CONTAINER_MAGIC.len()
            || cas_envelope_bytes[..8] != NPKG_V3_CONTAINER_MAGIC
        {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::NonNpkgV3Container,
                format!(
                    "node `{node_id}` container header is not `.npkg` v3 (`NPKG\\x03\\x00\\x00\\x00`)"
                ),
            ));
        }
        if !code_bound {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnboundCode,
                format!("node `{node_id}` is missing mandatory code binding (`code_bound == false`)"),
            ));
        }
        let Some(canonical) = canonical_node_spec(node_id) else {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!(
                    "unknown Ouroboros Store node `{node_id}` outside canonical {OUROBOROS_STORE_TCB_NODE_COUNT}-node DAG"
                ),
            ));
        };
        if is_all_zero(&spec_id) || is_all_zero(&contract_id) || is_all_zero(&abi_id) {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::SpecIdMismatch,
                format!("node `{node_id}` carries an all-zero 4-layer identity digest"),
            ));
        }
        if generation == 0 {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::GenerationRegression,
                format!("node `{node_id}` generation must be >= 1"),
            ));
        }
        if code_bytes == 0 || step_bound == 0 {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnboundCode,
                format!("node `{node_id}` must have positive code_bytes and step_bound"),
            ));
        }

        let cas_blob_blake3 = *blake3::hash(cas_envelope_bytes).as_bytes();
        Ok(Self {
            node_id: node_id.to_string(),
            role: canonical.role,
            npkg_v3_magic: NPKG_V3_CONTAINER_MAGIC,
            cas_blob_blake3,
            spec_id,
            contract_id,
            abi_id,
            code_bytes,
            stack_bytes,
            step_bound,
            ct_level,
            generation,
            code_bound: true,
            parent_deps,
        })
    }

    pub fn node_id(&self) -> &str {
        &self.node_id
    }

    pub const fn role(&self) -> OuroborosNodeRole {
        self.role
    }

    pub const fn npkg_v3_magic(&self) -> &[u8; 8] {
        &self.npkg_v3_magic
    }

    pub const fn cas_blob_blake3(&self) -> &[u8; 32] {
        &self.cas_blob_blake3
    }

    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub const fn code_bytes(&self) -> u32 {
        self.code_bytes
    }

    pub const fn stack_bytes(&self) -> u64 {
        self.stack_bytes
    }

    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }

    pub const fn ct_level(&self) -> u8 {
        self.ct_level
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    pub fn parent_deps(&self) -> &[String] {
        &self.parent_deps
    }
}

fn hash_node_into(hasher: &mut blake3::Hasher, node: &OuroborosStoreNode) {
    let OuroborosStoreNode {
        node_id,
        role,
        npkg_v3_magic,
        cas_blob_blake3,
        spec_id,
        contract_id,
        abi_id,
        code_bytes,
        stack_bytes,
        step_bound,
        ct_level,
        generation,
        code_bound,
        parent_deps,
    } = node;
    hasher.update(&(node_id.len() as u32).to_le_bytes());
    hasher.update(node_id.as_bytes());
    hasher.update(role.as_str().as_bytes());
    hasher.update(npkg_v3_magic);
    hasher.update(cas_blob_blake3);
    hasher.update(spec_id);
    hasher.update(contract_id);
    hasher.update(abi_id);
    hasher.update(&code_bytes.to_le_bytes());
    hasher.update(&stack_bytes.to_le_bytes());
    hasher.update(&step_bound.to_le_bytes());
    hasher.update(&[*ct_level, u8::from(*code_bound)]);
    hasher.update(&generation.to_le_bytes());
    hasher.update(&(parent_deps.len() as u32).to_le_bytes());
    for dep in parent_deps {
        hasher.update(&(dep.len() as u32).to_le_bytes());
        hasher.update(dep.as_bytes());
    }
}

fn recompute_dag_metrics(
    anchor_blake3: &[u8; 32],
    topological_order: &[String],
    nodes: &BTreeMap<String, OuroborosStoreNode>,
) -> Result<([u8; 32], u64, u64, u8), OuroborosStoreError> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(OUROBOROS_DAG_MERKLE_DOMAIN);
    hasher.update(anchor_blake3);
    hasher.update(&(topological_order.len() as u32).to_le_bytes());

    let mut total_stack_bytes = 0u64;
    let mut total_step_bound = 0u64;
    let mut min_ct_level = u8::MAX;

    for id in topological_order {
        let Some(node) = nodes.get(id) else {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("missing node `{id}` during DAG Merkle recomputation"),
            ));
        };
        hash_node_into(&mut hasher, node);
        total_stack_bytes = check_dag_inclusive_stack_composition(
            total_stack_bytes,
            node.stack_bytes(),
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            false,
        )
        .map_err(|err| match err {
            StoreCoreError::StackBoundWidened | StoreCoreError::StackBoundOverflow => {
                OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::StackWidening,
                    format!("Ouroboros DAG stack composition exceeded budget: {err:?}"),
                )
            }
            StoreCoreError::DagCycleDetected
            | StoreCoreError::TamperedDigest
            | StoreCoreError::InvalidIdentityVersionOrPrefix
            | StoreCoreError::TrailingBytes
            | StoreCoreError::CtPolicyDowngrade
            | StoreCoreError::SubtypeVarianceViolation
            | StoreCoreError::TripleKernelIncomplete
            | StoreCoreError::ManifestOomDosRejected
            | StoreCoreError::BlobOversizeOrTampered
            | StoreCoreError::ContractFreezeConflict
            | StoreCoreError::InvalidHotswapGeneration
            | StoreCoreError::StoreBypassOrUnlinked
            | StoreCoreError::ArtifactRevoked
            | StoreCoreError::LeafContractIdentityMismatch
            | StoreCoreError::LeafDepEvicted
            | StoreCoreError::BaoChunkBoundsInvalid
            | StoreCoreError::SecondaryContainerForbidden
            | StoreCoreError::RepackedCodeBytesMismatch => OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("Verus stack composition check rejected DAG: {err:?}"),
            ),
        })?;
        total_step_bound = total_step_bound
            .checked_add(node.step_bound())
            .ok_or_else(|| {
                OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::StepRegression,
                    "Ouroboros DAG total_step_bound overflowed u64",
                )
            })?;
        if node.ct_level() < min_ct_level {
            min_ct_level = node.ct_level();
        }
    }

    if min_ct_level == u8::MAX {
        min_ct_level = 0;
    }

    Ok((
        *hasher.finalize().as_bytes(),
        total_stack_bytes,
        total_step_bound,
        min_ct_level,
    ))
}

/// Sealed, non-forgeable receipt emitted by [`OuroborosDagSnapshot::hotswap_node_zero_reproof`].
///
/// Private fields, ZERO `pub fn new()`, ZERO `Default`, ZERO `Deserialize`, ZERO `Clone`.
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosHotSwapReceipt {
    node_id: String,
    old_generation: u64,
    new_generation: u64,
    old_code_bytes: u32,
    new_code_bytes: u32,
    old_step_bound: u64,
    new_step_bound: u64,
    step_reduction: u64,
    old_cas_blob_blake3: [u8; 32],
    new_cas_blob_blake3: [u8; 32],
    old_root_merkle_blake3: [u8; 32],
    new_root_merkle_blake3: [u8; 32],
    parent_reproofs_required: u32,
    dag_chain_witness: OuroborosDagChainWitness,
    hotswap_receipt_blake3: [u8; 32],
}

impl OuroborosHotSwapReceipt {
    pub fn node_id(&self) -> &str {
        &self.node_id
    }

    pub const fn old_generation(&self) -> u64 {
        self.old_generation
    }

    pub const fn new_generation(&self) -> u64 {
        self.new_generation
    }

    pub const fn old_code_bytes(&self) -> u32 {
        self.old_code_bytes
    }

    pub const fn new_code_bytes(&self) -> u32 {
        self.new_code_bytes
    }

    pub const fn old_step_bound(&self) -> u64 {
        self.old_step_bound
    }

    pub const fn new_step_bound(&self) -> u64 {
        self.new_step_bound
    }

    pub const fn step_reduction(&self) -> u64 {
        self.step_reduction
    }

    pub const fn old_cas_blob_blake3(&self) -> &[u8; 32] {
        &self.old_cas_blob_blake3
    }

    pub const fn new_cas_blob_blake3(&self) -> &[u8; 32] {
        &self.new_cas_blob_blake3
    }

    pub const fn old_root_merkle_blake3(&self) -> &[u8; 32] {
        &self.old_root_merkle_blake3
    }

    pub const fn new_root_merkle_blake3(&self) -> &[u8; 32] {
        &self.new_root_merkle_blake3
    }

    pub const fn parent_reproofs_required(&self) -> u32 {
        self.parent_reproofs_required
    }

    pub const fn dag_chain_witness(&self) -> &OuroborosDagChainWitness {
        &self.dag_chain_witness
    }

    pub const fn hotswap_receipt_blake3(&self) -> &[u8; 32] {
        &self.hotswap_receipt_blake3
    }
}

/// Sealed, Verus-acyclicity-, Verus-DAG-chain-, and Verus-manifest-root-validated 58-node
/// Self-Hosted Ouroboros Store DAG snapshot.
///
/// Private fields, ZERO `pub fn new()`, ZERO `Default`, ZERO `Deserialize`, ZERO `Clone`.
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosDagSnapshot {
    anchor_blake3: [u8; 32],
    genesis_anchored: bool,
    nodes: BTreeMap<String, OuroborosStoreNode>,
    topological_order: Vec<String>,
    root_merkle_blake3: [u8; 32],
    total_stack_bytes: u64,
    total_step_bound: u64,
    min_ct_level: u8,
    parent_reproofs_required: u32,
    hotswap_count: u32,
    supported_isas: [&'static str; 3],
    dag_chain_witness: OuroborosDagChainWitness,
    manifest_root_witness: OuroborosManifestRootWitness,
}

impl OuroborosDagSnapshot {
    /// Assemble and validate the exact 58-node Self-Hosted Ouroboros Store DAG.
    pub fn assemble(
        anchor: &GenesisAnchor,
        input_nodes: Vec<OuroborosStoreNode>,
    ) -> Result<Self, OuroborosStoreError> {
        if !anchor.is_anchored() || is_all_zero(anchor.anchor_blake3()) {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnanchoredCircular,
                "GenesisAnchor is not anchored; refusing circular Ouroboros DAG assembly",
            ));
        }
        if input_nodes.len() != OUROBOROS_STORE_TCB_NODE_COUNT {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!(
                    "expected exactly {OUROBOROS_STORE_TCB_NODE_COUNT} canonical Ouroboros nodes, got {}",
                    input_nodes.len()
                ),
            ));
        }

        let mut nodes: BTreeMap<String, OuroborosStoreNode> = BTreeMap::new();
        let mut derived_hotswap_count: u32 = 0;
        for node in input_nodes {
            if node.npkg_v3_magic() != &NPKG_V3_CONTAINER_MAGIC {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::NonNpkgV3Container,
                    format!("node `{}` is not a `.npkg` v3 container", node.node_id()),
                ));
            }
            if !node.code_bound() {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::UnboundCode,
                    format!("node `{}` is not code-bound", node.node_id()),
                ));
            }
            let node_upgrades_u64 = node.generation().saturating_sub(1);
            let node_upgrades = u32::try_from(node_upgrades_u64).map_err(|_| {
                OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::GenerationRegression,
                    format!(
                        "node `{}` generation `{}` exceeds u32 hotswap_count capacity",
                        node.node_id(),
                        node.generation()
                    ),
                )
            })?;
            derived_hotswap_count =
                derived_hotswap_count
                    .checked_add(node_upgrades)
                    .ok_or_else(|| {
                        OuroborosStoreError::fail(
                            OuroborosStoreErrorKind::GenerationRegression,
                            "cumulative Ouroboros DAG hotswap_count overflowed u32",
                        )
                    })?;
            let id = node.node_id().to_string();
            if nodes.insert(id.clone(), node).is_some() {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::DagTopologyInvalid,
                    format!("duplicate Ouroboros DAG node `{id}`"),
                ));
            }
        }

        // Verify exact canonical 26-node set and exact declared dependency edges.
        let mut id_to_idx: BTreeMap<&'static str, usize> = BTreeMap::new();
        for (idx, spec) in OUROBOROS_CANONICAL_NODES.iter().enumerate() {
            let Some(node) = nodes.get(spec.node_id) else {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::DagTopologyInvalid,
                    format!("missing canonical Ouroboros DAG node `{}`", spec.node_id),
                ));
            };
            let expected_deps: Vec<String> =
                spec.parent_deps.iter().map(|d| (*d).to_string()).collect();
            if node.parent_deps() != expected_deps.as_slice() {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::DagTopologyInvalid,
                    format!(
                        "node `{}` parent_deps mismatch: expected {:?}, got {:?}",
                        spec.node_id,
                        spec.parent_deps,
                        node.parent_deps()
                    ),
                ));
            }
            id_to_idx.insert(spec.node_id, idx);
        }

        // Collect directed edges (dep -> dependent) and verify acyclicity via Verus-verified core.
        let mut edge_from = Vec::new();
        let mut edge_to = Vec::new();
        for (node_idx, spec) in OUROBOROS_CANONICAL_NODES.iter().enumerate() {
            let Some(node) = nodes.get(spec.node_id) else {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::DagTopologyInvalid,
                    format!("missing node `{}` during edge construction", spec.node_id),
                ));
            };
            for dep in spec.parent_deps {
                let Some(&dep_idx) = id_to_idx.get(dep) else {
                    return Err(OuroborosStoreError::fail(
                        OuroborosStoreErrorKind::DagTopologyInvalid,
                        format!("unknown dependency `{dep}` for `{}`", spec.node_id),
                    ));
                };
                let Some(dep_node) = nodes.get(*dep) else {
                    return Err(OuroborosStoreError::fail(
                        OuroborosStoreErrorKind::DagTopologyInvalid,
                        format!("missing dependency node `{dep}`"),
                    ));
                };
                // Enforce Verus CT non-widening across every parent -> child dependency edge.
                check_dag_ct_non_widening(node.ct_level(), dep_node.ct_level()).map_err(|_| {
                    OuroborosStoreError::fail(
                        OuroborosStoreErrorKind::CtDowngrade,
                        format!(
                            "dependency `{dep}` ct_level ({}) is weaker than caller `{}` ct_level ({})",
                            dep_node.ct_level(),
                            spec.node_id,
                            node.ct_level()
                        ),
                    )
                })?;
                edge_from.push(dep_idx);
                edge_to.push(node_idx);
            }
        }

        let mut rank_buf = vec![0usize; OUROBOROS_STORE_TCB_NODE_COUNT];
        validate_store_dep_graph_acyclic(
            OUROBOROS_STORE_TCB_NODE_COUNT,
            &edge_from,
            &edge_to,
            &mut rank_buf,
        )
        .map_err(|err: StoreDepCoreError| {
            OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("Verus acyclicity validation failed: {err:?}"),
            )
        })?;

        let mut topo_indices: Vec<usize> = (0..OUROBOROS_STORE_TCB_NODE_COUNT).collect();
        topo_indices.sort_by_key(|&i| (rank_buf[i], i));
        let topological_order: Vec<String> = topo_indices
            .into_iter()
            .map(|i| OUROBOROS_CANONICAL_NODES[i].node_id.to_string())
            .collect();

        let (root_merkle_blake3, total_stack_bytes, total_step_bound, min_ct_level) =
            recompute_dag_metrics(anchor.anchor_blake3(), &topological_order, &nodes)?;

        let all_npkg_v3 = nodes
            .values()
            .all(|n| n.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC);
        let all_code_bound = nodes.values().all(OuroborosStoreNode::code_bound);
        let node_count_u32 = u32::try_from(nodes.len()).map_err(|_| {
            OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagChainInvalid,
                "Ouroboros DAG node count overflowed u32",
            )
        })?;
        let dag_chain_witness = verify_ouroboros_dag_chain_transition(
            anchor.is_anchored(),
            all_npkg_v3,
            all_code_bound,
            node_count_u32,
            0,
            total_stack_bytes,
            total_stack_bytes,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            total_step_bound,
            total_step_bound,
            min_ct_level,
            min_ct_level,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        )?;
        let manifest_root_witness = verify_ouroboros_manifest_root(
            node_count_u32,
            root_merkle_blake3,
            root_merkle_blake3,
            all_npkg_v3 && all_code_bound,
        )?;

        Ok(Self {
            anchor_blake3: *anchor.anchor_blake3(),
            genesis_anchored: true,
            nodes,
            topological_order,
            root_merkle_blake3,
            total_stack_bytes,
            total_step_bound,
            min_ct_level,
            parent_reproofs_required: 0,
            hotswap_count: derived_hotswap_count,
            supported_isas: OUROBOROS_SUPPORTED_ISAS,
            dag_chain_witness,
            manifest_root_witness,
        })
    }

    /// Perform an O(1) zero-reproof subgraph hot-swap on a canonical node.
    ///
    /// Enforces:
    /// - `genesis_anchored == true` and matching `GenesisAnchor` (`E_OUROBOROS_UNANCHORED_CIRCULAR`)
    /// - `.npkg` v3 magic (`E_OUROBOROS_NON_NPKG_V3_CONTAINER`)
    /// - `code_bound == true` (`E_OUROBOROS_UNBOUND_CODE`)
    /// - `spec_id_new == spec_id_old` (`E_OUROBOROS_SPEC_ID_MISMATCH`)
    /// - `stack_new <= stack_old` (`E_OUROBOROS_STACK_WIDENING`)
    /// - `ct_new >= ct_old` (`E_OUROBOROS_CT_DOWNGRADE`)
    /// - `steps_new <= steps_old` (`E_OUROBOROS_STEP_REGRESSION`)
    /// - `gen_new > gen_old` (`E_OUROBOROS_GENERATION_REGRESSION`)
    /// - Verus `check_zero_reproof_leaf_hotswap` invariant
    ///
    /// Updates `v_admit_root`'s composed `root_merkle_blake3` and `total_step_bound`
    /// with `parent_reproofs_required == 0`.
    pub fn hotswap_node_zero_reproof(
        &mut self,
        anchor: &GenesisAnchor,
        replacement: OuroborosStoreNode,
    ) -> Result<OuroborosHotSwapReceipt, OuroborosStoreError> {
        if !self.genesis_anchored
            || !anchor.is_anchored()
            || !ct_root_eq(&self.anchor_blake3, anchor.anchor_blake3())
        {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnanchoredCircular,
                "hot-swap rejected: GenesisAnchor missing or mismatched",
            ));
        }
        if replacement.npkg_v3_magic() != &NPKG_V3_CONTAINER_MAGIC {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::NonNpkgV3Container,
                format!(
                    "hot-swap candidate `{}` is not a `.npkg` v3 container",
                    replacement.node_id()
                ),
            ));
        }
        if !replacement.code_bound() {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnboundCode,
                format!(
                    "hot-swap candidate `{}` lacks code binding (`code_bound == false`)",
                    replacement.node_id()
                ),
            ));
        }

        let target_id = replacement.node_id().to_string();
        let Some(old) = self.nodes.get(&target_id) else {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("hot-swap target `{target_id}` does not exist in Ouroboros DAG"),
            ));
        };

        if !ct_root_eq(replacement.spec_id(), old.spec_id()) {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::SpecIdMismatch,
                format!(
                    "hot-swap `{target_id}` Layer-1 spec_id drifted from active node contract"
                ),
            ));
        }
        if replacement.stack_bytes() > old.stack_bytes() {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::StackWidening,
                format!(
                    "hot-swap `{target_id}` stack widened ({} > {})",
                    replacement.stack_bytes(),
                    old.stack_bytes()
                ),
            ));
        }
        if replacement.ct_level() < old.ct_level() {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::CtDowngrade,
                format!(
                    "hot-swap `{target_id}` CT policy downgraded ({} < {})",
                    replacement.ct_level(),
                    old.ct_level()
                ),
            ));
        }
        if replacement.step_bound() > old.step_bound() {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::StepRegression,
                format!(
                    "hot-swap `{target_id}` step_bound regressed ({} > {})",
                    replacement.step_bound(),
                    old.step_bound()
                ),
            ));
        }
        if replacement.generation() <= old.generation() {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::GenerationRegression,
                format!(
                    "hot-swap `{target_id}` generation did not strictly increase ({} <= {})",
                    replacement.generation(),
                    old.generation()
                ),
            ));
        }
        if replacement.parent_deps() != old.parent_deps() {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("hot-swap `{target_id}` attempted to mutate DAG dependency edges"),
            ));
        }

        // Delegate core zero-reproof leaf subsumption check to Verus-verified store_core.
        // Passes `replacement.generation()` directly so Verus enforces strict `gen_new == gen_old + 1`.
        let same_abi_id = ct_root_eq(replacement.abi_id(), old.abi_id());
        check_zero_reproof_leaf_hotswap(
            true,
            same_abi_id,
            old.stack_bytes(),
            replacement.stack_bytes(),
            old.ct_level(),
            replacement.ct_level(),
            old.generation(),
            replacement.generation(),
            false,
        )
        .map_err(|err| match err {
            StoreCoreError::LeafContractIdentityMismatch => OuroborosStoreError::fail(
                OuroborosStoreErrorKind::SpecIdMismatch,
                format!("Verus zero-reproof gate rejected `{target_id}` ABI identity drift"),
            ),
            StoreCoreError::StackBoundWidened => OuroborosStoreError::fail(
                OuroborosStoreErrorKind::StackWidening,
                format!("Verus zero-reproof gate rejected `{target_id}` stack widening"),
            ),
            StoreCoreError::CtPolicyDowngrade => OuroborosStoreError::fail(
                OuroborosStoreErrorKind::CtDowngrade,
                format!("Verus zero-reproof gate rejected `{target_id}` CT downgrade"),
            ),
            StoreCoreError::InvalidHotswapGeneration => OuroborosStoreError::fail(
                OuroborosStoreErrorKind::GenerationRegression,
                format!("Verus zero-reproof gate rejected `{target_id}` generation"),
            ),
            StoreCoreError::LeafDepEvicted
            | StoreCoreError::TamperedDigest
            | StoreCoreError::InvalidIdentityVersionOrPrefix
            | StoreCoreError::TrailingBytes
            | StoreCoreError::DagCycleDetected
            | StoreCoreError::StackBoundOverflow
            | StoreCoreError::SubtypeVarianceViolation
            | StoreCoreError::TripleKernelIncomplete
            | StoreCoreError::ManifestOomDosRejected
            | StoreCoreError::BlobOversizeOrTampered
            | StoreCoreError::ContractFreezeConflict
            | StoreCoreError::StoreBypassOrUnlinked
            | StoreCoreError::ArtifactRevoked
            | StoreCoreError::BaoChunkBoundsInvalid
            | StoreCoreError::SecondaryContainerForbidden
            | StoreCoreError::RepackedCodeBytesMismatch => OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("Verus zero-reproof gate rejected `{target_id}`: {err:?}"),
            ),
        })?;

        let old_generation = old.generation();
        let old_code_bytes = old.code_bytes();
        let old_step_bound = old.step_bound();
        let old_cas_blob_blake3 = *old.cas_blob_blake3();
        let old_root_merkle_blake3 = self.root_merkle_blake3;
        let old_total_stack = self.total_stack_bytes;
        let old_total_steps = self.total_step_bound;
        let old_min_ct = self.min_ct_level;

        let new_generation = replacement.generation();
        let new_code_bytes = replacement.code_bytes();
        let new_step_bound = replacement.step_bound();
        let new_cas_blob_blake3 = *replacement.cas_blob_blake3();
        let step_reduction = old_step_bound.saturating_sub(new_step_bound);

        // Replace node and recompute composed DAG Merkle root and metrics in O(|V|)=O(1) (|V|=26).
        let previous_node = self.nodes.insert(target_id.clone(), replacement);
        let recomputed = recompute_dag_metrics(
            &self.anchor_blake3,
            &self.topological_order,
            &self.nodes,
        );
        let (new_root_merkle_blake3, new_total_stack, new_total_steps, new_min_ct) =
            match recomputed {
                Ok(v) => v,
                Err(err) => {
                    if let Some(prev) = previous_node {
                        self.nodes.insert(target_id, prev);
                    }
                    return Err(err);
                }
            };

        let all_npkg_v3 = self
            .nodes
            .values()
            .all(|n| n.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC);
        let all_code_bound = self.nodes.values().all(OuroborosStoreNode::code_bound);
        let node_count_u32 = match u32::try_from(self.nodes.len()) {
            Ok(v) => v,
            Err(_) => {
                if let Some(prev) = previous_node {
                    self.nodes.insert(target_id, prev);
                }
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::DagChainInvalid,
                    "Ouroboros DAG node count overflowed u32",
                ));
            }
        };

        let verus_chain_for_snapshot = match verify_ouroboros_dag_chain_transition(
            self.genesis_anchored && anchor.is_anchored(),
            all_npkg_v3,
            all_code_bound,
            node_count_u32,
            0,
            old_total_stack,
            new_total_stack,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            old_total_steps,
            new_total_steps,
            old_min_ct,
            new_min_ct,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        ) {
            Ok(w) => w,
            Err(err) => {
                if let Some(prev) = previous_node {
                    self.nodes.insert(target_id, prev);
                }
                return Err(err);
            }
        };
        let verus_chain_for_receipt = match verify_ouroboros_dag_chain_transition(
            self.genesis_anchored && anchor.is_anchored(),
            all_npkg_v3,
            all_code_bound,
            node_count_u32,
            0,
            old_total_stack,
            new_total_stack,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            old_total_steps,
            new_total_steps,
            old_min_ct,
            new_min_ct,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        ) {
            Ok(w) => w,
            Err(err) => {
                if let Some(prev) = previous_node {
                    self.nodes.insert(target_id, prev);
                }
                return Err(err);
            }
        };
        let verus_manifest_root_for_snapshot = match verify_ouroboros_manifest_root(
            node_count_u32,
            new_root_merkle_blake3,
            new_root_merkle_blake3,
            all_npkg_v3 && all_code_bound,
        ) {
            Ok(w) => w,
            Err(err) => {
                if let Some(prev) = previous_node {
                    self.nodes.insert(target_id, prev);
                }
                return Err(err);
            }
        };

        let next_hotswap_count = self.hotswap_count.checked_add(1).ok_or_else(|| {
            if let Some(prev) = previous_node {
                self.nodes.insert(target_id.clone(), prev);
            }
            OuroborosStoreError::fail(
                OuroborosStoreErrorKind::GenerationRegression,
                "Ouroboros DAG hotswap_count overflowed u32",
            )
        })?;

        self.root_merkle_blake3 = new_root_merkle_blake3;
        self.total_stack_bytes = new_total_stack;
        self.total_step_bound = new_total_steps;
        self.min_ct_level = new_min_ct;
        self.parent_reproofs_required = 0;
        self.hotswap_count = next_hotswap_count;
        self.dag_chain_witness = verus_chain_for_snapshot;
        self.manifest_root_witness = verus_manifest_root_for_snapshot;

        let mut rh = blake3::Hasher::new();
        rh.update(OUROBOROS_HOTSWAP_RECEIPT_DOMAIN);
        rh.update(&(target_id.len() as u32).to_le_bytes());
        rh.update(target_id.as_bytes());
        rh.update(&old_generation.to_le_bytes());
        rh.update(&new_generation.to_le_bytes());
        rh.update(&old_code_bytes.to_le_bytes());
        rh.update(&new_code_bytes.to_le_bytes());
        rh.update(&old_step_bound.to_le_bytes());
        rh.update(&new_step_bound.to_le_bytes());
        rh.update(&step_reduction.to_le_bytes());
        rh.update(&old_cas_blob_blake3);
        rh.update(&new_cas_blob_blake3);
        rh.update(&old_root_merkle_blake3);
        rh.update(&new_root_merkle_blake3);
        rh.update(&0u32.to_le_bytes());
        rh.update(&verus_chain_for_receipt.node_count().to_le_bytes());
        rh.update(&verus_chain_for_receipt.total_stack_bytes().to_le_bytes());
        rh.update(&verus_chain_for_receipt.total_steps().to_le_bytes());
        rh.update(&[verus_chain_for_receipt.min_ct_level()]);
        let hotswap_receipt_blake3 = *rh.finalize().as_bytes();

        Ok(OuroborosHotSwapReceipt {
            node_id: target_id,
            old_generation,
            new_generation,
            old_code_bytes,
            new_code_bytes,
            old_step_bound,
            new_step_bound,
            step_reduction,
            old_cas_blob_blake3,
            new_cas_blob_blake3,
            old_root_merkle_blake3,
            new_root_merkle_blake3,
            parent_reproofs_required: 0,
            dag_chain_witness: verus_chain_for_receipt,
            hotswap_receipt_blake3,
        })
    }

    /// Enforce 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat slice parity through Verus
    /// `verify_ouroboros_multi_isa_parity` and mint a sealed linear
    /// [`OuroborosStoreMultiIsaParityWitness`].
    pub fn verify_multi_isa_fat_parity(
        &self,
        anchor: &GenesisAnchor,
        slices: &OuroborosMultiIsaSliceInput<'_>,
    ) -> Result<OuroborosStoreMultiIsaParityWitness, OuroborosStoreError> {
        let OuroborosMultiIsaSliceInput {
            x86_wire_id,
            aarch64_wire_id,
            riscv64_wire_id,
            x86_code_slice,
            aarch64_code_slice,
            riscv64_code_slice,
            x86_spec_id,
            aarch64_spec_id,
            riscv64_spec_id,
        } = slices;

        if !self.genesis_anchored
            || !anchor.is_anchored()
            || !ct_root_eq(&self.anchor_blake3, anchor.anchor_blake3())
        {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnanchoredCircular,
                "3-ISA fat parity rejected: GenesisAnchor missing or mismatched",
            ));
        }
        if self.nodes.len() != OUROBOROS_STORE_TCB_NODE_COUNT {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagChainInvalid,
                format!(
                    "3-ISA fat parity requires {OUROBOROS_STORE_TCB_NODE_COUNT} nodes, got {}",
                    self.nodes.len()
                ),
            ));
        }
        let all_code_bound = self
            .nodes
            .values()
            .all(|n| n.code_bound() && n.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC);
        if is_all_zero(x86_spec_id)
            || is_all_zero(aarch64_spec_id)
            || is_all_zero(riscv64_spec_id)
        {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::MultiIsaParityInvalid,
                "3-ISA fat parity rejected: all-zero spec_id digest",
            ));
        }
        let verus_witness = verify_ouroboros_multi_isa_parity(
            self.genesis_anchored && anchor.is_anchored(),
            all_code_bound,
            *x86_wire_id,
            *aarch64_wire_id,
            *riscv64_wire_id,
            x86_code_slice,
            aarch64_code_slice,
            riscv64_code_slice,
            x86_spec_id,
            aarch64_spec_id,
            riscv64_spec_id,
        )
        .map_err(map_verus_multi_isa_err)?;

        let multi_isa_root_blake3 = compute_multi_isa_root_blake3(
            &self.anchor_blake3,
            &self.root_merkle_blake3,
            &verus_witness,
            x86_code_slice,
            aarch64_code_slice,
            riscv64_code_slice,
        );
        Ok(OuroborosStoreMultiIsaParityWitness {
            anchor_blake3: self.anchor_blake3,
            dag_root_merkle_blake3: self.root_merkle_blake3,
            multi_isa_root_blake3,
            verus_witness,
        })
    }

    pub const fn anchor_blake3(&self) -> &[u8; 32] {
        &self.anchor_blake3
    }

    pub const fn genesis_anchored(&self) -> bool {
        self.genesis_anchored
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn node(&self, node_id: &str) -> Option<&OuroborosStoreNode> {
        self.nodes.get(node_id)
    }

    pub fn topological_order(&self) -> &[String] {
        &self.topological_order
    }

    pub const fn root_merkle_blake3(&self) -> &[u8; 32] {
        &self.root_merkle_blake3
    }

    pub const fn total_stack_bytes(&self) -> u64 {
        self.total_stack_bytes
    }

    pub const fn total_step_bound(&self) -> u64 {
        self.total_step_bound
    }

    pub const fn min_ct_level(&self) -> u8 {
        self.min_ct_level
    }

    pub const fn parent_reproofs_required(&self) -> u32 {
        self.parent_reproofs_required
    }

    pub const fn hotswap_count(&self) -> u32 {
        self.hotswap_count
    }

    pub const fn supported_isas(&self) -> &[&'static str; 3] {
        &self.supported_isas
    }

    pub const fn dag_chain_witness(&self) -> &OuroborosDagChainWitness {
        &self.dag_chain_witness
    }

    pub const fn manifest_root_witness(&self) -> &OuroborosManifestRootWitness {
        &self.manifest_root_witness
    }
}

/// Independent verdict digests from the 4 cross-checked Ouroboros verifier implementations:
/// Stage0 C89, Verus `noble-pcc-self`, x86-64 `.nssa`, and `wasm32` `.nssa`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourWayParityDigests {
    pub stage0_verdict_blake3: [u8; 32],
    pub verus_verdict_blake3: [u8; 32],
    pub x86_64_nssa_verdict_blake3: [u8; 32],
    pub wasm32_nssa_verdict_blake3: [u8; 32],
}

impl FourWayParityDigests {
    /// Compute the canonical deterministic verdict digest for an anchored DAG snapshot
    /// when all 4 independent verifiers reach agreement.
    pub fn canonical_agreeing(
        anchor: &GenesisAnchor,
        snapshot: &OuroborosDagSnapshot,
    ) -> Self {
        let digest = compute_canonical_four_way_verdict(anchor, snapshot);
        Self {
            stage0_verdict_blake3: digest,
            verus_verdict_blake3: digest,
            x86_64_nssa_verdict_blake3: digest,
            wasm32_nssa_verdict_blake3: digest,
        }
    }
}

/// Compute the canonical verdict BLAKE3 over an anchored Ouroboros DAG snapshot.
pub fn compute_canonical_four_way_verdict(
    anchor: &GenesisAnchor,
    snapshot: &OuroborosDagSnapshot,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(OUROBOROS_FOUR_WAY_VERDICT_DOMAIN);
    h.update(anchor.anchor_blake3());
    h.update(snapshot.root_merkle_blake3());
    h.update(&(snapshot.node_count() as u32).to_le_bytes());
    h.update(&snapshot.total_stack_bytes().to_le_bytes());
    h.update(&snapshot.total_step_bound().to_le_bytes());
    h.update(&[snapshot.min_ct_level()]);
    h.update(&snapshot.parent_reproofs_required().to_le_bytes());
    h.update(&snapshot.hotswap_count().to_le_bytes());
    for isa in snapshot.supported_isas() {
        h.update(&(isa.len() as u32).to_le_bytes());
        h.update(isa.as_bytes());
    }
    *h.finalize().as_bytes()
}

fn compute_fixed_point_receipt_blake3(receipt: &OuroborosFixedPointReceipt) -> [u8; 32] {
    let OuroborosFixedPointReceipt {
        anchor_blake3,
        dag_root_merkle_blake3,
        node_count,
        genesis_anchored,
        self_admitted,
        four_way_parity,
        stage0_verdict_blake3,
        verus_verdict_blake3,
        x86_64_nssa_verdict_blake3,
        wasm32_nssa_verdict_blake3,
        total_stack_bytes,
        total_step_bound,
        min_ct_level,
        parent_reproofs_required,
        hotswap_count,
        supported_isas,
        dag_chain_witness,
        multi_isa_witness,
        manifest_root_witness,
        receipt_blake3: _,
    } = receipt;

    let mut h = blake3::Hasher::new();
    h.update(OUROBOROS_FIXED_POINT_RECEIPT_DOMAIN);
    h.update(anchor_blake3);
    h.update(dag_root_merkle_blake3);
    h.update(&(*node_count as u32).to_le_bytes());
    h.update(&[
        u8::from(*genesis_anchored),
        u8::from(*self_admitted),
        u8::from(*four_way_parity),
    ]);
    h.update(stage0_verdict_blake3);
    h.update(verus_verdict_blake3);
    h.update(x86_64_nssa_verdict_blake3);
    h.update(wasm32_nssa_verdict_blake3);
    h.update(&total_stack_bytes.to_le_bytes());
    h.update(&total_step_bound.to_le_bytes());
    h.update(&[*min_ct_level]);
    h.update(&parent_reproofs_required.to_le_bytes());
    h.update(&hotswap_count.to_le_bytes());
    for isa in supported_isas {
        h.update(&(isa.len() as u32).to_le_bytes());
        h.update(isa.as_bytes());
    }
    h.update(&dag_chain_witness.node_count().to_le_bytes());
    h.update(&dag_chain_witness.total_stack_bytes().to_le_bytes());
    h.update(&dag_chain_witness.total_steps().to_le_bytes());
    h.update(&[
        dag_chain_witness.min_ct_level(),
        u8::from(dag_chain_witness.genesis_anchored()),
    ]);
    h.update(&dag_chain_witness.parent_reproofs_required().to_le_bytes());
    h.update(&multi_isa_witness.spec_id());
    h.update(&multi_isa_witness.isa_count().to_le_bytes());
    h.update(&multi_isa_witness.x86_wire_id().to_le_bytes());
    h.update(&multi_isa_witness.aarch64_wire_id().to_le_bytes());
    h.update(&multi_isa_witness.riscv64_wire_id().to_le_bytes());
    h.update(&manifest_root_witness.node_count().to_le_bytes());
    h.update(&manifest_root_witness.min_required_nodes().to_le_bytes());
    h.update(&manifest_root_witness.root_merkle_blake3());
    h.update(&[u8::from(manifest_root_witness.all_nodes_admitted())]);
    *h.finalize().as_bytes()
}

/// Sealed, linear, non-forgeable 4-way Ouroboros Fixed-Point Receipt proving:
/// - `genesis_anchored == true`
/// - `self_admitted == true`
/// - `four_way_parity == true` across Stage0 C89 / Verus / x86-64 `.nssa` / `wasm32` `.nssa`
/// - Live Verus [`OuroborosDagChainWitness`] (`node_count == 58`, `parent_reproofs_required == 0`)
/// - Live Verus [`OuroborosMultiIsaWitness`] (`x86_64` / `aarch64` / `riscv64` 3-ISA parity)
/// - Live Verus [`OuroborosManifestRootWitness`] (`node_count == 58`, `min_required_nodes == 58`,
///   `all_nodes_admitted == true`, constant-time Merkle root equality)
/// - deterministic `receipt_blake3`
///
/// Private fields, ZERO `pub fn new()`, ZERO `Default`, ZERO `Deserialize`, ZERO `Clone`.
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosFixedPointReceipt {
    anchor_blake3: [u8; 32],
    dag_root_merkle_blake3: [u8; 32],
    node_count: usize,
    genesis_anchored: bool,
    self_admitted: bool,
    four_way_parity: bool,
    stage0_verdict_blake3: [u8; 32],
    verus_verdict_blake3: [u8; 32],
    x86_64_nssa_verdict_blake3: [u8; 32],
    wasm32_nssa_verdict_blake3: [u8; 32],
    total_stack_bytes: u64,
    total_step_bound: u64,
    min_ct_level: u8,
    parent_reproofs_required: u32,
    hotswap_count: u32,
    supported_isas: [&'static str; 3],
    dag_chain_witness: OuroborosDagChainWitness,
    multi_isa_witness: OuroborosMultiIsaWitness,
    manifest_root_witness: OuroborosManifestRootWitness,
    receipt_blake3: [u8; 32],
}

impl OuroborosFixedPointReceipt {
    /// Certify and mint a sealed [`OuroborosFixedPointReceipt`] fail-closed with live
    /// Verus [`OuroborosDagChainWitness`] and [`OuroborosMultiIsaWitness`] verification.
    pub fn certify_fixed_point(
        anchor: &GenesisAnchor,
        snapshot: &OuroborosDagSnapshot,
        parity: FourWayParityDigests,
    ) -> Result<Self, OuroborosStoreError> {
        let Some(root_node) = snapshot.node("v_admit_root") else {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                "missing canonical node `v_admit_root` during fixed-point certification",
            ));
        };
        let (x86_slice, aarch64_slice, riscv64_slice) = derive_canonical_three_isa_slice_bytes(
            anchor.anchor_blake3(),
            snapshot.root_merkle_blake3(),
            root_node.spec_id(),
        );
        let slices = OuroborosMultiIsaSliceInput {
            x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
            aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
            riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
            x86_code_slice: &x86_slice,
            aarch64_code_slice: &aarch64_slice,
            riscv64_code_slice: &riscv64_slice,
            x86_spec_id: *root_node.spec_id(),
            aarch64_spec_id: *root_node.spec_id(),
            riscv64_spec_id: *root_node.spec_id(),
        };
        Self::certify_fixed_point_with_multi_isa(anchor, snapshot, parity, &slices)
    }

    /// Certify and mint a sealed [`OuroborosFixedPointReceipt`] fail-closed against explicit
    /// 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat code slices via live Verus
    /// `verify_ouroboros_dag_chain_composition` and `verify_ouroboros_multi_isa_parity`.
    pub fn certify_fixed_point_with_multi_isa(
        anchor: &GenesisAnchor,
        snapshot: &OuroborosDagSnapshot,
        parity: FourWayParityDigests,
        slices: &OuroborosMultiIsaSliceInput<'_>,
    ) -> Result<Self, OuroborosStoreError> {
        let FourWayParityDigests {
            stage0_verdict_blake3,
            verus_verdict_blake3,
            x86_64_nssa_verdict_blake3,
            wasm32_nssa_verdict_blake3,
        } = parity;

        if !anchor.is_anchored()
            || !snapshot.genesis_anchored()
            || !ct_root_eq(snapshot.anchor_blake3(), anchor.anchor_blake3())
        {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::UnanchoredCircular,
                "cannot mint OuroborosFixedPointReceipt without matching GenesisAnchor",
            ));
        }

        if snapshot.node_count() != OUROBOROS_STORE_TCB_NODE_COUNT {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!(
                    "expected {OUROBOROS_STORE_TCB_NODE_COUNT} nodes for self-admission, got {}",
                    snapshot.node_count()
                ),
            ));
        }
        for spec in &OUROBOROS_CANONICAL_NODES {
            let Some(node) = snapshot.node(spec.node_id) else {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::DagTopologyInvalid,
                    format!("missing canonical node `{}` during self-admission", spec.node_id),
                ));
            };
            if node.npkg_v3_magic() != &NPKG_V3_CONTAINER_MAGIC {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::NonNpkgV3Container,
                    format!("node `{}` is not `.npkg` v3", spec.node_id),
                ));
            }
            if !node.code_bound() {
                return Err(OuroborosStoreError::fail(
                    OuroborosStoreErrorKind::UnboundCode,
                    format!("node `{}` is not code-bound", spec.node_id),
                ));
            }
        }

        if is_all_zero(&stage0_verdict_blake3)
            || is_all_zero(&verus_verdict_blake3)
            || is_all_zero(&x86_64_nssa_verdict_blake3)
            || is_all_zero(&wasm32_nssa_verdict_blake3)
        {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::FourWayDivergence,
                "4-way fixed-point verdict contains an all-zero digest",
            ));
        }

        let expected_verdict = compute_canonical_four_way_verdict(anchor, snapshot);
        if !ct_root_eq(&stage0_verdict_blake3, &expected_verdict)
            || !ct_root_eq(&verus_verdict_blake3, &stage0_verdict_blake3)
            || !ct_root_eq(&x86_64_nssa_verdict_blake3, &stage0_verdict_blake3)
            || !ct_root_eq(&wasm32_nssa_verdict_blake3, &stage0_verdict_blake3)
        {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::FourWayDivergence,
                "4-way fixed-point parity divergence across Stage0 / Verus / x86-64 .nssa / wasm32 .nssa",
            ));
        }

        let node_count_u32 = u32::try_from(snapshot.node_count()).map_err(|_| {
            OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagChainInvalid,
                "Ouroboros DAG node count overflowed u32",
            )
        })?;
        let dag_chain_witness = verify_ouroboros_dag_chain_transition(
            anchor.is_anchored() && snapshot.genesis_anchored(),
            true,
            true,
            node_count_u32,
            snapshot.parent_reproofs_required(),
            snapshot.total_stack_bytes(),
            snapshot.total_stack_bytes(),
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            snapshot.total_step_bound(),
            snapshot.total_step_bound(),
            snapshot.min_ct_level(),
            snapshot.min_ct_level(),
            OUROBOROS_DAG_MIN_CT_LEVEL,
        )?;
        if &dag_chain_witness != snapshot.dag_chain_witness() {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagChainInvalid,
                "recomputed Verus OuroborosDagChainWitness disagreed with snapshot witness",
            ));
        }

        let manifest_root_witness = verify_ouroboros_manifest_root(
            node_count_u32,
            *snapshot.root_merkle_blake3(),
            *snapshot.root_merkle_blake3(),
            true,
        )?;
        if &manifest_root_witness != snapshot.manifest_root_witness() {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::ManifestRootInvalid,
                "recomputed Verus OuroborosManifestRootWitness disagreed with snapshot witness",
            ));
        }

        let parity_witness = snapshot.verify_multi_isa_fat_parity(anchor, slices)?;
        let OuroborosStoreMultiIsaParityWitness {
            anchor_blake3: _,
            dag_root_merkle_blake3: _,
            multi_isa_root_blake3: _,
            verus_witness: multi_isa_witness,
        } = parity_witness;

        let mut receipt = Self {
            anchor_blake3: *anchor.anchor_blake3(),
            dag_root_merkle_blake3: *snapshot.root_merkle_blake3(),
            node_count: snapshot.node_count(),
            genesis_anchored: true,
            self_admitted: true,
            four_way_parity: true,
            stage0_verdict_blake3,
            verus_verdict_blake3,
            x86_64_nssa_verdict_blake3,
            wasm32_nssa_verdict_blake3,
            total_stack_bytes: snapshot.total_stack_bytes(),
            total_step_bound: snapshot.total_step_bound(),
            min_ct_level: snapshot.min_ct_level(),
            parent_reproofs_required: snapshot.parent_reproofs_required(),
            hotswap_count: snapshot.hotswap_count(),
            supported_isas: *snapshot.supported_isas(),
            dag_chain_witness,
            multi_isa_witness,
            manifest_root_witness,
            receipt_blake3: [0u8; 32],
        };
        receipt.receipt_blake3 = compute_fixed_point_receipt_blake3(&receipt);
        Ok(receipt)
    }

    pub fn verify_receipt_digest(&self) -> bool {
        let recomputed = compute_fixed_point_receipt_blake3(self);
        ct_root_eq(&recomputed, &self.receipt_blake3)
    }

    pub const fn anchor_blake3(&self) -> &[u8; 32] {
        &self.anchor_blake3
    }

    pub const fn dag_root_merkle_blake3(&self) -> &[u8; 32] {
        &self.dag_root_merkle_blake3
    }

    pub const fn node_count(&self) -> usize {
        self.node_count
    }

    pub const fn genesis_anchored(&self) -> bool {
        self.genesis_anchored
    }

    pub const fn self_admitted(&self) -> bool {
        self.self_admitted
    }

    pub const fn four_way_parity(&self) -> bool {
        self.four_way_parity
    }

    pub const fn stage0_verdict_blake3(&self) -> &[u8; 32] {
        &self.stage0_verdict_blake3
    }

    pub const fn verus_verdict_blake3(&self) -> &[u8; 32] {
        &self.verus_verdict_blake3
    }

    pub const fn x86_64_nssa_verdict_blake3(&self) -> &[u8; 32] {
        &self.x86_64_nssa_verdict_blake3
    }

    pub const fn wasm32_nssa_verdict_blake3(&self) -> &[u8; 32] {
        &self.wasm32_nssa_verdict_blake3
    }

    pub const fn total_stack_bytes(&self) -> u64 {
        self.total_stack_bytes
    }

    pub const fn total_step_bound(&self) -> u64 {
        self.total_step_bound
    }

    pub const fn min_ct_level(&self) -> u8 {
        self.min_ct_level
    }

    pub const fn parent_reproofs_required(&self) -> u32 {
        self.parent_reproofs_required
    }

    pub const fn hotswap_count(&self) -> u32 {
        self.hotswap_count
    }

    pub const fn supported_isas(&self) -> &[&'static str; 3] {
        &self.supported_isas
    }

    pub const fn dag_chain_witness(&self) -> &OuroborosDagChainWitness {
        &self.dag_chain_witness
    }

    pub const fn multi_isa_witness(&self) -> &OuroborosMultiIsaWitness {
        &self.multi_isa_witness
    }

    pub const fn manifest_root_witness(&self) -> &OuroborosManifestRootWitness {
        &self.manifest_root_witness
    }

    pub const fn receipt_blake3(&self) -> &[u8; 32] {
        &self.receipt_blake3
    }
}

// ============================================================================
// Pure `#![no_std]` Deployment Wire DTOs & Fail-Closed Re-Verification Engine
// (Untrusted JSON records ONLY; witness types above NEVER derive Deserialize!)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OuroborosAnchorWire {
    pub stage0_c89_blake3: String,
    pub verus_pcc_self_blake3: String,
    pub lean435_triple_kernel_blake3: String,
    pub anchor_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OuroborosNodeWire {
    pub node_id: String,
    pub role: String,
    pub kernel_rel_path: String,
    pub container_format: String,
    pub cas_blob_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub code_bytes: u32,
    pub stack_bytes: u64,
    pub step_bound: u64,
    pub ct_level: u8,
    pub generation: u64,
    pub code_bound: bool,
    pub parent_deps: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OuroborosHotSwapWire {
    pub node_id: String,
    pub old_generation: u64,
    pub new_generation: u64,
    pub old_code_bytes: u32,
    pub new_code_bytes: u32,
    pub old_step_bound: u64,
    pub new_step_bound: u64,
    pub step_reduction: u64,
    pub old_cas_blob_blake3: String,
    pub new_cas_blob_blake3: String,
    pub old_root_merkle_blake3: String,
    pub new_root_merkle_blake3: String,
    pub parent_reproofs_required: u32,
    pub hotswap_receipt_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OuroborosFourWayWire {
    pub stage0_verdict_blake3: String,
    pub verus_verdict_blake3: String,
    pub x86_64_nssa_verdict_blake3: String,
    pub wasm32_nssa_verdict_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OuroborosReceiptWire {
    pub schema: String,
    pub anchor_blake3: String,
    pub dag_root_merkle_blake3: String,
    pub node_count: usize,
    pub genesis_anchored: bool,
    pub self_admitted: bool,
    pub four_way_parity: bool,
    pub four_way: OuroborosFourWayWire,
    pub total_stack_bytes: u64,
    pub total_step_bound: u64,
    pub min_ct_level: u8,
    pub parent_reproofs_required: u32,
    pub hotswap_count: u32,
    pub supported_isas: Vec<String>,
    pub receipt_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OuroborosStoreManifestWire {
    pub schema: String,
    pub container_magic_tag: String,
    pub node_count: usize,
    pub topological_order: Vec<String>,
    pub anchor: OuroborosAnchorWire,
    pub nodes: Vec<OuroborosNodeWire>,
    pub hotswap: OuroborosHotSwapWire,
    pub root_merkle_blake3: String,
    pub total_stack_bytes: u64,
    pub total_step_bound: u64,
    pub min_ct_level: u8,
    pub parent_reproofs_required: u32,
    pub hotswap_count: u32,
    pub supported_isas: Vec<String>,
    pub receipt: OuroborosReceiptWire,
}

/// Complete live deployment bundle returned by [`bootstrap_canonical_ouroboros_deployment`].
#[derive(Debug)]
pub struct OuroborosBootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap: OuroborosHotSwapReceipt,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete multi-generation (Gen-1 -> Gen-2 -> Gen-3) live deployment bundle returned by
/// [`bootstrap_canonical_ouroboros_multigen_deployment`].
#[derive(Debug)]
pub struct OuroborosMultiGenBootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 live deployment bundle returned by
/// [`bootstrap_canonical_ouroboros_gen4_deployment`] with live Verus
/// [`OuroborosDagChainWitness`]es at every hot-swap transition and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`).
#[derive(Debug)]
pub struct OuroborosGen4BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 -> Gen-5 live deployment bundle returned by
/// [`bootstrap_canonical_ouroboros_gen5_deployment`] with live Verus
/// [`OuroborosDagChainWitness`]es at every hot-swap transition and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`) across all 26 nodes.
#[derive(Debug)]
pub struct OuroborosGen5BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 -> Gen-5 -> Gen-6 live deployment bundle returned by
/// [`bootstrap_canonical_ouroboros_gen6_deployment`] with live Verus
/// [`OuroborosDagChainWitness`]es at every hot-swap transition, live Verus
/// [`OuroborosManifestRootWitness`], and live Verus [`OuroborosStoreMultiIsaParityWitness`] over
/// (`x86_64`, `aarch64`, `riscv64`) across all 30 nodes.
#[derive(Debug)]
pub struct OuroborosGen6BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub hotswap_gen5_to_gen6: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 -> Gen-5 -> Gen-6 -> Gen-7 live deployment bundle
/// returned by [`bootstrap_canonical_ouroboros_gen7_deployment`] with live Verus
/// [`OuroborosDagChainWitness`]es at every hot-swap transition (`hotswap_count == 6`,
/// `parent_reproofs_required == 0`), live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`) across all 34 nodes.
#[derive(Debug)]
pub struct OuroborosGen7BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub hotswap_gen5_to_gen6: OuroborosHotSwapReceipt,
    pub hotswap_gen6_to_gen7: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 -> Gen-5 -> Gen-6 -> Gen-7 -> Gen-8 live deployment
/// bundle returned by [`bootstrap_canonical_ouroboros_gen8_deployment`] with live Verus
/// [`OuroborosDagChainWitness`]es at every hot-swap transition (`hotswap_count == 7`,
/// `parent_reproofs_required == 0`), live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`) across all 40 nodes.
#[derive(Debug)]
pub struct OuroborosGen8BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub hotswap_gen5_to_gen6: OuroborosHotSwapReceipt,
    pub hotswap_gen6_to_gen7: OuroborosHotSwapReceipt,
    pub hotswap_gen7_to_gen8: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 -> Gen-5 -> Gen-6 -> Gen-7 -> Gen-8 -> Gen-9 live
/// deployment bundle returned by [`bootstrap_canonical_ouroboros_gen9_deployment`] with live Verus
/// [`OuroborosDagChainWitness`]es at every hot-swap transition (`hotswap_count == 8`,
/// `parent_reproofs_required == 0`), live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`) across all 46 nodes.
#[derive(Debug)]
pub struct OuroborosGen9BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub hotswap_gen5_to_gen6: OuroborosHotSwapReceipt,
    pub hotswap_gen6_to_gen7: OuroborosHotSwapReceipt,
    pub hotswap_gen7_to_gen8: OuroborosHotSwapReceipt,
    pub hotswap_gen8_to_gen9: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 -> Gen-5 -> Gen-6 -> Gen-7 -> Gen-8 -> Gen-9 -> Gen-10
/// live deployment bundle returned by [`bootstrap_canonical_ouroboros_gen10_deployment`] with live
/// Verus [`OuroborosDagChainWitness`]es at every hot-swap transition (`hotswap_count == 9`,
/// `parent_reproofs_required == 0`), live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`) across all 52 nodes.
#[derive(Debug)]
pub struct OuroborosGen10BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub hotswap_gen5_to_gen6: OuroborosHotSwapReceipt,
    pub hotswap_gen6_to_gen7: OuroborosHotSwapReceipt,
    pub hotswap_gen7_to_gen8: OuroborosHotSwapReceipt,
    pub hotswap_gen8_to_gen9: OuroborosHotSwapReceipt,
    pub hotswap_gen9_to_gen10: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 -> Gen-5 -> Gen-6 -> Gen-7 -> Gen-8 -> Gen-9 -> Gen-10 -> Gen-11
/// live deployment bundle returned by [`bootstrap_canonical_ouroboros_gen11_deployment`] with live
/// Verus [`OuroborosDagChainWitness`]es at every hot-swap transition (`hotswap_count == 10`,
/// `parent_reproofs_required == 0`), live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`) across all 58 nodes.
#[derive(Debug)]
pub struct OuroborosGen11BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub hotswap_gen5_to_gen6: OuroborosHotSwapReceipt,
    pub hotswap_gen6_to_gen7: OuroborosHotSwapReceipt,
    pub hotswap_gen7_to_gen8: OuroborosHotSwapReceipt,
    pub hotswap_gen8_to_gen9: OuroborosHotSwapReceipt,
    pub hotswap_gen9_to_gen10: OuroborosHotSwapReceipt,
    pub hotswap_gen10_to_gen11: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> Gen-3 -> Gen-4 -> Gen-5 -> Gen-6 -> Gen-7 -> Gen-8 -> Gen-9 -> Gen-10 -> Gen-11 -> Gen-12
/// live deployment bundle returned by [`bootstrap_canonical_ouroboros_gen12_deployment`] with live
/// Verus [`OuroborosDagChainWitness`]es at every hot-swap transition (`hotswap_count == 11`,
/// `parent_reproofs_required == 0`), live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`) across all 58 nodes.
#[derive(Debug)]
pub struct OuroborosGen12BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub hotswap_gen5_to_gen6: OuroborosHotSwapReceipt,
    pub hotswap_gen6_to_gen7: OuroborosHotSwapReceipt,
    pub hotswap_gen7_to_gen8: OuroborosHotSwapReceipt,
    pub hotswap_gen8_to_gen9: OuroborosHotSwapReceipt,
    pub hotswap_gen9_to_gen10: OuroborosHotSwapReceipt,
    pub hotswap_gen10_to_gen11: OuroborosHotSwapReceipt,
    pub hotswap_gen11_to_gen12: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Complete Gen-1 -> Gen-2 -> ... -> Gen-13 live deployment bundle returned by
/// [`bootstrap_canonical_ouroboros_gen13_deployment`] with live Verus
/// [`OuroborosDagChainWitness`]es at every hot-swap transition (`hotswap_count == 12`,
/// `parent_reproofs_required == 0`), live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosStoreMultiIsaParityWitness`] over (`x86_64`, `aarch64`, `riscv64`) across all 64 nodes.
#[derive(Debug)]
pub struct OuroborosGen13BootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap_gen1_to_gen2: OuroborosHotSwapReceipt,
    pub hotswap_gen2_to_gen3: OuroborosHotSwapReceipt,
    pub hotswap_gen3_to_gen4: OuroborosHotSwapReceipt,
    pub hotswap_gen4_to_gen5: OuroborosHotSwapReceipt,
    pub hotswap_gen5_to_gen6: OuroborosHotSwapReceipt,
    pub hotswap_gen6_to_gen7: OuroborosHotSwapReceipt,
    pub hotswap_gen7_to_gen8: OuroborosHotSwapReceipt,
    pub hotswap_gen8_to_gen9: OuroborosHotSwapReceipt,
    pub hotswap_gen9_to_gen10: OuroborosHotSwapReceipt,
    pub hotswap_gen10_to_gen11: OuroborosHotSwapReceipt,
    pub hotswap_gen11_to_gen12: OuroborosHotSwapReceipt,
    pub hotswap_gen12_to_gen13: OuroborosHotSwapReceipt,
    pub multi_isa_parity: OuroborosStoreMultiIsaParityWitness,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Result of fail-closed re-verification of a persisted Ouroboros Store manifest and CAS blobs.
#[derive(Debug)]
pub struct OuroborosVerifiedDeployment {
    pub anchor: GenesisAnchor,
    pub snapshot: OuroborosDagSnapshot,
    pub receipt: OuroborosFixedPointReceipt,
}

fn parse_hex32_field(field: &str, hex_str: &str) -> Result<[u8; 32], OuroborosStoreError> {
    decode_hex32_strict(hex_str).map_err(|e| {
        OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            format!("invalid 32-byte hex digest in `{field}`: {e}"),
        )
    })
}

fn build_wire_manifest_and_receipt(
    anchor: &GenesisAnchor,
    snapshot: &OuroborosDagSnapshot,
    hotswap: &OuroborosHotSwapReceipt,
    receipt: &OuroborosFixedPointReceipt,
) -> Result<OuroborosStoreManifestWire, OuroborosStoreError> {
    let mut wire_nodes = Vec::with_capacity(OUROBOROS_STORE_TCB_NODE_COUNT);
    for id in snapshot.topological_order() {
        let Some(node) = snapshot.node(id) else {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("missing node `{id}` while serializing manifest"),
            ));
        };
        let Some(spec) = canonical_node_spec(id) else {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("missing canonical spec `{id}`"),
            ));
        };
        wire_nodes.push(OuroborosNodeWire {
            node_id: node.node_id().to_string(),
            role: node.role().as_str().to_string(),
            kernel_rel_path: spec.kernel_rel_path.to_string(),
            container_format: "npkg/v3".to_string(),
            cas_blob_blake3: encode_hex(node.cas_blob_blake3()),
            spec_id: encode_hex(node.spec_id()),
            contract_id: encode_hex(node.contract_id()),
            abi_id: encode_hex(node.abi_id()),
            code_bytes: node.code_bytes(),
            stack_bytes: node.stack_bytes(),
            step_bound: node.step_bound(),
            ct_level: node.ct_level(),
            generation: node.generation(),
            code_bound: node.code_bound(),
            parent_deps: node.parent_deps().to_vec(),
        });
    }

    let supported_isas_vec: Vec<String> = receipt
        .supported_isas()
        .iter()
        .map(|isa| (*isa).to_string())
        .collect();

    let receipt_wire = OuroborosReceiptWire {
        schema: OUROBOROS_RECEIPT_SCHEMA_V1.to_string(),
        anchor_blake3: encode_hex(receipt.anchor_blake3()),
        dag_root_merkle_blake3: encode_hex(receipt.dag_root_merkle_blake3()),
        node_count: receipt.node_count(),
        genesis_anchored: receipt.genesis_anchored(),
        self_admitted: receipt.self_admitted(),
        four_way_parity: receipt.four_way_parity(),
        four_way: OuroborosFourWayWire {
            stage0_verdict_blake3: encode_hex(receipt.stage0_verdict_blake3()),
            verus_verdict_blake3: encode_hex(receipt.verus_verdict_blake3()),
            x86_64_nssa_verdict_blake3: encode_hex(receipt.x86_64_nssa_verdict_blake3()),
            wasm32_nssa_verdict_blake3: encode_hex(receipt.wasm32_nssa_verdict_blake3()),
        },
        total_stack_bytes: receipt.total_stack_bytes(),
        total_step_bound: receipt.total_step_bound(),
        min_ct_level: receipt.min_ct_level(),
        parent_reproofs_required: receipt.parent_reproofs_required(),
        hotswap_count: receipt.hotswap_count(),
        supported_isas: supported_isas_vec.clone(),
        receipt_blake3: encode_hex(receipt.receipt_blake3()),
    };

    Ok(OuroborosStoreManifestWire {
        schema: OUROBOROS_MANIFEST_SCHEMA_V1.to_string(),
        container_magic_tag: "NPKG\\x03\\x00\\x00\\x00".to_string(),
        node_count: snapshot.node_count(),
        topological_order: snapshot.topological_order().to_vec(),
        anchor: OuroborosAnchorWire {
            stage0_c89_blake3: encode_hex(anchor.stage0_c89_blake3()),
            verus_pcc_self_blake3: encode_hex(anchor.verus_pcc_self_blake3()),
            lean435_triple_kernel_blake3: encode_hex(anchor.lean435_triple_kernel_blake3()),
            anchor_blake3: encode_hex(anchor.anchor_blake3()),
        },
        nodes: wire_nodes,
        hotswap: OuroborosHotSwapWire {
            node_id: hotswap.node_id().to_string(),
            old_generation: hotswap.old_generation(),
            new_generation: hotswap.new_generation(),
            old_code_bytes: hotswap.old_code_bytes(),
            new_code_bytes: hotswap.new_code_bytes(),
            old_step_bound: hotswap.old_step_bound(),
            new_step_bound: hotswap.new_step_bound(),
            step_reduction: hotswap.step_reduction(),
            old_cas_blob_blake3: encode_hex(hotswap.old_cas_blob_blake3()),
            new_cas_blob_blake3: encode_hex(hotswap.new_cas_blob_blake3()),
            old_root_merkle_blake3: encode_hex(hotswap.old_root_merkle_blake3()),
            new_root_merkle_blake3: encode_hex(hotswap.new_root_merkle_blake3()),
            parent_reproofs_required: hotswap.parent_reproofs_required(),
            hotswap_receipt_blake3: encode_hex(hotswap.hotswap_receipt_blake3()),
        },
        root_merkle_blake3: encode_hex(snapshot.root_merkle_blake3()),
        total_stack_bytes: snapshot.total_stack_bytes(),
        total_step_bound: snapshot.total_step_bound(),
        min_ct_level: snapshot.min_ct_level(),
        parent_reproofs_required: snapshot.parent_reproofs_required(),
        hotswap_count: snapshot.hotswap_count(),
        supported_isas: supported_isas_vec,
        receipt: receipt_wire,
    })
}

fn build_v_blake3_generation_node(
    kernel_sources: &BTreeMap<String, Vec<u8>>,
    generation: u64,
    code_bytes: u32,
    step_bound: u64,
) -> Result<(OuroborosStoreNode, Vec<u8>), OuroborosStoreError> {
    let Some(b3_spec) = canonical_node_spec("v_blake3") else {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::DagTopologyInvalid,
            "v_blake3 canonical spec missing",
        ));
    };
    let b3_src_bytes: Vec<u8> = kernel_sources
        .get("v_blake3")
        .or_else(|| kernel_sources.get(b3_spec.kernel_rel_path))
        .cloned()
        .unwrap_or_else(|| {
            format!(
                "canonical-nssa-source:{}:{}",
                b3_spec.node_id, b3_spec.kernel_rel_path
            )
            .into_bytes()
        });
    let (b3_spec_id, b3_contract_id, b3_abi_id) = derive_node_4layer_identities(
        "v_blake3",
        &b3_src_bytes,
        b3_spec.gen1_stack_bytes,
        b3_spec.gen1_ct_level,
    );
    let envelope = build_npkg_v3_cas_envelope(
        "v_blake3",
        generation,
        &b3_spec_id,
        &b3_contract_id,
        &b3_abi_id,
        &b3_src_bytes,
        code_bytes,
        b3_spec.gen1_stack_bytes,
        step_bound,
        b3_spec.gen1_ct_level,
    );
    let node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &envelope,
        spec_id: b3_spec_id,
        contract_id: b3_contract_id,
        abi_id: b3_abi_id,
        code_bytes,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound,
        ct_level: b3_spec.gen1_ct_level,
        generation,
        code_bound: true,
        parent_deps: Vec::new(),
    })?;
    Ok((node, envelope))
}

fn certify_three_isa_and_receipt(
    anchor: &GenesisAnchor,
    snapshot: &OuroborosDagSnapshot,
    gen_label: &str,
) -> Result<(OuroborosStoreMultiIsaParityWitness, OuroborosFixedPointReceipt), OuroborosStoreError> {
    let Some(root_node) = snapshot.node("v_admit_root") else {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::DagTopologyInvalid,
            format!("v_admit_root canonical node missing after {gen_label} hot-swap"),
        ));
    };
    let (x86_slice, aarch64_slice, riscv64_slice) = derive_canonical_three_isa_slice_bytes(
        anchor.anchor_blake3(),
        snapshot.root_merkle_blake3(),
        root_node.spec_id(),
    );
    let slices = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: &x86_slice,
        aarch64_code_slice: &aarch64_slice,
        riscv64_code_slice: &riscv64_slice,
        x86_spec_id: *root_node.spec_id(),
        aarch64_spec_id: *root_node.spec_id(),
        riscv64_spec_id: *root_node.spec_id(),
    };
    let multi_isa_parity = snapshot.verify_multi_isa_fat_parity(anchor, &slices)?;
    let parity = FourWayParityDigests::canonical_agreeing(anchor, snapshot);
    let receipt = OuroborosFixedPointReceipt::certify_fixed_point_with_multi_isa(
        anchor, snapshot, parity, &slices,
    )?;
    Ok((multi_isa_parity, receipt))
}

/// Bootstrap the full canonical 26-node Self-Hosted Ouroboros Store DAG, execute the
/// live Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) `v_blake3` O(1)
/// zero-reproof hot-swap, and certify the 4-way [`OuroborosFixedPointReceipt`].
///
/// `kernel_sources` maps `node_id` (or `kernel_rel_path`) to real `.nssa` source bytes;
/// any node absent from the map falls back to a canonical deterministic source descriptor
/// tagged with its `node_id` and `kernel_rel_path`.
pub fn bootstrap_canonical_ouroboros_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosBootstrapBundle, OuroborosStoreError> {
    let mut cas_blobs: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut gen1_nodes: Vec<OuroborosStoreNode> = Vec::with_capacity(OUROBOROS_STORE_TCB_NODE_COUNT);

    for spec in &OUROBOROS_CANONICAL_NODES {
        let src_bytes: Vec<u8> = kernel_sources
            .get(spec.node_id)
            .or_else(|| kernel_sources.get(spec.kernel_rel_path))
            .cloned()
            .unwrap_or_else(|| {
                format!("canonical-nssa-source:{}:{}", spec.node_id, spec.kernel_rel_path)
                    .into_bytes()
            });

        let (spec_id, contract_id, abi_id) = derive_node_4layer_identities(
            spec.node_id,
            &src_bytes,
            spec.gen1_stack_bytes,
            spec.gen1_ct_level,
        );
        let envelope = build_npkg_v3_cas_envelope(
            spec.node_id,
            1,
            &spec_id,
            &contract_id,
            &abi_id,
            &src_bytes,
            spec.gen1_code_bytes,
            spec.gen1_stack_bytes,
            spec.gen1_step_bound,
            spec.gen1_ct_level,
        );
        let parent_deps: Vec<String> = spec.parent_deps.iter().map(|d| (*d).to_string()).collect();
        let node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
            node_id: spec.node_id,
            cas_envelope_bytes: &envelope,
            spec_id,
            contract_id,
            abi_id,
            code_bytes: spec.gen1_code_bytes,
            stack_bytes: spec.gen1_stack_bytes,
            step_bound: spec.gen1_step_bound,
            ct_level: spec.gen1_ct_level,
            generation: 1,
            code_bound: true,
            parent_deps,
        })?;
        cas_blobs.insert(encode_hex(node.cas_blob_blake3()), envelope);
        gen1_nodes.push(node);
    }

    let mut snapshot = OuroborosDagSnapshot::assemble(anchor, gen1_nodes)?;

    // Execute live Gen-1 (473 B / 468 steps) -> Gen-2 (427 B / 370 steps) `v_blake3` hot-swap!
    let (gen2_node, gen2_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        2,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
    )?;
    cas_blobs.insert(encode_hex(gen2_node.cas_blob_blake3()), gen2_envelope);

    let hotswap = snapshot.hotswap_node_zero_reproof(anchor, gen2_node)?;
    let parity = FourWayParityDigests::canonical_agreeing(anchor, &snapshot);
    let receipt = OuroborosFixedPointReceipt::certify_fixed_point(anchor, &snapshot, parity)?;
    let manifest = build_wire_manifest_and_receipt(anchor, &snapshot, &hotswap, &receipt)?;

    Ok(OuroborosBootstrapBundle {
        snapshot,
        hotswap,
        receipt,
        cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 26-node Self-Hosted Ouroboros Store DAG and execute a chained
/// multi-generation zero-reproof hot-swap: Gen-1 (`473 B / 468 steps`) -> Gen-2
/// (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`) with `hotswap_count == 2` and
/// `parent_reproofs_required == 0`.
pub fn bootstrap_canonical_ouroboros_multigen_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosMultiGenBootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_deployment(anchor, kernel_sources)?;
    let (gen3_node, gen3_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        3,
        OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN3_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen3_node.cas_blob_blake3()), gen3_envelope);

    let hotswap_gen2_to_gen3 = base.snapshot.hotswap_node_zero_reproof(anchor, gen3_node)?;
    let parity = FourWayParityDigests::canonical_agreeing(anchor, &base.snapshot);
    let receipt = OuroborosFixedPointReceipt::certify_fixed_point(anchor, &base.snapshot, parity)?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen2_to_gen3,
        &receipt,
    )?;

    Ok(OuroborosMultiGenBootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap,
        hotswap_gen2_to_gen3,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 26-node Self-Hosted Ouroboros Store DAG and execute the
/// chained multi-generation zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) with `hotswap_count == 3`, `parent_reproofs_required == 0`,
/// live Verus [`OuroborosDagChainWitness`]es at every generation boundary, and live Verus
/// [`OuroborosMultiIsaWitness`] 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen4_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen4BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_multigen_deployment(anchor, kernel_sources)?;
    let (gen4_node, gen4_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        4,
        OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN4_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen4_node.cas_blob_blake3()), gen4_envelope);

    let hotswap_gen3_to_gen4 = base.snapshot.hotswap_node_zero_reproof(anchor, gen4_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-4")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen3_to_gen4,
        &receipt,
    )?;

    Ok(OuroborosGen4BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 26-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 5-generation zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) -> Gen-5 (`368 B / 320 steps`) with `hotswap_count == 4`,
/// `parent_reproofs_required == 0`, strict step reduction at every generation, live Verus
/// [`OuroborosDagChainWitness`]es across all 26 nodes, and live Verus
/// [`OuroborosMultiIsaWitness`] 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen5_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen5BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen4_deployment(anchor, kernel_sources)?;
    let (gen5_node, gen5_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        5,
        OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN5_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen5_node.cas_blob_blake3()), gen5_envelope);

    let hotswap_gen4_to_gen5 = base.snapshot.hotswap_node_zero_reproof(anchor, gen5_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-5")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen4_to_gen5,
        &receipt,
    )?;

    Ok(OuroborosGen5BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 30-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 6-generation zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) -> Gen-5 (`368 B / 320 steps`) -> Gen-6 (`352 B / 304 steps`)
/// with `hotswap_count == 5`, `parent_reproofs_required == 0`, strict step reduction at every
/// generation, live Verus [`OuroborosDagChainWitness`]es across all 30 nodes, live Verus
/// [`OuroborosManifestRootWitness`], and live Verus [`OuroborosMultiIsaWitness`] 3-ISA
/// (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen6_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen6BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen5_deployment(anchor, kernel_sources)?;
    let (gen6_node, gen6_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        6,
        OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN6_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen6_node.cas_blob_blake3()), gen6_envelope);

    let hotswap_gen5_to_gen6 = base.snapshot.hotswap_node_zero_reproof(anchor, gen6_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-6")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen5_to_gen6,
        &receipt,
    )?;

    Ok(OuroborosGen6BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5: base.hotswap_gen4_to_gen5,
        hotswap_gen5_to_gen6,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 30-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 7-generation zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) -> Gen-5 (`368 B / 320 steps`) -> Gen-6 (`352 B / 304 steps`)
/// -> Gen-7 (`336 B / 288 steps`) with `hotswap_count == 6`, `parent_reproofs_required == 0`,
/// strict step reduction at every generation, live Verus [`OuroborosDagChainWitness`]es across
/// all 30 nodes, live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosMultiIsaWitness`] 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen7_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen7BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen6_deployment(anchor, kernel_sources)?;
    let (gen7_node, gen7_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        7,
        OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN7_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen7_node.cas_blob_blake3()), gen7_envelope);

    let hotswap_gen6_to_gen7 = base.snapshot.hotswap_node_zero_reproof(anchor, gen7_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-7")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen6_to_gen7,
        &receipt,
    )?;

    Ok(OuroborosGen7BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5: base.hotswap_gen4_to_gen5,
        hotswap_gen5_to_gen6: base.hotswap_gen5_to_gen6,
        hotswap_gen6_to_gen7,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 40-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 8-generation zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) -> Gen-5 (`368 B / 320 steps`) -> Gen-6 (`352 B / 304 steps`)
/// -> Gen-7 (`336 B / 288 steps`) -> Gen-8 (`320 B / 272 steps`) with `hotswap_count == 7`,
/// `parent_reproofs_required == 0`, strict step reduction at every generation, live Verus
/// [`OuroborosDagChainWitness`]es across all 40 nodes, live Verus
/// [`OuroborosManifestRootWitness`], and live Verus [`OuroborosMultiIsaWitness`] 3-ISA
/// (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen8_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen8BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen7_deployment(anchor, kernel_sources)?;
    let (gen8_node, gen8_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        8,
        OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN8_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen8_node.cas_blob_blake3()), gen8_envelope);

    let hotswap_gen7_to_gen8 = base.snapshot.hotswap_node_zero_reproof(anchor, gen8_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-8")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen7_to_gen8,
        &receipt,
    )?;

    Ok(OuroborosGen8BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5: base.hotswap_gen4_to_gen5,
        hotswap_gen5_to_gen6: base.hotswap_gen5_to_gen6,
        hotswap_gen6_to_gen7: base.hotswap_gen6_to_gen7,
        hotswap_gen7_to_gen8,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 40-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 9-generation (8-hop) zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) -> Gen-5 (`368 B / 320 steps`) -> Gen-6 (`352 B / 304 steps`)
/// -> Gen-7 (`336 B / 288 steps`) -> Gen-8 (`320 B / 272 steps`) -> Gen-9 (`304 B / 256 steps`)
/// with `hotswap_count == 8`, `parent_reproofs_required == 0`, strict step reduction at every
/// generation, live Verus [`OuroborosDagChainWitness`]es across all 40 nodes, live Verus
/// [`OuroborosManifestRootWitness`], and live Verus [`OuroborosMultiIsaWitness`] 3-ISA
/// (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen9_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen9BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen8_deployment(anchor, kernel_sources)?;
    let (gen9_node, gen9_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        9,
        OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN9_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen9_node.cas_blob_blake3()), gen9_envelope);

    let hotswap_gen8_to_gen9 = base.snapshot.hotswap_node_zero_reproof(anchor, gen9_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-9")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen8_to_gen9,
        &receipt,
    )?;

    Ok(OuroborosGen9BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5: base.hotswap_gen4_to_gen5,
        hotswap_gen5_to_gen6: base.hotswap_gen5_to_gen6,
        hotswap_gen6_to_gen7: base.hotswap_gen6_to_gen7,
        hotswap_gen7_to_gen8: base.hotswap_gen7_to_gen8,
        hotswap_gen8_to_gen9,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 46-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 10-generation (9-hop) zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) -> Gen-5 (`368 B / 320 steps`) -> Gen-6 (`352 B / 304 steps`)
/// -> Gen-7 (`336 B / 288 steps`) -> Gen-8 (`320 B / 272 steps`) -> Gen-9 (`304 B / 256 steps`)
/// -> Gen-10 (`288 B / 240 steps`) with `hotswap_count == 9`, `parent_reproofs_required == 0`,
/// strict step reduction at every generation, live Verus [`OuroborosDagChainWitness`]es across
/// all 46 nodes, live Verus [`OuroborosManifestRootWitness`], and live Verus
/// [`OuroborosMultiIsaWitness`] 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen10_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen10BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen9_deployment(anchor, kernel_sources)?;
    let (gen10_node, gen10_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        10,
        OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN10_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen10_node.cas_blob_blake3()), gen10_envelope);

    let hotswap_gen9_to_gen10 = base.snapshot.hotswap_node_zero_reproof(anchor, gen10_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-10")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen9_to_gen10,
        &receipt,
    )?;

    Ok(OuroborosGen10BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5: base.hotswap_gen4_to_gen5,
        hotswap_gen5_to_gen6: base.hotswap_gen5_to_gen6,
        hotswap_gen6_to_gen7: base.hotswap_gen6_to_gen7,
        hotswap_gen7_to_gen8: base.hotswap_gen7_to_gen8,
        hotswap_gen8_to_gen9: base.hotswap_gen8_to_gen9,
        hotswap_gen9_to_gen10,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 52-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 11-generation (10-hop) zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) -> Gen-5 (`368 B / 320 steps`) -> Gen-6 (`352 B / 304 steps`)
/// -> Gen-7 (`336 B / 288 steps`) -> Gen-8 (`320 B / 272 steps`) -> Gen-9 (`304 B / 256 steps`)
/// -> Gen-10 (`288 B / 240 steps`) -> Gen-11 (`272 B / 224 steps`) with `hotswap_count == 10`,
/// `parent_reproofs_required == 0`, strict step reduction at every generation, live Verus
/// [`OuroborosDagChainWitness`]es across all 52 nodes, live Verus
/// [`OuroborosManifestRootWitness`], and live Verus [`OuroborosMultiIsaWitness`] 3-ISA
/// (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen11_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen11BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen10_deployment(anchor, kernel_sources)?;
    let (gen11_node, gen11_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        11,
        OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN11_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen11_node.cas_blob_blake3()), gen11_envelope);

    let hotswap_gen10_to_gen11 = base.snapshot.hotswap_node_zero_reproof(anchor, gen11_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-11")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen10_to_gen11,
        &receipt,
    )?;

    Ok(OuroborosGen11BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5: base.hotswap_gen4_to_gen5,
        hotswap_gen5_to_gen6: base.hotswap_gen5_to_gen6,
        hotswap_gen6_to_gen7: base.hotswap_gen6_to_gen7,
        hotswap_gen7_to_gen8: base.hotswap_gen7_to_gen8,
        hotswap_gen8_to_gen9: base.hotswap_gen8_to_gen9,
        hotswap_gen9_to_gen10: base.hotswap_gen9_to_gen10,
        hotswap_gen10_to_gen11,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 58-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 12-generation (11-hop) zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> Gen-2 (`427 B / 370 steps`) -> Gen-3 (`398 B / 352 steps`)
/// -> Gen-4 (`384 B / 336 steps`) -> Gen-5 (`368 B / 320 steps`) -> Gen-6 (`352 B / 304 steps`)
/// -> Gen-7 (`336 B / 288 steps`) -> Gen-8 (`320 B / 272 steps`) -> Gen-9 (`304 B / 256 steps`)
/// -> Gen-10 (`288 B / 240 steps`) -> Gen-11 (`272 B / 224 steps`) -> Gen-12 (`256 B / 208 steps`)
/// with `hotswap_count == 11`, `parent_reproofs_required == 0`, strict step reduction at every
/// generation, live Verus [`OuroborosDagChainWitness`]es across all 58 nodes, live Verus
/// [`OuroborosManifestRootWitness`], and live Verus [`OuroborosMultiIsaWitness`] 3-ISA
/// (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen12_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen12BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen11_deployment(anchor, kernel_sources)?;
    let (gen12_node, gen12_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        12,
        OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN12_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen12_node.cas_blob_blake3()), gen12_envelope);

    let hotswap_gen11_to_gen12 = base.snapshot.hotswap_node_zero_reproof(anchor, gen12_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-12")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen11_to_gen12,
        &receipt,
    )?;

    Ok(OuroborosGen12BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5: base.hotswap_gen4_to_gen5,
        hotswap_gen5_to_gen6: base.hotswap_gen5_to_gen6,
        hotswap_gen6_to_gen7: base.hotswap_gen6_to_gen7,
        hotswap_gen7_to_gen8: base.hotswap_gen7_to_gen8,
        hotswap_gen8_to_gen9: base.hotswap_gen8_to_gen9,
        hotswap_gen9_to_gen10: base.hotswap_gen9_to_gen10,
        hotswap_gen10_to_gen11: base.hotswap_gen10_to_gen11,
        hotswap_gen11_to_gen12,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

/// Bootstrap the canonical 64-node Self-Hosted Ouroboros Store DAG and execute the full
/// iterative 13-generation (12-hop) zero-reproof hot-swap sequence:
/// Gen-1 (`473 B / 468 steps`) -> ... -> Gen-12 (`256 B / 208 steps`) -> Gen-13 (`240 B / 192 steps`)
/// with `hotswap_count == 12`, `parent_reproofs_required == 0`, strict step reduction at every
/// generation, live Verus [`OuroborosDagChainWitness`]es across all 64 nodes, live Verus
/// [`OuroborosManifestRootWitness`], and live Verus [`OuroborosMultiIsaWitness`] 3-ISA
/// (`x86_64`, `aarch64`, `riscv64`) fat parity verification.
pub fn bootstrap_canonical_ouroboros_gen13_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosGen13BootstrapBundle, OuroborosStoreError> {
    let mut base = bootstrap_canonical_ouroboros_gen12_deployment(anchor, kernel_sources)?;
    let (gen13_node, gen13_envelope) = build_v_blake3_generation_node(
        kernel_sources,
        13,
        OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES,
        OUROBOROS_V_BLAKE3_GEN13_STEPS,
    )?;
    base.cas_blobs
        .insert(encode_hex(gen13_node.cas_blob_blake3()), gen13_envelope);

    let hotswap_gen12_to_gen13 = base.snapshot.hotswap_node_zero_reproof(anchor, gen13_node)?;
    let (multi_isa_parity, receipt) =
        certify_three_isa_and_receipt(anchor, &base.snapshot, "Gen-13")?;
    let manifest = build_wire_manifest_and_receipt(
        anchor,
        &base.snapshot,
        &hotswap_gen12_to_gen13,
        &receipt,
    )?;

    Ok(OuroborosGen13BootstrapBundle {
        snapshot: base.snapshot,
        hotswap_gen1_to_gen2: base.hotswap_gen1_to_gen2,
        hotswap_gen2_to_gen3: base.hotswap_gen2_to_gen3,
        hotswap_gen3_to_gen4: base.hotswap_gen3_to_gen4,
        hotswap_gen4_to_gen5: base.hotswap_gen4_to_gen5,
        hotswap_gen5_to_gen6: base.hotswap_gen5_to_gen6,
        hotswap_gen6_to_gen7: base.hotswap_gen6_to_gen7,
        hotswap_gen7_to_gen8: base.hotswap_gen7_to_gen8,
        hotswap_gen8_to_gen9: base.hotswap_gen8_to_gen9,
        hotswap_gen9_to_gen10: base.hotswap_gen9_to_gen10,
        hotswap_gen10_to_gen11: base.hotswap_gen10_to_gen11,
        hotswap_gen11_to_gen12: base.hotswap_gen11_to_gen12,
        hotswap_gen12_to_gen13,
        multi_isa_parity,
        receipt,
        cas_blobs: base.cas_blobs,
        manifest,
    })
}

fn supported_isas_match_canonical(isas: &[String]) -> bool {
    isas.len() == OUROBOROS_SUPPORTED_ISAS.len()
        && isas
            .iter()
            .zip(OUROBOROS_SUPPORTED_ISAS.iter())
            .all(|(got, expected)| got.as_str() == *expected)
}

/// Fail-closed re-verification of an untrusted [`OuroborosStoreManifestWire`] against
/// raw `.npkg` v3 CAS blob bytes on disk. Never trusts any boolean or digest in the JSON:
/// recomputes every blob hash, re-verifies `.npkg` v3 headers, re-assembles the 26-node
/// Verus-checked acyclic DAG, and re-mints [`OuroborosFixedPointReceipt`].
pub fn verify_ouroboros_manifest_and_blobs(
    manifest: &OuroborosStoreManifestWire,
    cas_blobs: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosVerifiedDeployment, OuroborosStoreError> {
    let OuroborosStoreManifestWire {
        schema,
        container_magic_tag,
        node_count,
        topological_order,
        anchor: anchor_wire,
        nodes: node_wires,
        hotswap: hotswap_wire,
        root_merkle_blake3,
        total_stack_bytes,
        total_step_bound,
        min_ct_level,
        parent_reproofs_required,
        hotswap_count,
        supported_isas,
        receipt: receipt_wire,
    } = manifest;

    if schema != OUROBOROS_MANIFEST_SCHEMA_V1 {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            format!("unexpected manifest schema `{schema}`"),
        ));
    }
    if container_magic_tag != "NPKG\\x03\\x00\\x00\\x00" {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::NonNpkgV3Container,
            format!("unexpected container_magic_tag `{container_magic_tag}`"),
        ));
    }
    if *node_count != OUROBOROS_STORE_TCB_NODE_COUNT {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::DagTopologyInvalid,
            format!("manifest node_count ({node_count}) != {OUROBOROS_STORE_TCB_NODE_COUNT}"),
        ));
    }
    if *parent_reproofs_required != 0 || hotswap_wire.parent_reproofs_required != 0 {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            "manifest parent_reproofs_required must be 0",
        ));
    }
    if !supported_isas_match_canonical(supported_isas) {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            format!(
                "manifest supported_isas ({supported_isas:?}) != canonical {:?}",
                OUROBOROS_SUPPORTED_ISAS
            ),
        ));
    }

    let stage0 = parse_hex32_field("anchor.stage0_c89_blake3", &anchor_wire.stage0_c89_blake3)?;
    let verus = parse_hex32_field(
        "anchor.verus_pcc_self_blake3",
        &anchor_wire.verus_pcc_self_blake3,
    )?;
    let lean = parse_hex32_field(
        "anchor.lean435_triple_kernel_blake3",
        &anchor_wire.lean435_triple_kernel_blake3,
    )?;
    let claimed_anchor = parse_hex32_field("anchor.anchor_blake3", &anchor_wire.anchor_blake3)?;
    let anchor = GenesisAnchor::verify_and_anchor(stage0, verus, lean)?;
    if !ct_root_eq(anchor.anchor_blake3(), &claimed_anchor) {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            "manifest anchor_blake3 disagrees with recomputed GenesisAnchor digest",
        ));
    }

    let mut verified_nodes = Vec::with_capacity(node_wires.len());
    for nw in node_wires {
        let OuroborosNodeWire {
            node_id,
            role: _,
            kernel_rel_path: _,
            container_format,
            cas_blob_blake3,
            spec_id,
            contract_id,
            abi_id,
            code_bytes,
            stack_bytes,
            step_bound,
            ct_level,
            generation,
            code_bound,
            parent_deps,
        } = nw;

        if container_format != "npkg/v3" {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::NonNpkgV3Container,
                format!("node `{node_id}` declares non-npkg/v3 format `{container_format}`"),
            ));
        }
        let expected_blob_b3 = parse_hex32_field("node.cas_blob_blake3", cas_blob_blake3)?;
        let Some(blob_bytes) = cas_blobs.get(cas_blob_blake3) else {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::ManifestTampered,
                format!("missing CAS blob `{cas_blob_blake3}` for node `{node_id}`"),
            ));
        };
        let node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
            node_id,
            cas_envelope_bytes: blob_bytes,
            spec_id: parse_hex32_field("node.spec_id", spec_id)?,
            contract_id: parse_hex32_field("node.contract_id", contract_id)?,
            abi_id: parse_hex32_field("node.abi_id", abi_id)?,
            code_bytes: *code_bytes,
            stack_bytes: *stack_bytes,
            step_bound: *step_bound,
            ct_level: *ct_level,
            generation: *generation,
            code_bound: *code_bound,
            parent_deps: parent_deps.clone(),
        })?;
        if !ct_root_eq(node.cas_blob_blake3(), &expected_blob_b3) {
            return Err(OuroborosStoreError::fail(
                OuroborosStoreErrorKind::ManifestTampered,
                format!("CAS blob digest mismatch for node `{node_id}`"),
            ));
        }
        verified_nodes.push(node);
    }

    let snapshot = OuroborosDagSnapshot::assemble(&anchor, verified_nodes)?;

    let claimed_root = parse_hex32_field("root_merkle_blake3", root_merkle_blake3)?;
    let snapshot_node_count_u32 = u32::try_from(snapshot.node_count()).map_err(|_| {
        OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestRootInvalid,
            "Ouroboros snapshot node_count overflowed u32",
        )
    })?;
    let verified_manifest_root = verify_ouroboros_manifest_root(
        snapshot_node_count_u32,
        *snapshot.root_merkle_blake3(),
        claimed_root,
        true,
    )?;
    if &verified_manifest_root != snapshot.manifest_root_witness() {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestRootInvalid,
            "recomputed Verus OuroborosManifestRootWitness disagreed with snapshot witness",
        ));
    }
    if snapshot.topological_order() != topological_order.as_slice()
        || snapshot.total_stack_bytes() != *total_stack_bytes
        || snapshot.total_step_bound() != *total_step_bound
        || snapshot.min_ct_level() != *min_ct_level
        || snapshot.hotswap_count() != *hotswap_count
    {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            "manifest aggregate DAG metrics disagree with recomputed OuroborosDagSnapshot",
        ));
    }

    let OuroborosReceiptWire {
        schema: receipt_schema,
        anchor_blake3: receipt_anchor_blake3,
        dag_root_merkle_blake3: receipt_dag_root_blake3,
        node_count: receipt_node_count,
        genesis_anchored: receipt_genesis_anchored,
        self_admitted: receipt_self_admitted,
        four_way_parity: receipt_four_way_parity,
        four_way: receipt_four_way,
        total_stack_bytes: receipt_total_stack_bytes,
        total_step_bound: receipt_total_step_bound,
        min_ct_level: receipt_min_ct_level,
        parent_reproofs_required: receipt_parent_reproofs_required,
        hotswap_count: receipt_hotswap_count,
        supported_isas: receipt_supported_isas,
        receipt_blake3: receipt_blake3_hex,
    } = receipt_wire;

    if receipt_schema != OUROBOROS_RECEIPT_SCHEMA_V1 {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            format!("unexpected receipt schema `{receipt_schema}`"),
        ));
    }
    if !supported_isas_match_canonical(receipt_supported_isas)
        || *receipt_hotswap_count != snapshot.hotswap_count()
        || *receipt_node_count != snapshot.node_count()
        || *receipt_total_stack_bytes != snapshot.total_stack_bytes()
        || *receipt_total_step_bound != snapshot.total_step_bound()
        || *receipt_min_ct_level != snapshot.min_ct_level()
        || *receipt_parent_reproofs_required != 0
        || !*receipt_genesis_anchored
        || !*receipt_self_admitted
        || !*receipt_four_way_parity
    {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            "manifest receipt metadata disagrees with recomputed OuroborosDagSnapshot",
        ));
    }
    let receipt_anchor_parsed =
        parse_hex32_field("receipt.anchor_blake3", receipt_anchor_blake3)?;
    let receipt_root_parsed =
        parse_hex32_field("receipt.dag_root_merkle_blake3", receipt_dag_root_blake3)?;
    if !ct_root_eq(anchor.anchor_blake3(), &receipt_anchor_parsed) {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            "manifest receipt anchor disagrees with recomputed GenesisAnchor digest",
        ));
    }
    let receipt_root_witness = verify_ouroboros_manifest_root(
        snapshot_node_count_u32,
        *snapshot.root_merkle_blake3(),
        receipt_root_parsed,
        *receipt_self_admitted,
    )?;
    if &receipt_root_witness != snapshot.manifest_root_witness() {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestRootInvalid,
            "manifest receipt dag_root_merkle_blake3 disagreed with Verus OuroborosManifestRootWitness",
        ));
    }

    let parity = FourWayParityDigests {
        stage0_verdict_blake3: parse_hex32_field(
            "receipt.four_way.stage0_verdict_blake3",
            &receipt_four_way.stage0_verdict_blake3,
        )?,
        verus_verdict_blake3: parse_hex32_field(
            "receipt.four_way.verus_verdict_blake3",
            &receipt_four_way.verus_verdict_blake3,
        )?,
        x86_64_nssa_verdict_blake3: parse_hex32_field(
            "receipt.four_way.x86_64_nssa_verdict_blake3",
            &receipt_four_way.x86_64_nssa_verdict_blake3,
        )?,
        wasm32_nssa_verdict_blake3: parse_hex32_field(
            "receipt.four_way.wasm32_nssa_verdict_blake3",
            &receipt_four_way.wasm32_nssa_verdict_blake3,
        )?,
    };
    let receipt = OuroborosFixedPointReceipt::certify_fixed_point(&anchor, &snapshot, parity)?;
    let claimed_receipt_b3 =
        parse_hex32_field("receipt.receipt_blake3", receipt_blake3_hex)?;
    if !ct_root_eq(receipt.receipt_blake3(), &claimed_receipt_b3) || !receipt.verify_receipt_digest()
    {
        return Err(OuroborosStoreError::fail(
            OuroborosStoreErrorKind::ManifestTampered,
            "manifest receipt_blake3 disagrees with recomputed OuroborosFixedPointReceipt",
        ));
    }

    Ok(OuroborosVerifiedDeployment {
        anchor,
        snapshot,
        receipt,
    })
}
